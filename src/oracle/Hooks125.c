/*
 * The oracle hooks of GC 1.2.5 and 1.2.5n (see Hooks.c). Operands and register classes are written in the 1.3 layout
 * the trace readers take.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "compiler/common.h"
#include "compiler/CInline.h"
#include "compiler/CFunc.h"
#include "compiler/CodeGen.h"
#include "compiler/CMangler.h"
#include "compiler/enode.h"
#include "compiler/objects.h"
#include "compiler/scopes.h"
#include "compiler/types.h"
#include "compiler/PCode.h"
#include "compiler/Coloring.h"
#include "compiler/InlineAsmPPC.h"
#include "compiler/InterferenceGraph.h"
#include "compiler/Registers.h"
#include "compiler/Scheduler.h"
#include "compiler/OracleTrace.h"

#if defined(MWCC_ORACLE_TRACE) && VERSION < VERSION_GC_1_3

static int wanted(const char *name)
{
    const char *value = getenv(name);

    return value != NULL && value[0] != 0 && value[0] != '0';
}

static const char *object_name(Object *object)
{
    if (object == NULL || object->name == NULL)
        return "?";
    return object->name->name;
}

static const char *link_name(Object *object)
{
    HashNameNode *name;

    while (object != NULL && object->datatype == DALIAS)
        object = object->u.alias.object;
    if (object == NULL)
        return "?";
    if (object->datatype == DFUNC || object->datatype == DVFUNC) {
        name = object->u.func.linkname;
        if (name == NULL)
            name = CMangler_GetLinkName(object);
        if (name != NULL)
            return name->name;
    }
    return object_name(object);
}

static int class13(int kind)
{
    switch (kind) {
        case 0:
            return 4;
        case 1:
            return 3;
        case 2:
            return 0;
        case 3:
            return 1;
        case 9:
            return 2;
    }
    return -1;
}

static void operand13(const PCodeOperand *operand, unsigned char *out)
{
    const unsigned char *raw = (const unsigned char *)operand;
    int kind = raw[0];
    int cls = class13(kind);
    int byte;

    for (byte = 0; byte < 12; byte++)
        out[byte] = raw[byte];
    if (cls >= 0) {
        out[0] = 0;
        out[1] = (unsigned char)cls;
        out[2] = raw[1] & 3;
        out[3] = 0;
        out[4] = raw[2];
        out[5] = raw[3];
        for (byte = 6; byte < 12; byte++)
            out[byte] = 0;
    } else if (kind == 4) {
        out[0] = 2;
    } else if (kind == 5) {
        out[0] = 3;
    } else if (kind == 6) {
        out[0] = 4;
    } else if (kind == 10) {
        out[0] = 6;
    }
}

static unsigned char opcodes_named[1024 / 8];
static int names_wanted = -1;

static void print_names(PCodeInstruction *instruction)
{
    int opcode = instruction->opcode;
    int operand;
    const unsigned char *raw;
    Object *object;

    if (opcode >= 0 && opcode < 1024 && !(opcodes_named[opcode / 8] & (1 << (opcode % 8)))) {
        opcodes_named[opcode / 8] |= 1 << (opcode % 8);
        OracleTrace_Printf("pc.opcode op=%d rank=%d name=%s\n", opcode, (int)gPCodeOpcodeDescriptors[opcode].rank,
                           gPCodeOpcodeDescriptors[opcode].mnemonic != NULL ? gPCodeOpcodeDescriptors[opcode].mnemonic
                                                                            : "?");
    }
    for (operand = 0; operand < instruction->operand_count; operand++) {
        raw = (const unsigned char *)&instruction->operandData.operands[operand];
        if (raw[0] != 5)
            continue;
        object = *(Object **)(raw + 6);
        OracleTrace_Printf("pc.object p=%08x name=%s\n", (unsigned int)object, object_name(object));
    }
}

#define LINE_SLOTS 0x10000
static PCodeInstruction *line_instructions[LINE_SLOTS];
static SInt32 line_numbers[LINE_SLOTS];
static int line_entries;
static int line_tracking;

static unsigned int line_lookup(PCodeInstruction *instruction)
{
    unsigned int slot = ((unsigned int)instruction >> 3) & (LINE_SLOTS - 1);

    while (line_instructions[slot] != NULL && line_instructions[slot] != instruction)
        slot = (slot + 1) & (LINE_SLOTS - 1);
    return slot;
}

static int instruction_line(PCodeInstruction *instruction)
{
    unsigned int slot = line_lookup(instruction);

    return line_instructions[slot] != NULL ? (int)line_numbers[slot] : -1;
}

extern PCodeInstruction *PCode_AppendInstruction__retail(PCodeBlock *block, PCodeInstruction *instruction);
extern Statement *gCurrentStatement;

PCodeInstruction *PCode_AppendInstruction(PCodeBlock *block, PCodeInstruction *instruction)
{
    unsigned int slot;

    if (gCurrentStatement != NULL) {
        if (!line_tracking) {
            memset(line_instructions, 0, sizeof(line_instructions));
            line_entries = 0;
            line_tracking = 1;
        }
        if (line_entries < LINE_SLOTS / 4 * 3) {
            slot = line_lookup(instruction);
            if (line_instructions[slot] == NULL) {
                line_instructions[slot] = instruction;
                line_numbers[slot] = gCurrentStatement->sourceoffset;
                line_entries++;
            }
        }
    }
    return PCode_AppendInstruction__retail(block, instruction);
}

static void print_instruction(const char *prefix, PCodeInstruction *instruction)
{
    unsigned char out[12];
    int operand;
    int byte;
    int line;

    line = instruction_line(instruction);
    OracleTrace_Printf("%s p=%08x op=%d flags=%08x n=%d line=%d ops=", prefix, (unsigned int)instruction,
                       (int)instruction->opcode, instruction->flags, (int)instruction->operand_count, line);
    for (operand = 0; operand < instruction->operand_count; operand++) {
        operand13(&instruction->operandData.operands[operand], out);
        for (byte = 0; byte < 12; byte++)
            OracleTrace_Printf("%02x", (unsigned int)out[byte]);
        OracleTrace_Printf(" ");
    }
    OracleTrace_Printf("\n");
    if (names_wanted < 0)
        names_wanted = wanted("MWCC_ORACLE_NAMES");
    if (names_wanted)
        print_names(instruction);
}

static void snapshot_as(const char *prefix, const char *phase, Object *function)
{
    PCodeBlock *block;
    PCodeInstruction *instruction;
    PCodeBlockLink *link;
    char line_prefix[8];

    OracleTrace_Printf("%s.%s function=%s link=%s\n", prefix, phase, object_name(function), link_name(function));
    sprintf(line_prefix, "%s.i", prefix);
    for (block = gPCodeBlocks; block != NULL; block = block->next) {
        OracleTrace_Printf("%s.block p=%08x index=%d weight=%d flags=%04x succ=", prefix, (unsigned int)block,
                           block->index, block->execution_weight, (unsigned int)(unsigned short)block->flags);
        for (link = block->successors; link != NULL; link = link->next)
            OracleTrace_Printf("%08x,", (unsigned int)link->payload.block);
        OracleTrace_Printf("\n");
        for (instruction = block->instructions; instruction != NULL; instruction = instruction->next)
            print_instruction(line_prefix, instruction);
    }
    OracleTrace_Printf("%s.end\n", prefix);
}

extern void Coloring_AllocateRegisters__retail(Object *function);
extern InterferenceNode *Coloring_SimplifyGraph__retail(int allocation, int register_count, int node_count);
extern int Coloring_SelectColors__retail(int register_class, InterferenceNode *node);
extern ObjectList *arguments;
extern short gInitialObjectGPRLast;
extern short gInitialObjectFPRLast;
extern short gInitialObjectVRLast;

static void origins_reset(void);

void Coloring_AllocateRegisters(Object *function)
{
    line_tracking = 0;
    origins_reset();
    snapshot_as("ra", "before", function);
    Coloring_AllocateRegisters__retail(function);
    snapshot_as("ra", "after", function);
}

static int is_argument(Object *object)
{
    ObjectList *list;

    for (list = arguments; list != NULL && object != NULL; list = list->next)
        if (list->object == object)
            return 1;
    return 0;
}

static int initial_last(int allocation)
{
    if (allocation == 0)
        return gInitialObjectGPRLast;
    if (allocation == 1)
        return gInitialObjectFPRLast;
    return gInitialObjectVRLast;
}

InterferenceNode *Coloring_SimplifyGraph(int allocation, int register_count, int node_count)
{
    InterferenceNode *stack;
    InterferenceNode *node;
    int index;
    int k;
    int first;

    OracleTrace_Printf("ra.graph cls=%d k=%d start=%d count=%d\n", class13(allocation), register_count, 32,
                       node_count);
    for (index = 32; index < node_count; index++) {
        node = gInterferenceGraph[index];
        OracleTrace_Printf("ra.node v=%d p=%08x deg=%d flags=%x color=%d n=", index, (unsigned int)node,
                           (int)node->degree, (unsigned int)node->flags, (int)node->physical_register);
        for (k = 0; k < node->neighbor_count; k++)
            OracleTrace_Printf("%d,", (int)node->neighbors[k]);
        OracleTrace_Printf("\n");
    }
    if (names_wanted < 0)
        names_wanted = wanted("MWCC_ORACLE_NAMES");
    if (names_wanted) {
        first = initial_last(allocation) + 1;
        OracleTrace_Printf("ra.temporaries cls=%d fe=%d first=%d\n", class13(allocation), first, first);
        for (index = 32; index < node_count; index++) {
            node = gInterferenceGraph[index];
            OracleTrace_Printf("ra.value v=%d object=%08x remat=0 argument=%d name=%s\n", index,
                               (unsigned int)node->object, is_argument(node->object),
                               node->object != NULL ? object_name(node->object) : "-");
        }
    }
    stack = Coloring_SimplifyGraph__retail(allocation, register_count, node_count);
    OracleTrace_Printf("ra.order cls=%d v=", class13(allocation));
    for (node = stack; node != NULL; node = node->next)
        OracleTrace_Printf("%08x:%d,", (unsigned int)node, node->spill_cost);
    OracleTrace_Printf("\n");
    return stack;
}

static unsigned int color_mask(int register_class)
{
    if (register_class == 0) {
        Coloring_ResetGPRColors();
        return Coloring_GPRColorMask();
    }
    if (register_class == 1) {
        Coloring_ResetFPRColors();
        return Coloring_FPRColorMask();
    }
    Coloring_ResetVRColors();
    return Coloring_VRColorMask();
}

static unsigned int current_mask(int register_class)
{
    if (register_class == 0)
        return Coloring_GPRColorMask();
    if (register_class == 1)
        return Coloring_FPRColorMask();
    return Coloring_VRColorMask();
}

int Coloring_SelectColors(int register_class, InterferenceNode *stack)
{
    InterferenceNode *node;
    unsigned int before;
    int result;

    before = color_mask(register_class);
    result = Coloring_SelectColors__retail(register_class, stack);
    OracleTrace_Printf("ra.select cls=%d mask=%08x after=%08x ok=%d v=", class13(register_class), before,
                       current_mask(register_class), result);
    for (node = stack; node != NULL; node = node->next)
        OracleTrace_Printf("%08x:%d:%x,", (unsigned int)node, (int)node->physical_register,
                           (unsigned int)node->flags);
    OracleTrace_Printf("\n");
    return result;
}

extern void StackFrameEABI_FinalizeLayout__retail(PCodeBlock *function);
extern ObjectList *locals;
extern ObjectList *temporary_objects;
extern int outgoing_argument_size;
extern SInt32 gStackFrameSize;
extern unsigned int data_005880cc;

static void frame_objects(const char *kind, ObjectList *list)
{
    Object *object;
    VarInfo *info;

    for (; list != NULL; list = list->next) {
        object = list->object;
        if (object == NULL || object->datatype != DLOCAL)
            continue;
        info = object->u.var.info;
        OracleTrace_Printf("fr.%s name=%s offset=%d size=%d reg=%d used=%d\n", kind, object_name(object),
                           object->u.var.uid, object->type != NULL ? (int)object->type->size : -1,
                           info != NULL ? (int)info->reg : -1, info != NULL ? (int)info->used : -1);
    }
}

void StackFrameEABI_FinalizeLayout(PCodeBlock *function)
{
    StackFrameEABI_FinalizeLayout__retail(function);
    OracleTrace_Printf("fr.begin\n");
    OracleTrace_Printf("fr.layout linkage=%d outgoing=%d locals=%d above=0 size=%d\n", (int)data_005880cc,
                       outgoing_argument_size, (int)gStackFrameSize,
                       (int)data_005880cc + outgoing_argument_size + (int)gStackFrameSize);
    frame_objects("local", locals);
    frame_objects("temp", temporary_objects);
    OracleTrace_Printf("fr.end\n");
}

extern void schedule_block__retail(PCodeBlock *block);
extern CColoringNode *select_ready_coloring_node__retail(CColoringNode *list, UInt16 cycle);
extern SInt32 gVirtualRegistersActive;
extern struct MachineInfo *data_00581b80;
static int schedule_dag_pending;
static int schedule_wanted = -1;

void schedule_block(PCodeBlock *block)
{
    PCodeInstruction *instruction;

    if (schedule_wanted < 0)
        schedule_wanted = wanted("MWCC_ORACLE_SCHEDULE");
    if (!schedule_wanted) {
        schedule_block__retail(block);
        return;
    }
    OracleTrace_Printf("sc.block p=%08x index=%d virtual=%d\n", (unsigned int)block, block->index,
                       (int)gVirtualRegistersActive);
    for (instruction = block->instructions; instruction != NULL; instruction = instruction->next)
        print_instruction("sc.i", instruction);
    schedule_dag_pending = 1;
    schedule_block__retail(block);
    schedule_dag_pending = 0;
    OracleTrace_Printf("sc.after order=");
    for (instruction = block->instructions; instruction != NULL; instruction = instruction->next)
        OracleTrace_Printf("%08x,", (unsigned int)instruction);
    OracleTrace_Printf("\n");
}

CColoringNode *select_ready_coloring_node(CColoringNode *list, UInt16 cycle)
{
    CColoringNode *node;
    CColoringNode *picked;
    CColoringList *edge;
    int count;

    if (schedule_wanted <= 0)
        return select_ready_coloring_node__retail(list, cycle);
    if (schedule_dag_pending) {
        schedule_dag_pending = 0;
        for (node = list; node != NULL; node = node->prev) {
            OracleTrace_Printf("sc.node i=%08x latency=%d height=%d latest=%d preds=%d succ=", (unsigned int)node->obj,
                               (int)node->latency, (int)node->height, (int)node->latestCycle, (int)node->flag);
            for (edge = node->conflicts; edge != NULL; edge = edge->next)
                OracleTrace_Printf("%08x:%d,", (unsigned int)edge->owner->obj, (int)edge->value);
            OracleTrace_Printf("\n");
        }
    }
    OracleTrace_Printf("sc.pick cycle=%d ready=", (int)cycle);
    for (node = list; node != NULL; node = node->prev) {
        if (node->flag != 0)
            continue;
        count = 0;
        for (edge = node->conflicts; edge != NULL; edge = edge->next)
            if (edge->owner->flag == 1)
                count++;
        OracleTrace_Printf("%08x:%d:%d:%d:%d:%d:%d,", (unsigned int)node->obj, (int)node->earliestCycle,
                           (int)node->latestCycle, (int)node->height, count,
                           (int)(data_00581b80->check(node->obj) != 0),
                           (int)gPCodeOpcodeDescriptors[node->obj->opcode].rank);
    }
    picked = select_ready_coloring_node__retail(list, cycle);
    OracleTrace_Printf(" pick=%08x\n", picked != NULL ? (unsigned int)picked->obj : 0);
    return picked;
}

extern SInt16 data_00582468;
extern Boolean can_inline__retail(ENode *node);
extern ENode *inline_call_expression__retail(ENode *expr);
extern Statement *generate_inline_statements__retail(Object *function, Statement *tail, CInlineInfo *args,
                                                     ENode *result, CLabel *returnLabel, Object *returnObject,
                                                     UInt8 appendStatement);
extern Statement *inline_statement__retail(Statement *statement);

static const char *callee_name(Object *function)
{
    static char buffer[512];
    const char *parts[16];
    const char *text;
    NameSpace *nspace;
    int count;
    int length;

    if (function != NULL && function->datatype == DALIAS)
        function = function->u.alias.object;
    if (function == NULL || function->name == NULL)
        return "?";
    count = 0;
    for (nspace = function->nspace; nspace != NULL && count < 16; nspace = nspace->parent)
        if (nspace->name != NULL)
            parts[count++] = nspace->name->name;
    length = 0;
    while (count-- > 0) {
        for (text = parts[count]; *text != 0 && length < (int)sizeof(buffer) - 3; text++)
            buffer[length++] = *text;
        buffer[length++] = ':';
        buffer[length++] = ':';
    }
    for (text = function->name->name; *text != 0 && length < (int)sizeof(buffer) - 1; text++)
        buffer[length++] = *text;
    buffer[length] = 0;
    return buffer;
}

#define ORIGIN_SIZE 0x10000
typedef struct Origin {
    ENode *funcref;
    int parent;
    const char *link;
} Origin;
static Origin origins[ORIGIN_SIZE];
static int origins_used;

static void origins_reset(void)
{
    memset(origins, 0, sizeof(origins));
    origins_used = 0;
}

static int origin_find(ENode *funcref)
{
    unsigned int slot = ((unsigned int)funcref >> 2) & (ORIGIN_SIZE - 1);
    int tries;

    for (tries = 0; tries < ORIGIN_SIZE && origins[slot].funcref != NULL; tries++) {
        if (origins[slot].funcref == funcref)
            return (int)slot;
        slot = (slot + 1) & (ORIGIN_SIZE - 1);
    }
    return -1;
}

static void origin_add(ENode *funcref, int parent, const char *link)
{
    unsigned int slot = ((unsigned int)funcref >> 2) & (ORIGIN_SIZE - 1);

    if (origins_used >= ORIGIN_SIZE / 4 * 3)
        return;
    while (origins[slot].funcref != NULL && origins[slot].funcref != funcref)
        slot = (slot + 1) & (ORIGIN_SIZE - 1);
    if (origins[slot].funcref == NULL)
        origins_used++;
    origins[slot].funcref = funcref;
    origins[slot].parent = parent;
    origins[slot].link = link;
}

static void origin_walk(ENode *expr, int parent, const char *link, int level)
{
    ENodeList *arg;

    if (expr == NULL || level > 200)
        return;
    switch (expr->type) {
        case EPOSTINC: case EPOSTDEC: case EPREINC: case EPREDEC: case EINDIRECT: case EMONMIN: case EBINNOT:
        case ELOGNOT: case EFORCELOAD: case ETYPCON: case EBITFIELD:
            origin_walk(expr->data.monadic, parent, link, level + 1);
            return;
        case EMUL: case EMULV: case EDIV: case EMODULO: case EADDV: case ESUBV: case EADD: case ESUB: case ESHL:
        case ESHR: case ELESS: case EGREATER: case ELESSEQU: case EGREATEREQU: case EEQU: case ENOTEQU: case EAND:
        case EXOR: case EOR: case ELAND: case ELOR: case EASS: case EMULASS: case EDIVASS: case EMODASS: case EADDASS:
        case ESUBASS: case ESHLASS: case ESHRASS: case EANDASS: case EXORASS: case EORASS: case ECOMMA: case EPMODULO:
        case EROTL: case EROTR: case EBCLR: case EBTST: case EBSET: case ENULLCHECK: case EMFPOINTER:
            origin_walk(expr->data.diadic.left, parent, link, level + 1);
            origin_walk(expr->data.diadic.right, parent, link, level + 1);
            return;
        case ECOND:
            origin_walk(expr->data.cond.cond, parent, link, level + 1);
            origin_walk(expr->data.cond.expr1, parent, link, level + 1);
            origin_walk(expr->data.cond.expr2, parent, link, level + 1);
            return;
        case EFUNCCALL:
        case EFUNCCALLP:
            if (expr->data.funccall.funcref != NULL && expr->data.funccall.funcref->type == EOBJREF)
                origin_add(expr->data.funccall.funcref, parent, link);
            else
                origin_walk(expr->data.funccall.funcref, parent, link, level + 1);
            for (arg = expr->data.funccall.args; arg != NULL; arg = arg->next)
                origin_walk(arg->node, parent, link, level + 1);
            return;
        default:
            return;
    }
}

static void print_chain(ENode *funcref)
{
    int path[32];
    int count = 0;
    int entry = origin_find(funcref);

    while (entry >= 0 && count < 32) {
        path[count++] = entry;
        entry = origins[entry].parent;
    }
    while (count-- > 0)
        OracleTrace_Printf("%s%s", origins[path[count]].link, count > 0 ? "|" : "");
}

Statement *generate_inline_statements(Object *function, Statement *tail, CInlineInfo *args, ENode *result,
                                      CLabel *returnLabel, Object *returnObject, UInt8 appendStatement)
{
    int parent = result != NULL ? origin_find(result->data.funccall.funcref) : -1;
    const char *link = link_name(function);
    Statement *last = generate_inline_statements__retail(function, tail, args, result, returnLabel, returnObject,
                                                         appendStatement);
    Statement *statement;

    for (statement = tail; statement != NULL; statement = statement->next) {
        switch (statement->type) {
            case ST_EXPRESSION:
            case ST_SWITCH:
            case ST_IFGOTO:
            case ST_IFNGOTO:
            case ST_RETURN:
            case ST_GOTOEXPR:
                origin_walk(statement->expr, parent, link, 0);
                break;
        }
        if (statement == last)
            break;
    }
    return last;
}

static Statement *inline_current;

Statement *inline_statement(Statement *statement)
{
    Statement *saved = inline_current;
    Statement *result;

    inline_current = statement;
    result = inline_statement__retail(statement);
    inline_current = saved;
    return result;
}

static int inline_line(void)
{
    return inline_current != NULL ? (int)inline_current->sourceoffset : -1;
}

Boolean can_inline(ENode *node)
{
    Boolean result;
    Object *function = node->data.objref;
    CInlineInfo *info;

    if (function->datatype == DALIAS)
        function = function->u.alias.object;
    info = NULL;
    if (function->type != NULL && function->type->type == TYPEFUNC &&
        ((function->qual & Q_INLINE) || (TYPE_METHOD(function->type)->flags & FUNC_IS_CTOR)) &&
        (function->datatype == DFUNC || (function->datatype == DVFUNC && (node->flags & ENODE_FLAG_80))))
        info = (CInlineInfo *)function->u.func.u;
    result = can_inline__retail(node);
    OracleTrace_Printf("inl.can function=%s result=%d depth=%d inline_bit=%d always=%d auto=0 limit=%d body=%d "
                       "nstmts=%d line=%d link=", callee_name(function), (int)result, (int)data_00582468,
                       (int)((function->qual & Q_INLINE) != 0), (int)copts.alwaysinline, (int)copts.inlineLimit,
                       info != NULL, info != NULL ? (int)info->nstmts : -1, inline_line());
    OracleTrace_Printf("%s chain=", link_name(function));
    print_chain(node);
    OracleTrace_Printf("\n");
    return result;
}

ENode *inline_call_expression(ENode *expr)
{
    Object *function = expr->data.monadic->data.objref;
    CInlineInfo *info = NULL;
    ENode *result;
    int parent;

    if (function != NULL && function->datatype == DALIAS)
        function = function->u.alias.object;
    if (function != NULL && (function->datatype == DFUNC || function->datatype == DVFUNC) &&
        (unsigned long)function->u.func.u >= 0x10000)
        info = (CInlineInfo *)function->u.func.u;
    OracleTrace_Printf("inl.begin function=%s depth=%d body=%d kind=%d line=%d link=", callee_name(function),
                       (int)data_00582468, info != NULL, info != NULL ? (int)info->kind : -1, inline_line());
    OracleTrace_Printf("%s\n", function != NULL ? link_name(function) : "?");
    parent = origin_find(expr->data.funccall.funcref);
    result = inline_call_expression__retail(expr);
    OracleTrace_Printf("inl.end function=%s expanded=%d\n", callee_name(function), result != expr);
    if (result != expr && function != NULL)
        origin_walk(result, parent, link_name(function), 0);
    return result;
}

#endif

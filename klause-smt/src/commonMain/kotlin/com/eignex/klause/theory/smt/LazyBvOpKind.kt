package com.eignex.klause.theory.smt

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lowering.BitVectorCircuit

// A bit-vector word operation that a circuit or [IncrementalBitVectorOpComponent] can decide. [clausesPerCell]
// estimates the clauses of the circuit for each of its cells: one per bit, one per pair of bits of a product or
// quotient, and one per bit and stage of a shift.
@InternalKlauseApi
enum class LazyBvOpKind(
    val clausesPerCell: Long,
    val commutative: Boolean = false,
    val predicate: Boolean = false,
    val unary: Boolean = false,
    val ternary: Boolean = false,
) {
    MUL(SmtTuning.BV_ADDER_CLAUSES, commutative = true),
    UDIV(SmtTuning.BV_ADDER_CLAUSES),
    UREM(SmtTuning.BV_ADDER_CLAUSES),
    SDIV(SmtTuning.BV_ADDER_CLAUSES),
    SREM(SmtTuning.BV_ADDER_CLAUSES),
    SMOD(SmtTuning.BV_ADDER_CLAUSES),
    UMULO(SmtTuning.BV_ADDER_CLAUSES * SmtTuning.BV_OVERFLOW_PRODUCT_WEIGHT, commutative = true, predicate = true),
    SMULO(SmtTuning.BV_ADDER_CLAUSES * SmtTuning.BV_OVERFLOW_PRODUCT_WEIGHT, commutative = true, predicate = true),
    SHL(SmtTuning.BV_ITE_CLAUSES),
    LSHR(SmtTuning.BV_ITE_CLAUSES),
    ASHR(SmtTuning.BV_ITE_CLAUSES),
    ADD(SmtTuning.BV_ADDER_CLAUSES, commutative = true),
    SUB(SmtTuning.BV_ADDER_CLAUSES),
    NEG(SmtTuning.BV_NEGATION_CLAUSES, unary = true),
    AND(SmtTuning.BV_AND_CLAUSES, commutative = true),
    OR(SmtTuning.BV_AND_CLAUSES, commutative = true),
    XOR(SmtTuning.BV_XOR_CLAUSES, commutative = true),
    ITE(SmtTuning.BV_ITE_CLAUSES, ternary = true),
    COMP(SmtTuning.BV_EQUALITY_CLAUSES, commutative = true, predicate = true),
    REDOR(SmtTuning.BV_AND_CLAUSES, predicate = true, unary = true),
    REDAND(SmtTuning.BV_AND_CLAUSES, predicate = true, unary = true),
    ULT(SmtTuning.BV_LESS_CLAUSES, predicate = true),
    SLT(SmtTuning.BV_LESS_CLAUSES, predicate = true),
    NEGO(SmtTuning.BV_AND_CLAUSES, predicate = true, unary = true),
    UADDO(SmtTuning.BV_ADDER_CLAUSES, commutative = true, predicate = true),
    SADDO(SmtTuning.BV_ADDER_CLAUSES, commutative = true, predicate = true),
    SSUBO(SmtTuning.BV_ADDER_CLAUSES, predicate = true),
    SDIVO(SmtTuning.BV_EQUALITY_CLAUSES, predicate = true),
}

// The bits of a kind over its operand words: a unary kind reads [left] alone, and a predicate answers a single bit.
@InternalKlauseApi
fun <T> BitVectorCircuit<T>.bitsOf(kind: LazyBvOpKind, left: List<T>, right: List<T>): List<T> = when (kind) {
    LazyBvOpKind.MUL -> multiply(left, right)
    LazyBvOpKind.UDIV -> unsignedDivRem(left, right).first
    LazyBvOpKind.UREM -> unsignedDivRem(left, right).second
    LazyBvOpKind.SDIV -> signedDivide(left, right)
    LazyBvOpKind.SREM -> signedRemainder(left, right)
    LazyBvOpKind.SMOD -> signedModulo(left, right)
    LazyBvOpKind.UMULO -> listOf(unsignedMultiplyOverflow(left, right))
    LazyBvOpKind.SMULO -> listOf(signedMultiplyOverflow(left, right))
    LazyBvOpKind.SHL -> shiftLeft(left, right)
    LazyBvOpKind.LSHR -> logicalShiftRight(left, right)
    LazyBvOpKind.ASHR -> arithmeticShiftRight(left, right)
    LazyBvOpKind.ADD -> add(left, right)
    LazyBvOpKind.SUB -> subtract(left, right)
    LazyBvOpKind.NEG -> negate(left)
    LazyBvOpKind.AND -> and(left, right)
    LazyBvOpKind.OR -> or(left, right)
    LazyBvOpKind.XOR -> xor(left, right)
    LazyBvOpKind.ITE -> error("a conditional word also needs its condition")
    LazyBvOpKind.COMP -> listOf(equal(left, right))
    LazyBvOpKind.REDOR -> listOf(anyBit(left))
    LazyBvOpKind.REDAND -> listOf(allBits(left))
    LazyBvOpKind.ULT -> listOf(unsignedLess(left, right))
    LazyBvOpKind.SLT -> listOf(signedLess(left, right))
    LazyBvOpKind.NEGO -> listOf(negateOverflow(left))
    LazyBvOpKind.UADDO -> listOf(unsignedAddOverflow(left, right))
    LazyBvOpKind.SADDO -> listOf(signedAddOverflow(left, right))
    LazyBvOpKind.SSUBO -> listOf(signedSubtractOverflow(left, right))
    LazyBvOpKind.SDIVO -> listOf(signedDivideOverflow(left, right))
}

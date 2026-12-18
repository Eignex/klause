package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntVars
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

internal class AbsAffineValue(coefficients: Map<Int, BigInt>, val constant: BigInt) {
    val coefficients: Map<Int, BigInt> = coefficients.entries.filter { it.value != BIG_ZERO }
        .sortedBy { it.key }.associate { it.key to it.value }

    init {
        require(this.coefficients.keys.all { it >= 0 })
    }

    fun value(at: (Int) -> Long): BigInt = exactValue { bigIntOf(at(it)) }

    fun exactValue(at: (Int) -> BigInt): BigInt {
        var result = constant
        for ((variable, coefficient) in coefficients) result += coefficient * at(variable)
        return result
    }

    fun remap(mapping: VarRemap): AbsAffineValue {
        val renamed = LinkedHashMap<Int, BigInt>()
        for ((variable, coefficient) in coefficients) {
            val target = mapping.int(variable)
            renamed[target] = (renamed[target] ?: BIG_ZERO) + coefficient
        }
        return AbsAffineValue(renamed, constant)
    }

    fun comparedTo(other: AbsAffineValue, sign: BigInt, op: LinearOp): LinearRow {
        val terms = LinkedHashMap(coefficients)
        for ((variable, coefficient) in other.coefficients) {
            terms[variable] = (terms[variable] ?: BIG_ZERO) - sign * coefficient
        }
        val kept = terms.filterValues { it != BIG_ZERO }
        val direction = if (op == LinearOp.GE) -BIG_ONE else BIG_ONE
        return LinearRow.ofColumns(
            kept.keys.toIntArray(),
            intArrayOf(),
            WideConstants(
                WideConsts(kept.values.map { direction * it }.toTypedArray()),
                direction * (sign * other.constant - constant),
            ),
            if (op == LinearOp.GE) LinearOp.LE else op,
        )
    }

    private val constantDigits = constant.toString().map { it.code }.toIntArray()
    private val coefficientDigits = this.coefficients.values.map { value ->
        value.toString().map { it.code }.toIntArray()
    }
    val keyWeight: Int = constantDigits.size + coefficientDigits.sumOf { it.size + 1 }

    fun buildKey(sink: KeySink) {
        sink.int(coefficients.size)
        for ((index, variable) in coefficients.keys.withIndex()) {
            sink.intVar(variable)
            sink.constInts(coefficientDigits[index])
        }
        sink.constInts(constantDigits)
    }
}

/**
 * Exact `result = |operand|` over integer coordinates, real coordinates, or wide exact affine
 * integer expressions.
 */
class Abs private constructor(
    /** Operand coordinate id (`-1` for wide affine forms). */
    val operand: Int,
    /** Result coordinate id (`-1` for wide affine forms). */
    val result: Int,
    /** Whether [operand] and [result] live in the source real namespace. */
    val isReal: Boolean,
    internal val affineOperand: AbsAffineValue?,
    internal val affineResult: AbsAffineValue?,
) : Factor {
    /** Exact integer `result = |operand|`, without signed-word wraparound. */
    constructor(operand: Int, result: Int) : this(operand, result, isReal = false, null, null)

    internal constructor(operand: AbsAffineValue, result: AbsAffineValue) :
        this(-1, -1, isReal = false, operand, result)

    /** Factories for real-valued absolute values. */
    companion object {
        /** Exact real `result = |operand|`, enforced by the selected arithmetic consumer. */
        fun real(operand: Int, result: Int): Abs = Abs(operand, result, isReal = true, null, null)
    }

    init {
        if (affineOperand == null) {
            require(operand >= 0 && result >= 0) { "Absolute-value IDs must be nonnegative" }
        }
    }

    internal val isAffine: Boolean get() = affineOperand != null

    internal val isSimpleInteger: Boolean get() = !isReal && affineOperand == null

    override val variables: VarList = when {
        affineOperand != null -> IntVars(
            (affineOperand.coefficients.keys + checkNotNull(affineResult).coefficients.keys)
                .distinct().sorted().toIntArray(),
        )
        isReal -> RealVars(intArrayOf(operand, result).distinct().toIntArray())
        else -> IntVars(intArrayOf(operand, result).distinct().toIntArray())
    }

    override fun remap(mapping: VarRemap): Factor = when {
        affineOperand != null -> Abs(affineOperand.remap(mapping), checkNotNull(affineResult).remap(mapping))
        isReal -> real(mapping.real(operand), mapping.real(result))
        else -> Abs(mapping.int(operand), mapping.int(result))
    }

    internal fun isSatisfied(at: (Int) -> BigInt): Boolean = if (affineOperand != null) {
        affineOperand.exactValue(at).abs() == checkNotNull(affineResult).exactValue(at)
    } else {
        check(!isReal) { "integer satisfaction check requires an integer Abs" }
        at(operand).abs() == at(result)
    }

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.ABS, ::buildKey)

    override fun remapStructuralHash(mapping: VarRemap): Int = if (affineOperand != null) {
        remap(mapping).structuralKey().hashCode()
    } else {
        hashRemappedKey(FactorKind.ABS, mapping, ::buildKey)
    }

    override val structuralKeyWeight: Int get() = when {
        affineOperand != null -> affineOperand.keyWeight + checkNotNull(affineResult).keyWeight + 2
        isReal -> 2
        else -> super.structuralKeyWeight
    }

    private fun buildKey(sink: KeySink) {
        when {
            affineOperand != null -> {
                sink.int(2)
                affineOperand.buildKey(sink)
                checkNotNull(affineResult).buildKey(sink)
            }
            isReal -> {
                sink.int(1)
                sink.realVar(operand)
                sink.realVar(result)
            }
            else -> {
                sink.int(0)
                sink.intVar(operand)
                sink.intVar(result)
            }
        }
    }

    override val linearForm: LinearForm = when {
        affineOperand != null -> LinearForm.Relaxation(
            listOf(
                checkNotNull(affineResult).comparedTo(affineOperand, BIG_ONE, LinearOp.GE),
                affineResult.comparedTo(affineOperand, -BIG_ONE, LinearOp.GE),
            ),
        )
        isReal -> LinearForm.Relaxation(
            listOf(
                Linear(
                    intArrayOf(), doubleArrayOf(), intArrayOf(operand, result),
                    doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0,
                ),
                Linear(
                    intArrayOf(), doubleArrayOf(), intArrayOf(operand, result),
                    doubleArrayOf(-1.0, -1.0), LinearOp.LE, 0.0,
                ),
            ),
        )
        else -> LinearForm.Relaxation(
            listOf(
                Linear(intArrayOf(1, -1), intArrayOf(operand, result), LinearOp.LE, 0),
                Linear(intArrayOf(-1, -1), intArrayOf(operand, result), LinearOp.LE, 0),
            ),
        )
    }
}

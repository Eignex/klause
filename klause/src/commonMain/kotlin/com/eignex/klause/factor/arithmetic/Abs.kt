package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntVars
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.unaryMinus

/** Exact `result = |operand|` over integer coordinates, real coordinates, or wide affine integer expressions. */
class Abs private constructor(
    private val operandRef: Int,
    private val resultRef: Int,
    internal val affineOperand: WideAffineInt?,
    internal val affineResult: WideAffineInt?,
) : Factor {
    /** Exact integer `result = |operand|`, without signed-word wraparound. */
    constructor(operand: Int, result: Int) : this(Term.ofIntVar(operand), Term.ofIntVar(result), null, null)

    internal constructor(operand: WideAffineInt, result: WideAffineInt) : this(-1, -1, operand, result)

    /** Factories for real-valued absolute values. */
    companion object {
        /** Exact real `result = |operand|`, enforced by the selected arithmetic consumer. */
        fun real(operand: Int, result: Int): Abs = Abs(Term.ofRealVar(operand), Term.ofRealVar(result), null, null)
    }

    /** Operand coordinate id (`-1` for wide affine forms). */
    val operand: Int get() = if (operandRef < 0) -1 else operandRef shr 2

    /** Result coordinate id (`-1` for wide affine forms). */
    val result: Int get() = if (resultRef < 0) -1 else resultRef shr 2

    /** Whether [operand] and [result] live in the source real namespace. */
    val isReal: Boolean get() = operandRef >= 0 && Term.isReal(operandRef)

    internal val isAffine: Boolean get() = affineOperand != null
    internal val isSimpleInteger: Boolean get() = operandRef >= 0 && Term.isInt(operandRef)

    init {
        if (affineOperand == null) {
            require(operand >= 0 && result >= 0) { "Absolute-value IDs must be nonnegative" }
        }
    }

    override val variables: VarList = when {
        affineOperand != null -> IntVars(
            (affineOperand.coefficients.keys + checkNotNull(affineResult).coefficients.keys)
                .distinct().sorted().toIntArray(),
        )
        isReal -> RealVars(intArrayOf(operand, result).distinct().toIntArray())
        else -> IntVars(intArrayOf(operand, result).distinct().toIntArray())
    }

    override fun remap(mapping: VarRemap): Factor = if (affineOperand != null) {
        Abs(affineOperand.remap(mapping), checkNotNull(affineResult).remap(mapping))
    } else {
        Abs(Term.remap(operandRef, mapping), Term.remap(resultRef, mapping), null, null)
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

    override val structuralKeyWeight: Int
        get() = when {
            affineOperand != null -> affineOperand.keyWeight + checkNotNull(affineResult).keyWeight + 2
            isReal -> 2
            else -> super.structuralKeyWeight
        }

    private fun buildKey(sink: KeySink) {
        if (affineOperand != null) {
            sink.bool(true)
            affineOperand.buildKey(sink)
            checkNotNull(affineResult).buildKey(sink)
        } else {
            sink.bool(false)
            sink.termVar(operandRef)
            sink.termVar(resultRef)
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

package com.eignex.klause.factor.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntVars
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.unaryMinus

@InternalKlauseApi
sealed interface AbsStorage {
    @InternalKlauseApi
    class Coordinates(val operandRef: Int, val resultRef: Int) : AbsStorage {
        val operand: Int get() = Term.payload(operandRef)
        val result: Int get() = Term.payload(resultRef)
        val isReal: Boolean get() = Term.isReal(operandRef)

        init {
            require(operand >= 0 && result >= 0) { "Absolute-value IDs must be nonnegative" }
        }
    }

    @InternalKlauseApi
    class WideAffine(val operand: WideAffineInt, val result: WideAffineInt) : AbsStorage
}

/** Exact `result = |operand|` over integer coordinates, real coordinates, or wide affine integer expressions. */
class Abs private constructor(
    @InternalKlauseApi
    val storage: AbsStorage,
) : Factor {
    /** Exact integer `result = |operand|`, without signed-word wraparound. */
    constructor(operand: Int, result: Int) : this(AbsStorage.Coordinates(Term.ofIntVar(operand), Term.ofIntVar(result)))

    @InternalKlauseApi
    constructor(operand: WideAffineInt, result: WideAffineInt) : this(AbsStorage.WideAffine(operand, result))

    /** Factories for real-valued absolute values. */
    companion object {
        /** Exact real `result = |operand|`, enforced by the selected arithmetic consumer. */
        fun real(operand: Int, result: Int): Abs =
            Abs(AbsStorage.Coordinates(Term.ofRealVar(operand), Term.ofRealVar(result)))
    }

    /** Operand coordinate id (`-1` for wide affine forms). */
    val operand: Int get() = (storage as? AbsStorage.Coordinates)?.operand ?: -1

    /** Result coordinate id (`-1` for wide affine forms). */
    val result: Int get() = (storage as? AbsStorage.Coordinates)?.result ?: -1

    /** Whether [operand] and [result] live in the source real namespace. */
    val isReal: Boolean get() = storage is AbsStorage.Coordinates && storage.isReal

    @InternalKlauseApi
    val affineOperand: WideAffineInt? get() = (storage as? AbsStorage.WideAffine)?.operand

    @InternalKlauseApi
    val affineResult: WideAffineInt? get() = (storage as? AbsStorage.WideAffine)?.result

    @InternalKlauseApi
    val isAffine: Boolean get() = storage is AbsStorage.WideAffine

    @InternalKlauseApi
    val isSimpleInteger: Boolean get() = storage is AbsStorage.Coordinates && !storage.isReal

    override val variables: VarList = when (storage) {
        is AbsStorage.WideAffine -> IntVars(
            (storage.operand.coefficients.keys + storage.result.coefficients.keys)
                .distinct().sorted().toIntArray(),
        )
        is AbsStorage.Coordinates -> {
            val ids = intArrayOf(storage.operand, storage.result).distinct().toIntArray()
            if (storage.isReal) RealVars(ids) else IntVars(ids)
        }
    }

    override fun remap(mapping: VarRemap): Factor = when (storage) {
        is AbsStorage.WideAffine -> Abs(storage.operand.remap(mapping), storage.result.remap(mapping))
        is AbsStorage.Coordinates -> Abs(
            AbsStorage.Coordinates(
                Term.remap(storage.operandRef, mapping),
                Term.remap(storage.resultRef, mapping),
            ),
        )
    }

    @InternalKlauseApi
    fun isSatisfied(at: (Int) -> BigInt): Boolean = when (storage) {
        is AbsStorage.WideAffine -> storage.operand.exactValue(at).abs() == storage.result.exactValue(at)
        is AbsStorage.Coordinates -> {
            check(!storage.isReal) { "integer satisfaction check requires an integer Abs" }
            at(storage.operand).abs() == at(storage.result)
        }
    }

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.ABS, build = ::buildKey)

    override fun remapStructuralHash(mapping: VarRemap): Int = when (storage) {
        is AbsStorage.WideAffine -> remap(mapping).structuralKey().hashCode()
        is AbsStorage.Coordinates -> hashRemappedKey(FactorKind.ABS, mapping, ::buildKey)
    }

    override val structuralKeyWeight: Int
        get() = when (storage) {
            is AbsStorage.WideAffine -> storage.operand.keyWeight + storage.result.keyWeight + 2
            is AbsStorage.Coordinates -> if (storage.isReal) 2 else super.structuralKeyWeight
        }

    private fun buildKey(sink: KeySink) {
        when (storage) {
            is AbsStorage.WideAffine -> {
                sink.bool(true)
                storage.operand.buildKey(sink)
                storage.result.buildKey(sink)
            }
            is AbsStorage.Coordinates -> {
                sink.bool(false)
                sink.termVar(storage.operandRef)
                sink.termVar(storage.resultRef)
            }
        }
    }

    override val linearForm: LinearForm = when (storage) {
        is AbsStorage.WideAffine -> LinearForm.Relaxation(
            listOf(
                storage.result.comparedTo(storage.operand, BIG_ONE, LinearOp.GE),
                storage.result.comparedTo(storage.operand, -BIG_ONE, LinearOp.GE),
            ),
        )
        is AbsStorage.Coordinates -> if (storage.isReal) {
            LinearForm.Relaxation(
                listOf(
                    Linear(
                        intArrayOf(), doubleArrayOf(), intArrayOf(storage.operand, storage.result),
                        doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0,
                    ),
                    Linear(
                        intArrayOf(), doubleArrayOf(), intArrayOf(storage.operand, storage.result),
                        doubleArrayOf(-1.0, -1.0), LinearOp.LE, 0.0,
                    ),
                ),
            )
        } else {
            LinearForm.Relaxation(
                listOf(
                    Linear(intArrayOf(1, -1), intArrayOf(storage.operand, storage.result), LinearOp.LE, 0),
                    Linear(intArrayOf(-1, -1), intArrayOf(storage.operand, storage.result), LinearOp.LE, 0),
                ),
            )
        }
    }
}

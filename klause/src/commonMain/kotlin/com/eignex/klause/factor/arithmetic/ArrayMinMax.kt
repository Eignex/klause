package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey

/**
 * `result = max(xs)` or `result = min(xs)` over integer or real coordinates.
 *
 * Integer extrema participate in finite propagation, local-search scoring, and LP relaxation.
 * Real extrema may include a constant operand. A numerical finite view selects an attaining
 * operand during search or completes the extremum at each leaf for enumeration.
 */
class ArrayMinMax private constructor(
    /** Extremum result coordinate id (integer when `!isReal`, real when [isReal]). */
    val result: Int,
    /** Operand coordinate ids (integer when `!isReal`, real when [isReal]). */
    val xs: IntArray,
    /** Select the maximum when true and the minimum otherwise. */
    val max: Boolean,
    /** Whether [result] and [xs] live in the source real namespace. */
    val isReal: Boolean,
    internal val leafEnforced: Boolean = false,
    // A literal is fixed even when a declared singleton coordinate has feasibility slack.
    internal val realConstant: Double? = null,
) : Factor {
    /** Integer extremum `result = max(xs)` or `result = min(xs)`. */
    constructor(result: Int, xs: IntArray, max: Boolean) : this(result, xs, max, isReal = false)

    /** Factories for real-valued extrema. */
    companion object {
        /** Exact real minimum or maximum, enforced by a selected complete arithmetic consumer. */
        fun real(result: Int, xs: IntArray, max: Boolean): ArrayMinMax =
            ArrayMinMax(result, xs, max, isReal = true)

        internal fun real(result: Int, xs: IntArray, max: Boolean, constant: Double?): ArrayMinMax =
            ArrayMinMax(result, xs, max, isReal = true, realConstant = constant)
    }

    init {
        require(xs.isNotEmpty()) { "ArrayMinMax needs at least one operand" }
        require(!leafEnforced || isReal) { "only real extrema carry leaf enforcement" }
        require(realConstant == null || (isReal && realConstant.isFinite()))
        if (isReal) require(result >= 0 && xs.all { it >= 0 })
    }

    internal fun leafEnforcedCopy(): ArrayMinMax {
        require(isReal) { "only real extrema carry leaf enforcement" }
        return ArrayMinMax(result, xs, max, isReal = true, leafEnforced = true, realConstant = realConstant)
    }

    override fun remap(mapping: VarRemap): Factor = if (isReal) {
        ArrayMinMax(
            mapping.real(result),
            IntArray(xs.size) { mapping.real(xs[it]) },
            max,
            isReal = true,
            leafEnforced = leafEnforced,
            realConstant = realConstant,
        )
    } else {
        ArrayMinMax(mapping.int(result), mapping.ints(xs), max)
    }

    // A single integer operand makes min/max degenerate to the plain equality `result = xs[0]`; the dedicated
    // propagator and relaxation carry no strength over the equality once the array is a singleton.
    @Suppress("UNUSED_PARAMETER")
    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction = if (!isReal && xs.size == 1) {
        Rewrite(
            if (result == xs[0]) emptyList()
            else listOf(Linear(intArrayOf(1, -1), intArrayOf(result, xs[0]), LinearOp.EQ, 0)),
        )
    } else {
        Unchanged
    }

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.ARRAY_MIN_MAX, ::buildKey)

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.ARRAY_MIN_MAX, mapping, ::buildKey)

    override val structuralKeyWeight: Int get() = if (isReal) {
        (xs.size.toLong() + if (realConstant == null) 2 else 3).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
    } else {
        super.structuralKeyWeight
    }

    private fun buildKey(sink: KeySink) {
        sink.bool(isReal)
        if (isReal) {
            sink.realVar(result)
            sink.bool(max)
            sink.bool(leafEnforced)
            sink.int(xs.size)
            for (operand in xs) sink.realVar(operand)
            realConstant?.let { sink.long(it.toRawBits()) }
        } else {
            sink.bool(max)
            sink.intVar(result)
            sink.sortedIntVars(xs)
        }
    }

    override val variables: VarList = if (isReal) {
        RealVars((intArrayOf(result) + xs).distinct().toIntArray())
    } else {
        SpanIntVars(xs + intArrayOf(result))
    }

    override val linearForm: LinearForm? = if (isReal) {
        LinearForm.Relaxation(
            xs.map { operand ->
                Linear(
                    intArrayOf(), doubleArrayOf(), intArrayOf(result, operand), doubleArrayOf(1.0, -1.0),
                    if (max) LinearOp.GE else LinearOp.LE, 0.0,
                )
            } + listOfNotNull(realConstant?.let {
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(result), doubleArrayOf(1.0),
                    if (max) LinearOp.GE else LinearOp.LE, it)
            }),
        )
    } else null
}

package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.util.collections.IntIntMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import kotlin.math.abs
import kotlin.math.ceil

internal class MixedExactLinearScore(
    private val row: LinearRow,
    private val indicator: Int = -1,
    private val whenOne: Boolean = true,
    interval: LinearRowSet.Interval<BigInt>? = null,
    private val impliedLit: Int = Lit.NONE,
) : Invariant {
    private val constants = row.constants as IntegralConstants
    private val scale = run {
        var maximum = bigIntOf(1)
        val bound = constants.exactBound.abs()
        if (bound > maximum) maximum = bound
        val lower = interval?.lower?.abs()
        val upper = interval?.upper?.abs()
        if (lower != null && lower > maximum) maximum = lower
        if (upper != null && upper > maximum) maximum = upper
        for (index in 0 until row.size) {
            val magnitude = constants.exactCoeff(index).abs()
            if (magnitude > maximum) maximum = magnitude
        }
        maximum
    }
    private val coefficients = DoubleArray(row.size) { BigFraction.of(constants.exactCoeff(it), scale).toDouble() }
    private val bound = BigFraction.of(constants.exactBound, scale).toDouble()
    private val lower = interval?.lower?.let { BigFraction.of(it, scale).toDouble() }
    private val upper = interval?.upper?.let { BigFraction.of(it, scale).toDouble() }
    private val index = IntIntMap.build(IntArray(row.size) { row.ref(it) }, IntArray(row.size) { it }, absent = -1)
    private val leaves = run {
        var size = 1
        while (size < row.size) size *= 2
        size
    }

    // A fixed reduction tree has no history-dependent update drift, including during probe rollback.
    override fun initialize(state: LocalSearchState, factorId: Int) {
        val tree = (state.refPayload[factorId] as? DoubleArray) ?: DoubleArray(2 * leaves).also {
            state.refPayload[factorId] = it
        }
        for (k in 0 until row.size) {
            val ref = row.ref(k)
            val value = when {
                Term.isBool(ref) -> {
                    val lit = Term.lit(ref)
                    if (Lit.evaluate(lit, state.assignment.boolValue(Lit.variable(lit)))) 1.0 else 0.0
                }
                Term.isInt(ref) -> state.assignment.intValue(Term.intVar(ref)).toDouble()
                else -> state.assignment.realValue(Term.realVar(ref))
            }
            tree[leaves + k] = coefficients[k] * value
        }
        for (k in leaves - 1 downTo 1) tree[k] = tree[2 * k] + tree[2 * k + 1]
    }

    private fun activity(state: LocalSearchState, factorId: Int, ref: Int, value: Double): Double {
        val tree = state.refPayload[factorId] as DoubleArray
        val k = index[ref]
        if (k < 0) return tree[1]
        var node = leaves + k
        var sum = coefficients[k] * value
        while (node > 1) {
            sum = if ((node and 1) == 0) sum + tree[node + 1] else tree[node - 1] + sum
            node /= 2
        }
        return sum
    }

    private fun update(state: LocalSearchState, factorId: Int, ref: Int, value: Double) {
        val k = index[ref]
        if (k < 0) return
        val tree = state.refPayload[factorId] as DoubleArray
        var node = leaves + k
        tree[node] = coefficients[k] * value
        while (node > 1) {
            node /= 2
            tree[node] = tree[2 * node] + tree[2 * node + 1]
        }
    }

    private fun score(
        state: LocalSearchState,
        activity: Double,
        changedInt: Int = -1,
        integer: Long = 0L,
        flippedBool: Int = -1,
    ): Int {
        if (indicator >= 0) {
            val value = if (indicator == changedInt) integer else state.assignment.intValue(indicator)
            if (value != (if (whenOne) 1L else 0L)) return 0
        }
        if (impliedLit != Lit.NONE) {
            val v = Lit.variable(impliedLit)
            val actual = state.assignment.boolValue(v)
            val truth = if (v == flippedBool) !actual else actual
            if (!Lit.evaluate(impliedLit, truth)) return 0
        }
        if (lower != null || upper != null) {
            val residual = when {
                lower != null && activity < lower -> lower - activity
                upper != null && activity > upper -> activity - upper
                activity.isFinite() -> return 0
                else -> return state.violationSoftCap
            }
            return maxOf(1, compressViolation(ceil(residual * 1_000_000.0).toLong(), state.violationSoftCap))
        }
        val difference = activity - bound
        if (!difference.isFinite()) return state.violationSoftCap
        val residual = when (row.relation) {
            LinearOp.LE -> maxOf(0.0, difference)
            LinearOp.GE -> maxOf(0.0, -difference)
            LinearOp.EQ -> abs(difference)
            LinearOp.NE -> if (difference == 0.0) 1.0 else 0.0
        }
        val holds = when (row.relation) {
            LinearOp.LE -> if (row.strict) difference < 0.0 else difference <= 0.0
            LinearOp.GE -> if (row.strict) difference > 0.0 else difference >= 0.0
            LinearOp.EQ -> difference == 0.0
            LinearOp.NE -> difference != 0.0
        }
        fun bodyDegree(): Int = if (!residual.isFinite()) state.violationSoftCap else
            maxOf(1, compressViolation(ceil(residual * 1_000_000.0).toLong(), state.violationSoftCap))
        if (row.activator == LinearRow.ALWAYS) return if (holds) 0 else bodyDegree()
        val actual = state.assignment.boolValue(row.activator)
        val wanted = if (row.activator == flippedBool) !actual else actual
        return reifiedDegree(wanted, holds, ::bodyDegree)
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        score(state, (state.refPayload[factorId] as DoubleArray)[1])

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = violationDegree(state, factorId) != 0

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        score(state, activity(state, factorId, Term.ofIntVar(intVar), newValue.toDouble()), intVar, newValue) -
            state.factorDegree[factorId]

    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int =
        score(state, activity(state, factorId, Term.ofRealVar(realVar), newValue)) - state.factorDegree[factorId]

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val posRef = Term.ofLit(Lit.make(boolVar, true))
        val negRef = Term.ofLit(Lit.make(boolVar, false))
        val current = state.assignment.boolValue(boolVar)
        val act = when {
            index[posRef] >= 0 -> activity(state, factorId, posRef, if (!current) 1.0 else 0.0)
            index[negRef] >= 0 -> activity(state, factorId, negRef, if (current) 1.0 else 0.0)
            else -> (state.refPayload[factorId] as DoubleArray)[1]
        }
        return score(state, act, flippedBool = boolVar) - state.factorDegree[factorId]
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val posRef = Term.ofLit(Lit.make(boolVar, true))
        val negRef = Term.ofLit(Lit.make(boolVar, false))
        val value = state.assignment.boolValue(boolVar)
        if (index[posRef] >= 0) update(state, factorId, posRef, if (value) 1.0 else 0.0)
        if (index[negRef] >= 0) update(state, factorId, negRef, if (!value) 1.0 else 0.0)
        return 0
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        update(state, factorId, Term.ofIntVar(intVar), state.assignment.intValue(intVar).toDouble())
        return 0
    }

    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int {
        update(state, factorId, Term.ofRealVar(realVar), state.assignment.realValue(realVar))
        return 0
    }
}

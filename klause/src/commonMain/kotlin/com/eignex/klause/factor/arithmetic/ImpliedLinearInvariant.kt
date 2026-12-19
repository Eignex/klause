package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.LinearCoeffIndex
import com.eignex.klause.factor.arithmetic.internals.initLinearSum
import com.eignex.klause.factor.bool.internals.linearDegree
import com.eignex.klause.factor.bool.internals.linearHolds
import com.eignex.klause.factor.bool.internals.snapLinearTarget
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.DegreeUpdatingInvariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink

internal class ImpliedLinearInvariant(
    private val activatorLit: Int,
    private val coeffs: LongArray,
    private val vars: IntArray,
    private val op: LinearOp,
    private val bound: Long,
) : DegreeUpdatingInvariant {

    private val activatorVar: Int = Lit.variable(activatorLit)
    private val activeTruth: Boolean = Lit.isPositive(activatorLit)
    private val coeffIndex = LinearCoeffIndex(coeffs, vars)

    private fun isActive(state: LocalSearchState): Boolean =
        state.assignment.boolValue(activatorVar) == activeTruth

    private fun impliedDegreeFor(sum: Long, active: Boolean, softCap: Int): Int =
        if (!active) 0 else linearDegree(sum, op, bound, softCap)

    override fun initialize(state: LocalSearchState, factorId: Int) = initLinearSum(state, factorId, coeffs, vars)

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        isActive(state) && !linearHolds(state.longPayload[factorId], op, bound)

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        impliedDegreeFor(state.longPayload[factorId], isActive(state), state.violationSoftCap)

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (boolVar != activatorVar) return 0
        val sum = state.longPayload[factorId]
        return impliedDegreeFor(sum, !isActive(state), state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        if (!isActive(state)) return 0
        val sum = state.longPayload[factorId]
        val coeff = coeffIndex.coeffOf(intVar)
        val newSum = sum + coeff * (newValue - state.assignment.intValue(intVar))
        return linearDegree(newSum, op, bound, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (boolVar != activatorVar) return 0
        val sum = state.longPayload[factorId]
        val active = isActive(state)
        return impliedDegreeFor(sum, active, state.violationSoftCap) -
            impliedDegreeFor(sum, !active, state.violationSoftCap)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val oldSum = state.longPayload[factorId]
        val newSum = updateSum(state, factorId, intVar, oldValue)
        if (!isActive(state)) return 0
        return linearDegree(newSum, op, bound, state.violationSoftCap) -
            linearDegree(oldSum, op, bound, state.violationSoftCap)
    }

    override fun applyBoolFlipDegree(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        violationDegree(state, factorId)

    override fun applyIntSetDegree(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        updateSum(state, factorId, intVar, oldValue)
        return violationDegree(state, factorId)
    }

    private fun updateSum(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Long {
        val coeff = coeffIndex.coeffOf(intVar)
        val sum = state.longPayload[factorId] + coeff * (state.assignment.intValue(intVar) - oldValue)
        state.longPayload[factorId] = sum
        return sum
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isActive(state)) return
        val sum = state.longPayload[factorId]
        if (linearHolds(sum, op, bound)) return
        sink.addBoolFlip(activatorVar)
        if (op == LinearOp.NE) {
            forEachRepairTerm(state) { i ->
                val c = coeffs[i]
                if (c != 0L) {
                    val v = vars[i]
                    val cur = state.assignment.intValue(v)
                    val d = state.rootDomains[v]
                    if (cur > d.min) sink.addChannelingIntSet(state, v, d.lower(cur))
                    if (cur < d.max) sink.addChannelingIntSet(state, v, d.higher(cur))
                }
            }
            return
        }
        forEachRepairTerm(state) { i ->
            val c = coeffs[i]
            if (c != 0L) {
                val v = vars[i]
                val cur = state.assignment.intValue(v)
                val sumWithout = sum - c * cur
                val target = snapLinearTarget(op, bound, c, sumWithout, wantHolds = true)
                if (target != null) {
                    val domain = state.rootDomains[v]
                    val clamped = domain.clamp(target)
                    if (clamped != cur) sink.addChannelingIntSet(state, v, clamped)
                    if (op == LinearOp.LE || op == LinearOp.GE) {
                        val rounded = snapLinearTarget(op, bound, c, sumWithout, wantHolds = true, domain = domain)
                        if (rounded != null && rounded != clamped && rounded != cur &&
                            linearHolds(sumWithout + c * rounded, op, bound)
                        ) {
                            sink.addChannelingIntSet(state, v, rounded)
                        }
                    }
                }
            }
        }
    }

    private inline fun forEachRepairTerm(state: LocalSearchState, action: (Int) -> Unit) {
        val n = vars.size
        if (n <= REPAIR_SAMPLE_CAP) {
            for (i in 0 until n) action(i)
        } else {
            val rng = state.rng
            repeat(REPAIR_SAMPLE_CAP) { action(rng.nextInt(n)) }
        }
    }

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        if (flippedVar != activatorVar) return
        if (linearHolds(state.longPayload[factorId], op, bound)) return
        if (isActive(state)) {
            state.boolBreakCount[activatorVar]--
            state.boolMakeCount[activatorVar]++
        } else {
            state.boolMakeCount[activatorVar]--
            state.boolBreakCount[activatorVar]++
        }
    }

    override val maintainsIntBreakMakeIncrementallyForIntSet: Boolean get() = true

    override fun updateIntBreakMakeForIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        val newSum = state.longPayload[factorId]
        val coeff = coeffIndex.coeffOf(intVar)
        val newValue = state.assignment.intValue(intVar)
        val oldSum = newSum - coeff * (newValue - oldValue)
        val oldHolds = linearHolds(oldSum, op, bound)
        val newHolds = linearHolds(newSum, op, bound)
        if (oldHolds == newHolds) return
        val delta = if (oldHolds) 1 else -1
        if (isActive(state)) {
            state.boolMakeCount[activatorVar] += delta
        } else {
            state.boolBreakCount[activatorVar] += delta
        }
    }

    private companion object {
        const val REPAIR_SAMPLE_CAP: Int = 256
    }
}

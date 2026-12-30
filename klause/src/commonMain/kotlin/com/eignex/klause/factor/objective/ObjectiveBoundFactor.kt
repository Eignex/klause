package com.eignex.klause.factor.objective

import com.eignex.klause.factor.arithmetic.LINEAR_REPAIR_SAMPLE_CAP
import com.eignex.klause.factor.arithmetic.forEachRepairIndex
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.TWO_POW_63
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.IntSwapSet
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedSub
import com.eignex.util.numbers.subExactOrNull
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.nextDown

internal fun objectiveBoundOverlay(
    problem: BakedProblem,
    objective: LinearObjective,
): Pair<BakedProblem, MutableObjectiveBound>? {
    val bound = MutableObjectiveBound(objective.constant)
    val factor = ObjectiveBoundFactor.of(objective, bound) ?: return null
    return BakedProblem.withObjectiveBound(problem, factor) to bound
}

internal fun objectiveBoundOverlay(
    problem: Problem,
    objective: LinearObjective,
): Pair<Problem, MutableObjectiveBound>? {
    val bound = MutableObjectiveBound(objective.constant)
    val factor = ObjectiveBoundFactor.of(objective, bound) ?: return null
    return problem.withFactors(problem.factors.toList() + factor) to bound
}

// The minimize engine tightens this at each incumbent, so the bound factor turns "beat the incumbent" into
// ordinary repair. Inactive until the first incumbent.
internal class MutableObjectiveBound(private val objectiveConstant: Long = 0L) {
    var active: Boolean = false
        private set

    // Strict upper limit on the integer variable sum `Σ boolWeights·b + Σ intCoeffs·i` (`sum < strictUpper`).
    // Storing the incumbent sum directly avoids underflow when tightening below `Long.MIN_VALUE`.
    var strictUpper: Long = Long.MAX_VALUE
        private set

    // For a sum kept in floating point (`sum ≤ realLimit`).
    var realLimit: Double = Double.POSITIVE_INFINITY
        private set

    // The next feasible integer variable sum must be strictly below `sum`.
    fun tightenBelowSum(sum: Long) {
        strictUpper = if (active) minOf(strictUpper, sum) else sum
        val floatSum = sum.toDouble()
        val limit = minOf(floatSum - REAL_IMPROVEMENT * maxOf(1.0, abs(floatSum)), floatSum.nextDown())
        realLimit = if (active) minOf(realLimit, limit) else limit
        active = true
    }

    // The next feasible floating-point variable sum must beat `sum` by a relative margin scaled by the smaller of
    // the variable sum and the full objective so neither a huge constant nor cancellation inflates the step.
    fun tightenBelowRealSum(sum: Double, objectiveValue: Double = sum + objectiveConstant.toDouble()) {
        if (!sum.isFinite()) return
        val magnitude = if (objectiveValue.isFinite()) minOf(abs(sum), abs(objectiveValue)) else abs(sum)
        val limit = minOf(sum - REAL_IMPROVEMENT * maxOf(1.0, magnitude), sum.nextDown())
        realLimit = if (active) minOf(realLimit, limit) else limit
        active = true
    }

    // The next feasible sum must strictly beat `objectiveValue`; a floating-point sum by a relative margin.
    fun tightenBelow(objectiveValue: Double) {
        if (!objectiveValue.isFinite()) return
        val shifted = objectiveValue - objectiveConstant.toDouble()
        val upper = ceil(shifted)
        val sum = when {
            upper <= Long.MIN_VALUE.toDouble() -> Long.MIN_VALUE
            upper >= TWO_POW_63 -> Long.MAX_VALUE
            else -> upper.toLong()
        }
        strictUpper = if (active) minOf(strictUpper, sum) else sum
        val magnitude = minOf(abs(shifted), abs(objectiveValue))
        val limit = minOf(shifted - REAL_IMPROVEMENT * maxOf(1.0, magnitude), shifted.nextDown())
        realLimit = if (active) minOf(realLimit, limit) else limit
        active = true
    }

    private companion object {
        const val REAL_IMPROVEMENT: Double = 1e-9
    }
}

// LS-only soft constraint `Σ boolWeights·b + Σ intCoeffs·i ≤ bound`, so `cost == 0` means the hard constraints
// hold and the objective beats the incumbent. Its propagator is `NoPropagator`: branch-and-bound already enforces
// the objective in CP.
internal class ObjectiveBoundFactor(
    private val objectiveBoolVars: IntArray,
    internal val boolWeights: LongArray,
    private val objectiveIntVars: IntArray,
    internal val intCoeffs: LongArray,
    internal val bound: MutableObjectiveBound,
    internal val realVars: IntArray = emptyIntArray(),
    internal val realCoeffs: DoubleArray = emptyDoubleArray(),
) : KeyedFactor(FactorKind.OBJECTIVE_BOUND) {

    override val variables: VarList =
        MixedVars(spanInts = objectiveIntVars, boolVars = objectiveBoolVars, reals = realVars)

    override fun remap(mapping: VarRemap): Factor = ObjectiveBoundFactor(
        mapping.bools(boolVars),
        boolWeights,
        mapping.ints(intVars),
        intCoeffs,
        bound,
        mapping.reals(realVars),
        realCoeffs,
    )

    internal override fun buildKey(sink: KeySink) {
        sink.sortedBoolVars(boolVars)
        sink.sortedIntVars(intVars)
    }

    companion object {
        fun of(objective: LinearObjective, bound: MutableObjectiveBound): ObjectiveBoundFactor? {
            val boolVars = objective.boolWeightValues.indices.filter { objective.boolWeightValues[it] != 0L }
            val intVars = objective.intCoefficientValues.indices.filter { objective.intCoefficientValues[it] != 0L }
            val realVars = objective.realCoefficientValues.indices.filter { objective.realCoefficientValues[it] != 0.0 }
            if (boolVars.isEmpty() && intVars.isEmpty() && realVars.isEmpty()) return null
            return ObjectiveBoundFactor(
                boolVars.toIntArray(),
                LongArray(boolVars.size) { objective.boolWeightValues[boolVars[it]] },
                intVars.toIntArray(),
                LongArray(intVars.size) { objective.intCoefficientValues[intVars[it]] },
                bound,
                realVars.toIntArray(),
                DoubleArray(realVars.size) { objective.realCoefficientValues[realVars[it]] },
            )
        }
    }
}

internal class ObjectiveBoundInvariant(
    private val boolVars: IntArray,
    private val boolWeights: LongArray,
    private val intVars: IntArray,
    private val intCoeffs: LongArray,
    private val bound: MutableObjectiveBound,
) : Invariant {

    // Indexed so a move reads one weight instead of scanning an objective that may have thousands of terms.
    private val boolIndex = IntIntMap.build(boolVars, IntArray(boolVars.size) { it }, absent = -1)
    private val intIndex = IntIntMap.build(intVars, IntArray(intVars.size) { it }, absent = -1)

    private fun boolWeightOf(boolVar: Int): Long = boolIndex[boolVar].let { if (it < 0) 0L else boolWeights[it] }

    private fun intCoeffOf(intVar: Int): Long = intIndex[intVar].let { if (it < 0) 0L else intCoeffs[it] }

    private fun degree(state: LocalSearchState, sum: Long): Int {
        if (!bound.active) return 0
        val limit = bound.strictUpper
        if (sum < limit) return 0
        return compressViolation(saturatedAdd(saturatedSub(sum, limit), 1L), state.violationSoftCap)
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val previous = state.refPayload[factorId] as ObjectiveRepairPool?
        val pool = previous?.reset() ?: repairPool(boolVars.size, intVars.size, 0)
        state.refPayload[factorId] = pool
        var sum = 0L
        for (i in boolVars.indices) {
            val value = state.assignment.boolValue(boolVars[i])
            if (value) sum += boolWeights[i]
            pool?.updateBool(i, value, boolWeights[i])
        }
        for (i in intVars.indices) {
            sum += intCoeffs[i] * state.assignment.intValue(intVars[i])
            pool?.updateInt(i, state, intVars[i], intCoeffs[i])
        }
        state.longPayload[factorId] = sum
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        bound.active && state.longPayload[factorId] >= bound.strictUpper

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        degree(state, state.longPayload[factorId])

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (!bound.active) return 0
        val w = boolWeightOf(boolVar)
        if (w == 0L) return 0
        val cur = state.longPayload[factorId]
        val newSum = if (state.assignment.boolValue(boolVar)) cur - w else cur + w
        return degree(state, newSum) - state.factorDegree[factorId]
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        if (!bound.active) return 0
        val c = intCoeffOf(intVar)
        if (c == 0L) return 0
        val old = state.assignment.intValue(intVar)
        val newSum = state.longPayload[factorId] + c * (newValue - old)
        return degree(state, newSum) - state.factorDegree[factorId]
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        val i = boolIndex[boolVar]
        if (i < 0) return
        val value = state.assignment.boolValue(boolVar)
        if (value) state.longPayload[factorId] += boolWeights[i] else state.longPayload[factorId] -= boolWeights[i]
        val pool = state.refPayload[factorId] as ObjectiveRepairPool?
        pool?.updateBool(i, value, boolWeights[i])
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        val i = intIndex[intVar]
        if (i < 0) return
        state.longPayload[factorId] += intCoeffs[i] * (state.assignment.intValue(intVar) - oldValue)
        val pool = state.refPayload[factorId] as ObjectiveRepairPool?
        pool?.updateInt(i, state, intVar, intCoeffs[i])
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!bound.active || state.longPayload[factorId] < bound.strictUpper) return
        val pool = state.refPayload[factorId] as ObjectiveRepairPool?
        proposeLoweringSteps(state, boolVars, boolWeights, intVars, intCoeffs, sink, pool, 0) {}
    }
}

// Near an incumbent a dense objective may have only a handful of lowering terms. Sampling the
// whole row can miss all of them. Maintain their positions alongside the sum for wide rows.
private fun repairPool(bools: Int, ints: Int, reals: Int): ObjectiveRepairPool? =
    if (bools.toLong() + ints + reals > LINEAR_REPAIR_SAMPLE_CAP) ObjectiveRepairPool(bools, ints, reals) else null

private class ObjectiveRepairPool(bools: Int, ints: Int, reals: Int) {
    private val flips = IntSwapSet(bools)
    private val steps = IntSwapSet(ints)
    private val shifts = IntSwapSet(reals)

    private val ordered = IntArray(LINEAR_REPAIR_SAMPLE_CAP)

    fun reset(): ObjectiveRepairPool = apply {
        flips.clear()
        steps.clear()
        shifts.clear()
    }

    // Swap removal changes order. Restore the original tie order when every repair fits.
    private inline fun inOrder(terms: IntSwapSet, action: (Int) -> Unit) {
        for (i in 0 until terms.size) ordered[i] = terms[i]
        ordered.sort(0, terms.size)
        for (i in 0 until terms.size) action(ordered[i])
    }

    inline fun propose(state: LocalSearchState, flip: (Int) -> Unit, step: (Int) -> Unit, shift: (Int) -> Unit) {
        val discrete = flips.size.toLong() + steps.size
        val size = discrete + shifts.size
        if (size <= LINEAR_REPAIR_SAMPLE_CAP) {
            inOrder(flips, flip)
            inOrder(steps, step)
            inOrder(shifts, shift)
            return
        }
        forEachObjectiveIndex(state, size) { index ->
            when {
                index < flips.size -> flip(flips[index.toInt()])
                index < discrete -> step(steps[(index - flips.size).toInt()])
                else -> shift(shifts[(index - discrete).toInt()])
            }
        }
    }

    fun updateBool(i: Int, value: Boolean, weight: Long) {
        if (weight != 0L && value == (weight > 0L)) flips.add(i) else flips.remove(i)
    }

    fun updateInt(i: Int, state: LocalSearchState, variable: Int, weight: Long) {
        val domain = state.rootDomains[variable]
        val value = state.assignment.intValue(variable)
        val lowers = if (weight > 0L) value > domain.min else value < domain.max
        if (lowers) steps.add(i) else steps.remove(i)
    }

    fun updateReal(i: Int, state: LocalSearchState, variable: Int, weight: Double) {
        val value = state.assignment.realValue(variable)
        val lowers = if (weight > 0.0) {
            value > state.problem.realLower[variable]
        } else {
            value < state.problem.realUpper[variable]
        }
        if (lowers) shifts.add(i) else shifts.remove(i)
    }
}

// The three variable spaces share one sample. Their combined width can exceed an Int.
private inline fun forEachObjectiveIndex(state: LocalSearchState, size: Long, action: (Long) -> Unit) {
    if (size <= Int.MAX_VALUE) {
        forEachRepairIndex(state, size.toInt()) { action(it.toLong()) }
    } else {
        repeat(LINEAR_REPAIR_SAMPLE_CAP) { action(state.rng.nextLong(size)) }
    }
}

private inline fun proposeLoweringSteps(
    state: LocalSearchState,
    boolVars: IntArray,
    boolWeights: LongArray,
    intVars: IntArray,
    intCoeffs: LongArray,
    sink: MoveSink,
    pool: ObjectiveRepairPool?,
    realCount: Int,
    lowerReal: (Int) -> Unit,
) {
    if (pool == null) {
        for (i in boolVars.indices) sink.addLoweringFlip(state, boolVars[i], boolWeights[i])
        for (i in intVars.indices) sink.addLoweringStep(state, intVars[i], intCoeffs[i])
        for (i in 0 until realCount) lowerReal(i)
        return
    }
    pool.propose(
        state,
        { i -> sink.addChannelingBoolFlip(state, boolVars[i]) },
        { i -> sink.addLoweringStep(state, intVars[i], intCoeffs[i]) },
        lowerReal,
    )
}

// For sums a `Long` cannot carry exactly. The ratchet only steers search and every incumbent is evaluated from its
// assignment, so a rounded sum costs steering accuracy, never a wrong objective.
internal class FloatObjectiveBoundInvariant(
    private val boolVars: IntArray,
    private val boolWeights: LongArray,
    private val intVars: IntArray,
    private val intCoeffs: LongArray,
    private val realVars: IntArray,
    private val realCoeffs: DoubleArray,
    private val bound: MutableObjectiveBound,
) : Invariant {
    private val boolIndex = IntIntMap.build(boolVars, IntArray(boolVars.size) { it }, absent = -1)
    private val intIndex = IntIntMap.build(intVars, IntArray(intVars.size) { it }, absent = -1)
    private val realIndex = IntIntMap.build(realVars, IntArray(realVars.size) { it }, absent = -1)

    private class Cell(var sum: Double, val pool: ObjectiveRepairPool?)

    private fun cell(state: LocalSearchState, factorId: Int): Cell = state.refPayload[factorId] as Cell

    internal fun currentSum(state: LocalSearchState, factorId: Int): Double = cell(state, factorId).sum

    private fun degree(state: LocalSearchState, sum: Double): Int {
        if (!bound.active) return 0
        val overshoot = sum - bound.realLimit
        if (!(overshoot > 0.0)) return 0
        val ceiled = ceil(overshoot)
        val raw = if (ceiled >= TWO_POW_63) Long.MAX_VALUE else ceiled.toLong()
        return compressViolation(raw, state.violationSoftCap)
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val previous = state.refPayload[factorId] as Cell?
        val pool = previous?.pool?.reset() ?: repairPool(boolVars.size, intVars.size, realVars.size)
        var sum = 0.0
        for (i in boolVars.indices) {
            val value = state.assignment.boolValue(boolVars[i])
            if (value) sum += boolWeights[i].toDouble()
            pool?.updateBool(i, value, boolWeights[i])
        }
        for (i in intVars.indices) {
            sum += intCoeffs[i].toDouble() * state.assignment.intValue(intVars[i]).toDouble()
            pool?.updateInt(i, state, intVars[i], intCoeffs[i])
        }
        for (i in realVars.indices) {
            sum += realCoeffs[i] * state.assignment.realValue(realVars[i])
            pool?.updateReal(i, state, realVars[i], realCoeffs[i])
        }
        state.refPayload[factorId] = Cell(sum, pool)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        bound.active && cell(state, factorId).sum > bound.realLimit

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = degree(state, cell(state, factorId).sum)

    private fun boolStep(boolVar: Int, flippedFrom: Boolean): Double {
        val i = boolIndex[boolVar]
        if (i < 0) return 0.0
        return if (flippedFrom) -boolWeights[i].toDouble() else boolWeights[i].toDouble()
    }

    private fun intCoeff(intVar: Int): Double = intIndex[intVar].let { if (it < 0) 0.0 else intCoeffs[it].toDouble() }

    private fun realCoeff(realVar: Int): Double = realIndex[realVar].let { if (it < 0) 0.0 else realCoeffs[it] }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (!bound.active) return 0
        return degree(state, cell(state, factorId).sum + boolStep(boolVar, state.assignment.boolValue(boolVar))) -
            state.factorDegree[factorId]
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        if (!bound.active) return 0
        val step = intCoeff(intVar) * exactIntDiffAsDouble(newValue, state.assignment.intValue(intVar))
        return degree(state, cell(state, factorId).sum + step) - state.factorDegree[factorId]
    }

    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int {
        if (!bound.active) return 0
        val step = realCoeff(realVar) * (newValue - state.assignment.realValue(realVar))
        return degree(state, cell(state, factorId).sum + step) - state.factorDegree[factorId]
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        val i = boolIndex[boolVar]
        if (i < 0) return
        val value = state.assignment.boolValue(boolVar)
        val cell = cell(state, factorId)
        cell.sum += if (value) boolWeights[i].toDouble() else -boolWeights[i].toDouble()
        cell.pool?.updateBool(i, value, boolWeights[i])
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        val i = intIndex[intVar]
        if (i < 0) return
        val cell = cell(state, factorId)
        cell.sum += intCoeffs[i].toDouble() * exactIntDiffAsDouble(state.assignment.intValue(intVar), oldValue)
        cell.pool?.updateInt(i, state, intVar, intCoeffs[i])
    }

    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double) {
        val i = realIndex[realVar]
        if (i < 0) return
        val cell = cell(state, factorId)
        cell.sum += realCoeffs[i] * (state.assignment.realValue(realVar) - oldValue)
        cell.pool?.updateReal(i, state, realVar, realCoeffs[i])
    }

    // Each continuous term moves by the whole overshoot.
    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!bound.active) return
        val cell = cell(state, factorId)
        val overshoot = cell.sum - bound.realLimit
        if (!(overshoot > 0.0)) return
        proposeLoweringSteps(state, boolVars, boolWeights, intVars, intCoeffs, sink, cell.pool, realVars.size) { i ->
            val r = realVars[i]
            val target = state.assignment.realValue(r) - overshoot / realCoeffs[i]
            val clamped = target.coerceIn(state.problem.realLower[r], state.problem.realUpper[r])
            if (clamped.isFinite() && clamped != state.assignment.realValue(r)) sink.addRealSet(r, clamped)
        }
    }
}

// The objective counterpart of needsExactSum.
internal fun objectiveSumIsWide(
    boolWeights: LongArray,
    intVars: IntArray,
    intCoeffs: LongArray,
    domains: Array<IntDomain>,
    constant: Long = 0L,
): Boolean {
    var total = abs(constant.toDouble())
    for (w in boolWeights) total += abs(w.toDouble())
    for (i in intVars.indices) {
        val d = domains[intVars[i]]
        total += abs(intCoeffs[i].toDouble()) * maxOf(abs(d.min.toDouble()), abs(d.max.toDouble()))
    }
    return total >= WIDE_SUM_LIMIT
}

private const val WIDE_SUM_LIMIT: Double = (1L shl 61).toDouble()

private fun exactIntDiffAsDouble(to: Long, from: Long): Double =
    subExactOrNull(to, from)?.toDouble() ?: (to.toDouble() - from.toDouble())

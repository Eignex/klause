package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.LINEAR_PAIR_SAMPLE_CAP
import com.eignex.klause.factor.arithmetic.LINEAR_REPAIR_SAMPLE_CAP
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.internals.LinearCoeffIndex
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.holds
import com.eignex.klause.localsearch.ChannelingSink
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.VariableJumpInvariant
import com.eignex.klause.localsearch.factor.bool.internals.linearDegree
import com.eignex.klause.localsearch.factor.bool.internals.reifiedDegree
import com.eignex.klause.localsearch.factor.bool.internals.snapLinearTarget
import com.eignex.klause.solution.Move.BoolFlip
import com.eignex.klause.solution.Move.IntSet
import kotlin.random.Random

// A wide row is sampled afresh each pick: enumerating it floods one pick with more candidates than the
// deadline can score, while successive samples still cover different slices of the row.
internal inline fun forEachRepairIndex(state: LocalSearchState, size: Int, action: (Int) -> Unit) {
    if (size <= LINEAR_REPAIR_SAMPLE_CAP) {
        for (i in 0 until size) action(i)
    } else {
        repeat(LINEAR_REPAIR_SAMPLE_CAP) { action(state.rng.nextInt(size)) }
    }
}

internal inline fun forEachLinearRepairPair(n: Int, rng: Random, tryPair: (Int, Int) -> Unit) {
    if (n.toLong() * (n - 1) / 2 <= LINEAR_PAIR_SAMPLE_CAP) {
        for (a in 0 until n) for (b in a + 1 until n) tryPair(a, b)
    } else {
        repeat(LINEAR_PAIR_SAMPLE_CAP) {
            val a = rng.nextInt(n)
            val b = rng.nextInt(n)
            if (a != b) tryPair(a, b)
        }
    }
}

// Compact 64-bit integer linear invariant covering unconditional, implied, and equivalent rows.
internal class LinearInvariant(
    private val coeffs: LongArray,
    private val vars: IntArray,
    private val op: LinearOp,
    private val bound: Long,
    private val reification: Linear.Reification = Linear.Reification.NONE,
    private val activatorLit: Int = Lit.NONE,
) : Invariant, VariableJumpInvariant {

    private val activatorVar: Int = if (activatorLit == Lit.NONE) -1 else Lit.variable(activatorLit)
    private val activeTruth: Boolean = activatorLit != Lit.NONE && Lit.isPositive(activatorLit)

    // Keep x and y of x - y on the invariant itself. Scoring and applying a move both need the sign.
    private val positiveVar: Int
    private val negativeVar: Int
    private val coeffIndex: LinearCoeffIndex?

    init {
        val binary = vars.size == 2 && vars[0] != vars[1]
        if (binary && (coeffs[0] == 1L || coeffs[0] == -1L) && coeffs[1] == -coeffs[0]) {
            positiveVar = if (coeffs[0] == 1L) vars[0] else vars[1]
            negativeVar = if (coeffs[0] == 1L) vars[1] else vars[0]
            coeffIndex = null
        } else {
            positiveVar = -1
            negativeVar = -1
            coeffIndex = LinearCoeffIndex(coeffs, vars)
        }
    }

    private fun coeffOf(intVar: Int): Long {
        if (coeffIndex != null) return coeffIndex.coeffOf(intVar)
        return when (intVar) {
            positiveVar -> 1L
            negativeVar -> -1L
            else -> 0L
        }
    }

    // Term indices in ascending |coeff| (zeros excluded, ties by position) let channeling stop
    // at the first admissible partner whose coefficient divides the drift.
    private val byAbsCoeff: IntArray by lazy {
        val nonZero = (0 until vars.size).filter { coeffs[it] != 0L }
        nonZero.sortedBy { if (coeffs[it] < 0) -coeffs[it] else coeffs[it] }.toIntArray()
    }

    private fun isActive(state: LocalSearchState): Boolean =
        activatorVar < 0 || state.assignment.boolValue(activatorVar) == activeTruth

    private fun degreeFor(sum: Long, active: Boolean, softCap: Int): Int = when (reification) {
        Linear.Reification.NONE -> linearDegree(sum, op, bound, softCap)
        Linear.Reification.IMPLIED -> if (!active) 0 else linearDegree(sum, op, bound, softCap)
        Linear.Reification.EQUIVALENT ->
            reifiedDegree(active, op.holds(sum, bound)) { linearDegree(sum, op, bound, softCap) }
    }

    override fun initialize(state: LocalSearchState, factorId: Int) = initLinearSum(state, factorId, coeffs, vars)

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val holds = op.holds(state.longPayload[factorId], bound)
        return when (reification) {
            Linear.Reification.NONE -> !holds
            Linear.Reification.IMPLIED -> isActive(state) && !holds
            Linear.Reification.EQUIVALENT -> isActive(state) != holds
        }
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        degreeFor(state.longPayload[factorId], isActive(state), state.violationSoftCap)

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (boolVar != activatorVar) return 0
        val sum = state.longPayload[factorId]
        val active = isActive(state)
        val cap = state.violationSoftCap
        return degreeFor(sum, !active, cap) - degreeFor(sum, active, cap)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return 0
        val coeff = coeffOf(intVar)
        val old = state.assignment.intValue(intVar)
        val sum = state.longPayload[factorId]
        val newSum = sum + coeff * (newValue - old)
        val cap = state.violationSoftCap
        return degreeFor(newSum, active, cap) - degreeFor(sum, active, cap)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        state.longPayload[factorId] += coeffOf(intVar) * (state.assignment.intValue(intVar) - oldValue)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val sum = state.longPayload[factorId]
        val active = isActive(state)
        val holds = op.holds(sum, bound)
        when (reification) {
            Linear.Reification.NONE -> if (holds) return
            Linear.Reification.IMPLIED -> {
                if (!active || holds) return
                sink.addBoolFlip(activatorVar)
            }
            Linear.Reification.EQUIVALENT -> {
                if (active == holds) return
                proposeReifiedRepairs(state, sum, active, sink)
                return
            }
        }
        if (op == LinearOp.NE) {
            // sum == bound, so any single shift of a nonzero-coefficient term breaks the equality.
            forEachRepairTerm(state) { i ->
                val v = vars[i]
                val c = coeffs[i]
                if (c != 0L) {
                    val cur = state.assignment.intValue(v)
                    val d = state.rootDomains[v]
                    if (cur > d.min) sink.addChannelingIntSet(state, v, d.lower(cur))
                    if (cur < d.max) sink.addChannelingIntSet(state, v, d.higher(cur))
                }
            }
            return
        }
        var sideTargets: ArrayList<IntSet>? = null
        forEachRepairTerm(state) { i ->
            val v = vars[i]
            val c = coeffs[i]
            if (c != 0L) {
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
                            op.holds(sumWithout + c * rounded, bound)
                        ) {
                            val targets = sideTargets ?: ArrayList<IntSet>().also { sideTargets = it }
                            targets.add(IntSet(v, rounded))
                        }
                    }
                }
            }
        }
        for (target in sideTargets.orEmpty()) sink.addChannelingIntSet(state, target.varId, target.newValue)
    }

    private fun proposeReifiedRepairs(state: LocalSearchState, sum: Long, aux: Boolean, sink: MoveSink) {
        sink.addBoolFlip(activatorVar)
        val auxFlipMove = BoolFlip(activatorVar)
        forEachRepairTerm(state) { i ->
            val v = vars[i]
            val c = coeffs[i]
            if (c != 0L) {
                val cur = state.assignment.intValue(v)
                val sumWithout = sum - c * cur
                val targetSame = snapLinearTarget(op, bound, c, sumWithout, aux)
                if (targetSame != null) {
                    val clamped = state.rootDomains[v].clamp(targetSame)
                    if (clamped != cur && aux == op.holds(sumWithout + c * clamped, bound)) {
                        sink.addChannelingIntSet(state, v, clamped)
                    }
                }
                val targetOpp = snapLinearTarget(op, bound, c, sumWithout, !aux)
                if (targetOpp != null) {
                    val clamped = state.rootDomains[v].clamp(targetOpp)
                    if (clamped != cur && !aux == op.holds(sumWithout + c * clamped, bound)) {
                        sink.addCompound(listOf(auxFlipMove, IntSet(v, clamped)))
                    }
                }
            }
        }
        if (op != LinearOp.LE && op != LinearOp.GE) return
        forEachRepairTerm(state) { i ->
            val v = vars[i]
            val c = coeffs[i]
            if (c != 0L) {
                val cur = state.assignment.intValue(v)
                val sumWithout = sum - c * cur
                val domain = state.rootDomains[v]
                for (wantHolds in booleanArrayOf(aux, !aux)) {
                    val target = snapLinearTarget(op, bound, c, sumWithout, wantHolds) ?: continue
                    val rounded = snapLinearTarget(op, bound, c, sumWithout, wantHolds, domain) ?: continue
                    if (rounded == domain.clamp(target) || rounded == cur ||
                        wantHolds != op.holds(sumWithout + c * rounded, bound)
                    ) continue
                    if (wantHolds == aux) {
                        sink.addChannelingIntSet(state, v, rounded)
                    } else {
                        sink.addCompound(listOf(auxFlipMove, IntSet(v, rounded)))
                    }
                }
            }
        }
    }

    override fun proposeIntJumps(state: LocalSearchState, factorId: Int, intVar: Int, sink: MoveSink) {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return
        val c = coeffOf(intVar)
        if (c == 0L) return
        val cur = state.assignment.intValue(intVar)
        val sumWithout = state.longPayload[factorId] - c * cur
        val want = reification != Linear.Reification.EQUIVALENT || active
        val domain = state.rootDomains[intVar]
        val target = snapLinearTarget(op, bound, c, sumWithout, want, domain)
            ?: snapLinearTarget(op, bound, c, sumWithout, want)?.let(domain::clamp)
            ?: return
        if (target != cur) sink.addChannelingIntSet(state, intVar, target)
    }

    private inline fun forEachRepairTerm(state: LocalSearchState, action: (Int) -> Unit) =
        forEachRepairIndex(state, vars.size, action)

    val canContributeChanneling: Boolean
        get() = op == LinearOp.EQ && when (reification) {
            Linear.Reification.NONE -> vars.size > 1
            Linear.Reification.EQUIVALENT -> vars.size == 1
            Linear.Reification.IMPLIED -> false
        }

    override fun contributeChanneling(
        state: LocalSearchState,
        factorId: Int,
        intVar: Int,
        oldValue: Long,
        newValue: Long,
        sink: ChannelingSink,
    ) {
        if (!canContributeChanneling) return
        when (reification) {
            Linear.Reification.NONE -> {
                // Keeps a satisfied EQ balanced by counter-shifting one partner. A violated EQ is what the
                // move is repairing, so a counter-shift would undo it.
                if (state.violated.contains(factorId)) return
                val coeffV = coeffOf(intVar)
                if (coeffV == 0L) return
                val drift = coeffV * (newValue - oldValue)
                for (i in byAbsCoeff) {
                    val u = vars[i]
                    if (u == intVar || sink.isPinned(u) || !state.moveSink.allowsInt(u)) continue
                    val cu = coeffs[i]
                    if (drift % cu != 0L) continue
                    val uShift = -drift / cu
                    val curU = state.assignment.intValue(u)
                    val newU = curU + uShift
                    if (newU == curU || newU !in state.rootDomains[u]) continue
                    sink.add(IntSet(u, newU))
                    sink.pin(u)
                    return
                }
            }
            Linear.Reification.EQUIVALENT -> {
                // A single-var EQ indicator tracks its body's truth within the same move.
                if (state.assumptions.isFrozenBool(activatorVar)) return
                val shouldHold = coeffs[0] * newValue == bound
                if (isActive(state) != shouldHold) sink.addIndicatorFlip(activatorVar)
            }
            Linear.Reification.IMPLIED -> Unit
        }
    }

    // Feasibility-preserving moves for objective descent: an EQ shifts value between two terms with
    // `coeffs(a)·Δa + coeffs(b)·Δb = 0`, LE/GE shift single terms within the slack. Pairs are sampled
    // because Θ(n²) enumeration would dominate the descent step on wide rows.
    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (reification != Linear.Reification.NONE || vars.size < 2) return
        when (op) {
            LinearOp.EQ -> proposeEqPairShifts(state, sink)
            LinearOp.LE, LinearOp.GE -> proposeBoundedSlackShifts(state, factorId, sink)
            LinearOp.NE -> Unit
        }
    }

    private fun proposeEqPairShifts(state: LocalSearchState, sink: MoveSink) {
        forEachLinearRepairPair(vars.size, state.rng) { a, b ->
            val ca = coeffs[a]
            val cb = coeffs[b]
            if (ca != 0L && cb != 0L) {
                val va = state.assignment.intValue(vars[a])
                val vb = state.assignment.intValue(vars[b])
                for (delta in intArrayOf(-1, 1)) {
                    val needNumerator = -ca * delta
                    if (needNumerator % cb != 0L) continue
                    val deltaB = needNumerator / cb
                    val newA = va + delta
                    val newB = vb + deltaB
                    if (newA == va && newB == vb) continue
                    val domA = state.rootDomains[vars[a]]
                    val domB = state.rootDomains[vars[b]]
                    if (newA !in domA || newB !in domB) continue
                    sink.addCompound(listOf(IntSet(vars[a], newA), IntSet(vars[b], newB)))
                }
            }
        }
    }

    private fun proposeBoundedSlackShifts(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val curSum = state.longPayload[factorId]
        val slack = when (op) {
            LinearOp.LE -> bound - curSum
            LinearOp.GE -> curSum - bound
            else -> 0L
        }
        if (slack <= 0L) return
        forEachRepairTerm(state) inner@{ i ->
            val c = coeffs[i]
            if (c == 0L) return@inner
            val v = vars[i]
            val cur = state.assignment.intValue(v)
            val absC = if (c < 0) -c else c
            val maxStep = slack / absC
            if (maxStep <= 0L) return@inner
            val dom = state.rootDomains[v]
            val direction = when (op) {
                LinearOp.LE -> if (c > 0) -1 else 1
                LinearOp.GE -> if (c > 0) 1 else -1
                else -> 0
            }
            val target = cur + direction * maxStep
            val clamped = dom.clamp(target)
            if (clamped != cur) sink.addChannelingIntSet(state, v, clamped)
        }
    }

    override val maintainsBreakMakeIncrementally: Boolean
        get() = reification != Linear.Reification.NONE

    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        if (flippedVar != activatorVar) return
        val holds = op.holds(state.longPayload[factorId], bound)
        when (reification) {
            Linear.Reification.NONE -> Unit
            Linear.Reification.IMPLIED -> if (!holds) swapActivatorScore(state, isActive(state))
            Linear.Reification.EQUIVALENT -> swapActivatorScore(state, isActive(state) != holds)
        }
    }

    private fun swapActivatorScore(state: LocalSearchState, violated: Boolean) {
        if (violated) {
            state.boolBreakCount[activatorVar]--
            state.boolMakeCount[activatorVar]++
        } else {
            state.boolMakeCount[activatorVar]--
            state.boolBreakCount[activatorVar]++
        }
    }

    override val maintainsIntBreakMakeIncrementallyForIntSet: Boolean
        get() = reification != Linear.Reification.NONE

    override fun updateIntBreakMakeForIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        if (reification == Linear.Reification.NONE) return
        val newSum = state.longPayload[factorId]
        val coeff = coeffOf(intVar)
        val newValue = state.assignment.intValue(intVar)
        val oldSum = newSum - coeff * (newValue - oldValue)
        val oldHolds = op.holds(oldSum, bound)
        val newHolds = op.holds(newSum, bound)
        if (oldHolds == newHolds) return
        when (reification) {
            Linear.Reification.NONE -> Unit
            Linear.Reification.IMPLIED -> {
                val delta = if (oldHolds) 1 else -1
                if (isActive(state)) {
                    state.boolMakeCount[activatorVar] += delta
                } else {
                    state.boolBreakCount[activatorVar] += delta
                }
            }
            Linear.Reification.EQUIVALENT -> swapActivatorScore(state, isActive(state) != newHolds)
        }
    }
}

private fun initLinearSum(state: LocalSearchState, factorId: Int, coeffs: LongArray, vars: IntArray) {
    var sum = 0L
    for (i in vars.indices) sum += coeffs[i] * state.assignment.intValue(vars[i])
    state.longPayload[factorId] = sum
}

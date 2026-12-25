package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.RealActivationResult
import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.arithmetic.difference.RealDifferenceEngine
import com.eignex.klause.arithmetic.difference.RealDifferenceFragment
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction

// Incremental real difference-logic propagator discharging pure QF_RDL conflicts, guard implications
// and rational witnesses without constructing or pivoting a dual simplex tableau.
@Suppress("LongParameterList")
internal class RealDifferencePropagation private constructor(
    private val fragment: RealDifferenceFragment,
    private val engine: RealDifferenceEngine,
    private val guards: RealDifferenceGuards?,
    private val alwaysEdges: IntArray,
    private val guardEdgeStart: IntArray,
    private val guardEdge: IntArray,
    private val alwaysDisequalities: IntArray,
    private val guardDiseqStart: IntArray,
    private val guardDiseq: IntArray,
    private val diseqSource: IntArray,
    private val diseqTarget: IntArray,
    private val diseqScaledBounds: LongArray?,
) {
    private var alwaysActivated = false
    private var processedTrailPos = 0
    private var activeDiseqChecked = false
    private val activeDiseq = IntArrayList()
    private val activeDiseqLevels = IntArrayList()
    private val conflictSeen = IntHashSet()
    private val conflictLits = IntArrayList()

    fun retract(decisionLevel: Int, newBoolTrailSize: Int) {
        engine.retractTo(decisionLevel)
        while (!activeDiseq.isEmpty() && activeDiseqLevels.last() > decisionLevel) {
            activeDiseq.truncateTo(activeDiseq.size - 1)
            activeDiseqLevels.truncateTo(activeDiseqLevels.size - 1)
        }
        if (processedTrailPos > newBoolTrailSize) processedTrailPos = newBoolTrailSize
        activeDiseqChecked = false
        guards?.retract()
    }

    @Suppress("ReturnCount")
    fun propagate(
        boolTrail: IntArrayList,
        bools: IntArray,
        boolLevels: IntArray,
        context: SearchContext,
        stop: ExecutionControl,
        imply: ((Int, SearchExplanation) -> ComponentResult)?,
    ): ComponentResult? {
        var interrupted = false
        var remaining = DIFFERENCE_GUARD_POLL_INTERVAL
        fun nativeStop(): Boolean {
            if (!interrupted) interrupted = context.executionControls.exhausted
            return interrupted
        }
        fun forcePoll(): Boolean {
            remaining = DIFFERENCE_GUARD_POLL_INTERVAL
            if (!nativeStop()) interrupted = context.cancelled() || stop.isCancelled()
            return nativeStop()
        }
        fun advance(units: Long): Boolean {
            if (nativeStop()) return true
            if (units >= remaining) return forcePoll()
            remaining -= units.toInt()
            return false
        }
        val localStop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = advance(1)
            override fun deadline() = stop.deadline()
            override val accounting get() = stop.accounting
            override val admission get() = admissionFrom(stop)
        }
        if (forcePoll()) return ComponentResult.Indeterminate
        var changed = false
        var diseqAdded = false
        if (!alwaysActivated) {
            for (edge in alwaysEdges) {
                localStop.charge(1)
                if (localStop()) return ComponentResult.Indeterminate
                when (val result = engine.activateEdge(edge, level = 0, stop = localStop)) {
                    RealActivationResult.Consistent -> Unit
                    RealActivationResult.Abandoned -> return ComponentResult.Indeterminate
                    is RealActivationResult.Conflict -> {
                        val explanation = cycleConflict(result.cycleEdges, localStop)
                            ?: return ComponentResult.Indeterminate
                        return ComponentResult.Conflict(explanation)
                    }
                }
            }
            for (d in alwaysDisequalities) {
                activeDiseq.add(d)
                activeDiseqLevels.add(0)
                diseqAdded = true
            }
            alwaysActivated = true
            changed = true
        }
        while (processedTrailPos < boolTrail.size) {
            localStop.charge(1)
            if (localStop()) return ComponentResult.Indeterminate
            val variable = boolTrail[processedTrailPos]
            val truth = bools[variable] == LIRA_TRUE
            val level = boolLevels[variable]
            val lit = Lit.make(variable, truth)
            if (lit in 0 until guardEdgeStart.size - 1) {
                val from = guardEdgeStart[lit]
                val to = guardEdgeStart[lit + 1]
                for (pos in from until to) {
                    val edge = guardEdge[pos]
                    if (!engine.isActive(edge)) changed = true
                    when (val result = engine.activateEdge(edge, level, localStop)) {
                        RealActivationResult.Consistent -> Unit
                        RealActivationResult.Abandoned -> return ComponentResult.Indeterminate
                        is RealActivationResult.Conflict -> {
                            val explanation = cycleConflict(result.cycleEdges, localStop)
                                ?: return ComponentResult.Indeterminate
                            return ComponentResult.Conflict(explanation)
                        }
                    }
                }
                val dFrom = guardDiseqStart[lit]
                val dTo = guardDiseqStart[lit + 1]
                for (pos in dFrom until dTo) {
                    activeDiseq.add(guardDiseq[pos])
                    activeDiseqLevels.add(level)
                    diseqAdded = true
                }
            }
            processedTrailPos++
        }
        if (changed || diseqAdded) activeDiseqChecked = false
        if (!activeDiseq.isEmpty() && !activeDiseqChecked) {
            val diseqConflict = checkActiveDisequalities(localStop, ::forcePoll)
            if (diseqConflict != null) return diseqConflict
            activeDiseqChecked = true
        }
        if (forcePoll()) return ComponentResult.Indeterminate
        return if (imply == null) {
            ComponentResult.Consistent
        } else {
            guards?.propagate(changed, context, stop, imply) ?: ComponentResult.Consistent
        }
    }

    @Suppress("ReturnCount")
    private fun checkActiveDisequalities(
        stop: ExecutionControl,
        forcePoll: () -> Boolean,
    ): ComponentResult? {
        if (!engine.ensureZeroReducedScc(stop)) return ComponentResult.Indeterminate
        for (i in 0 until activeDiseq.size) {
            stop.charge(1)
            if (stop()) return ComponentResult.Indeterminate
            val dIdx = activeDiseq[i]
            val s = diseqSource[dIdx]
            val t = diseqTarget[dIdx]
            if (!engine.sameZeroReducedScc(s, t)) continue
            val disequality = fragment.disequalities[dIdx]
            if (!engine.potentialEquals(s, t, disequality.bound, diseqScaledBounds?.get(dIdx))) continue
            val pathBack = engine.zeroReducedPath(t, s, stop)
                ?: if (forcePoll()) return ComponentResult.Indeterminate else continue
            val pathForward = engine.zeroReducedPath(s, t, stop)
                ?: if (forcePoll()) return ComponentResult.Indeterminate else continue
            val explanation = disequalityConflict(disequality.guard, pathBack, pathForward, stop)
                ?: return ComponentResult.Indeterminate
            return ComponentResult.Conflict(explanation)
        }
        return null
    }

    private fun cycleConflict(cycleEdges: IntArray, stop: ExecutionControl): SearchExplanation? {
        stop.charge(cycleEdges.size.toLong() + 1L)
        if (stop()) return null
        conflictSeen.clear()
        conflictLits.clear()
        for (edge in cycleEdges) {
            val guard = fragment.edges[edge].guard
            if (guard != RealDifferenceEdge.ALWAYS) {
                val negated = Lit.negate(guard)
                if (conflictSeen.add(negated)) conflictLits.add(negated)
            }
        }
        return if (stop()) null else SearchExplanation(conflictLits.toIntArray())
    }

    private fun disequalityConflict(
        diseqGuard: Int,
        pathBack: IntArray,
        pathForward: IntArray,
        stop: ExecutionControl,
    ): SearchExplanation? {
        stop.charge((pathBack.size + pathForward.size).toLong() + 2L)
        if (stop()) return null
        conflictSeen.clear()
        conflictLits.clear()
        if (diseqGuard != RealDifferenceEdge.ALWAYS) {
            val negated = Lit.negate(diseqGuard)
            if (conflictSeen.add(negated)) conflictLits.add(negated)
        }
        for (edge in pathBack) {
            val guard = fragment.edges[edge].guard
            if (guard != RealDifferenceEdge.ALWAYS) {
                val negated = Lit.negate(guard)
                if (conflictSeen.add(negated)) conflictLits.add(negated)
            }
        }
        for (edge in pathForward) {
            val guard = fragment.edges[edge].guard
            if (guard != RealDifferenceEdge.ALWAYS) {
                val negated = Lit.negate(guard)
                if (conflictSeen.add(negated)) conflictLits.add(negated)
            }
        }
        return if (stop()) null else SearchExplanation(conflictLits.toIntArray())
    }

    @Suppress("ReturnCount")
    fun sourcePoint(model: Problem, stop: ExecutionControl): List<BigFraction>? {
        val witness = engine.extractWitness(fragment.zeroNode, stop) ?: return null
        val candidate = ArrayList<BigFraction>(model.numRealVars)
        var node = 0
        for (variable in 0 until model.numRealVars) {
            stop.charge(2)
            if (stop()) return null
            val loDouble = model.realLower[variable]
            val hiDouble = model.realUpper[variable]
            val lower = if (loDouble.isFinite()) BigFraction.ofDouble(loDouble) ?: return null else null
            val upper = if (hiDouble.isFinite()) BigFraction.ofDouble(hiDouble) ?: return null else null
            val value = if (fragment.nodes.getOrNull(node) == variable) {
                witness[node++]
            } else {
                lower ?: upper ?: BigFraction.ZERO
            }
            if ((lower != null && value < lower) || (upper != null && value > upper)) return null
            candidate += value
        }
        return candidate
    }

    companion object {
        @Suppress("ReturnCount")
        fun prepare(
            fragment: RealDifferenceFragment,
            numBools: Int,
            stop: ExecutionControl,
        ): RealDifferencePropagation? {
            val litCount = numBools * 2
            val guardEdgeCounts = IntArray(litCount)
            var alwaysEdgeCount = 0
            for (edge in fragment.edges) {
                stop.charge(1)
                if (stop()) return null
                val guard = edge.guard
                if (guard == RealDifferenceEdge.ALWAYS) {
                    alwaysEdgeCount++
                } else {
                    if (Lit.variable(guard) !in 0 until numBools) return null
                    guardEdgeCounts[guard]++
                }
            }
            val guardDiseqCounts = IntArray(litCount)
            var alwaysDiseqCount = 0
            val diseqSource = IntArray(fragment.disequalities.size)
            val diseqTarget = IntArray(fragment.disequalities.size)
            for (i in fragment.disequalities.indices) {
                stop.charge(1)
                if (stop()) return null
                val d = fragment.disequalities[i]
                val s = fragment.nodeOf(d.source)
                val t = fragment.nodeOf(d.target)
                if (s < 0 || t < 0) return null
                diseqSource[i] = s
                diseqTarget[i] = t
                val guard = d.guard
                if (guard == RealDifferenceEdge.ALWAYS) {
                    alwaysDiseqCount++
                } else {
                    if (Lit.variable(guard) !in 0 until numBools) return null
                    guardDiseqCounts[guard]++
                }
            }
            val scale = fragment.longScale(stop)
            if (stop()) return null
            val engine = RealDifferenceEngine.create(fragment, scale, stop) ?: return null
            val guards = RealDifferenceGuards.create(
                fragment, engine, scale, diseqSource, diseqTarget, numBools, stop,
            )
            if (stop()) return null
            val alwaysEdges = IntArray(alwaysEdgeCount)
            val guardEdgeStart = IntArray(litCount + 1)
            for (lit in 0 until litCount) guardEdgeStart[lit + 1] = guardEdgeStart[lit] + guardEdgeCounts[lit]
            val guardEdge = IntArray(guardEdgeStart[litCount])
            val edgeCursor = guardEdgeStart.copyOf()
            var alwaysEdgeWrite = 0
            for (i in fragment.edges.indices) {
                val guard = fragment.edges[i].guard
                if (guard == RealDifferenceEdge.ALWAYS) {
                    alwaysEdges[alwaysEdgeWrite++] = i
                } else {
                    guardEdge[edgeCursor[guard]++] = i
                }
            }
            val alwaysDisequalities = IntArray(alwaysDiseqCount)
            val guardDiseqStart = IntArray(litCount + 1)
            for (lit in 0 until litCount) guardDiseqStart[lit + 1] = guardDiseqStart[lit] + guardDiseqCounts[lit]
            val guardDiseq = IntArray(guardDiseqStart[litCount])
            val diseqCursor = guardDiseqStart.copyOf()
            var alwaysDiseqWrite = 0
            for (i in fragment.disequalities.indices) {
                val guard = fragment.disequalities[i].guard
                if (guard == RealDifferenceEdge.ALWAYS) {
                    alwaysDisequalities[alwaysDiseqWrite++] = i
                } else {
                    guardDiseq[diseqCursor[guard]++] = i
                }
            }
            stop.charge((fragment.edges.size + fragment.disequalities.size).toLong() * 4L + litCount)
            return if (stop()) {
                null
            } else {
                RealDifferencePropagation(
                    fragment = fragment,
                    engine = engine,
                    guards = guards,
                    alwaysEdges = alwaysEdges,
                    guardEdgeStart = guardEdgeStart,
                    guardEdge = guardEdge,
                    alwaysDisequalities = alwaysDisequalities,
                    guardDiseqStart = guardDiseqStart,
                    guardDiseq = guardDiseq,
                    diseqSource = diseqSource,
                    diseqTarget = diseqTarget,
                    diseqScaledBounds = scale?.disequalityBounds,
                )
            }
        }
    }
}

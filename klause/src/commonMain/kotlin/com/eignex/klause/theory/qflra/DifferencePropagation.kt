package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceActivation
import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceEngine
import com.eignex.klause.arithmetic.difference.DifferenceSystem
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Incremental difference-logic propagator discharging conflicts, guard implications and exact witnesses of pure
// integer and pure real difference problems without constructing or pivoting a dual simplex tableau.
@Suppress("LongParameterList")
internal class DifferencePropagation private constructor(
    private val fragment: DifferenceSystem<*>,
    private val engine: DifferenceEngine,
    private val guards: DifferenceGuards?,
    private val alwaysEdges: IntArray,
    private val guardEdgeStart: IntArray,
    private val guardEdge: IntArray,
    private val registeredEdges: IntArray,
    private val alwaysDisequalities: IntArray,
    private val guardDiseqStart: IntArray,
    private val guardDiseq: IntArray,
    private val diseqSource: IntArray,
    private val diseqTarget: IntArray,
    private val diseqScaledBounds: LongArray?,
) {
    private var alwaysActivated = false
    private var processedTrailPos = 0
    private var changed = false
    private var activeDiseqChecked = false
    private val activeDiseq = IntArrayList()
    private val activeDiseqLevels = IntArrayList()
    private val premises = GuardPremises()
    private val entailedEdges = IntArray(fragment.edges.size)
    private var entailedStamp = 1

    val hasGuards: Boolean get() = guards != null

    fun retract(decisionLevel: Int, newBoolTrailSize: Int) {
        engine.retractTo(decisionLevel)
        while (!activeDiseq.isEmpty() && activeDiseqLevels.last() > decisionLevel) {
            activeDiseq.truncateTo(activeDiseq.size - 1)
            activeDiseqLevels.truncateTo(activeDiseqLevels.size - 1)
        }
        if (processedTrailPos > newBoolTrailSize) processedTrailPos = newBoolTrailSize
        if (++entailedStamp == 0) {
            entailedEdges.fill(0)
            entailedStamp = 1
        }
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
    ): ComponentResult {
        val localStop = DifferenceGuardStop(context, stop)
        if (localStop.forcePoll()) return ComponentResult.Indeterminate
        changed = false
        var diseqAdded = false
        if (!alwaysActivated) {
            for (edge in alwaysEdges) {
                if (localStop.stoppedAfter()) return ComponentResult.Indeterminate
                activate(edge, level = 0, localStop)?.let { return it }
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
            if (localStop.stoppedAfter()) return ComponentResult.Indeterminate
            val variable = boolTrail[processedTrailPos]
            val truth = bools[variable] == LIRA_TRUE
            val level = boolLevels[variable]
            val lit = Lit.make(variable, truth)
            if (lit in 0 until guardEdgeStart.size - 1) {
                val from = guardEdgeStart[lit]
                val to = guardEdgeStart[lit + 1]
                for (pos in from until to) {
                    activate(guardEdge[pos], level, localStop)?.let { return it }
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
        // Registered atoms are not on the source trail. Their edges join at the current level, so a retraction can drop
        // an edge whose atom still holds, and each call looks for the ones to activate again.
        for (edge in registeredEdges) {
            if (localStop.stoppedAfter()) return ComponentResult.Indeterminate
            val guard = fragment.edges[edge].guard
            if (context.boolValue(Lit.variable(guard)) == Lit.isPositive(guard)) {
                activate(edge, context.decisionLevel, localStop)?.let { return it }
            }
        }
        if (changed || diseqAdded) activeDiseqChecked = false
        if (!activeDiseq.isEmpty() && !activeDiseqChecked) {
            val diseqConflict = checkActiveDisequalities(localStop)
            if (diseqConflict != null) return diseqConflict
            activeDiseqChecked = true
        }
        if (localStop.forcePoll()) return ComponentResult.Indeterminate
        return if (imply == null) {
            ComponentResult.Consistent
        } else {
            guards?.propagate(
                changed,
                context,
                stop,
                imply,
                onImpliedEdge = ::markEntailedComplement,
                onImpliedDiseq = ::markEntailedDiseqComplement,
            ) ?: ComponentResult.Consistent
        }
    }

    // Null once `edge` is active.
    private fun activate(edge: Int, level: Int, stop: ExecutionControl): ComponentResult? {
        if (!engine.isActive(edge) && entailedEdges[edge] != entailedStamp) changed = true
        return when (val result = engine.activateEdge(edge, level, stop)) {
            DifferenceActivation.Consistent -> null
            DifferenceActivation.Abandoned -> ComponentResult.Indeterminate
            is DifferenceActivation.Conflict -> {
                val explanation = cycleConflict(result.cycleEdges, stop) ?: return ComponentResult.Indeterminate
                ComponentResult.Conflict(explanation)
            }
        }
    }

    private fun markEntailedComplement(refutedEdge: Int, negGuard: Int) {
        if (negGuard !in 0 until guardEdgeStart.size - 1) return
        val from = guardEdgeStart[negGuard]
        val to = guardEdgeStart[negGuard + 1]
        for (pos in from until to) {
            val edge = guardEdge[pos]
            if (engine.isExactComplement(refutedEdge, edge)) entailedEdges[edge] = entailedStamp
        }
    }

    private fun markEntailedDiseqComplement(diseqIdx: Int, negGuard: Int) {
        if (negGuard !in 0 until guardEdgeStart.size - 1) return
        val s = diseqSource[diseqIdx]
        val t = diseqTarget[diseqIdx]
        val bound = fragment.disequalities[diseqIdx].bound
        val from = guardEdgeStart[negGuard]
        val to = guardEdgeStart[negGuard + 1]
        for (pos in from until to) {
            val edge = guardEdge[pos]
            if (engine.strict[edge]) continue
            val weight = fragment.exactBound(edge)
            val forward = engine.source[edge] == s && engine.target[edge] == t && weight == bound
            val backward = engine.source[edge] == t && engine.target[edge] == s && weight == bound.negated()
            if (forward || backward) entailedEdges[edge] = entailedStamp
        }
    }

    @Suppress("ReturnCount")
    private fun checkActiveDisequalities(stop: DifferenceGuardStop): ComponentResult? {
        if (!engine.ensureZeroReducedScc(stop)) return ComponentResult.Indeterminate
        for (i in 0 until activeDiseq.size) {
            if (stop.stoppedAfter()) return ComponentResult.Indeterminate
            val dIdx = activeDiseq[i]
            val s = diseqSource[dIdx]
            val t = diseqTarget[dIdx]
            if (!engine.sameZeroReducedScc(s, t)) continue
            val disequality = fragment.disequalities[dIdx]
            if (!engine.potentialEquals(s, t, disequality.bound, diseqScaledBounds?.get(dIdx))) continue
            val pathBack = engine.zeroReducedPath(t, s, stop)
                ?: if (stop.forcePoll()) return ComponentResult.Indeterminate else continue
            val pathForward = engine.zeroReducedPath(s, t, stop)
                ?: if (stop.forcePoll()) return ComponentResult.Indeterminate else continue
            val explanation = disequalityConflict(disequality.guard, pathBack, pathForward, stop)
                ?: return ComponentResult.Indeterminate
            return ComponentResult.Conflict(explanation)
        }
        return null
    }

    private fun cycleConflict(cycleEdges: IntArray, stop: ExecutionControl): SearchExplanation? {
        if (stop.stoppedAfter(cycleEdges.size.toLong() + 1L)) return null
        premises.clear()
        for (edge in cycleEdges) premises.add(fragment.edges[edge].guard)
        return if (stop()) null else premises.explanation()
    }

    private fun disequalityConflict(
        diseqGuard: Int,
        pathBack: IntArray,
        pathForward: IntArray,
        stop: ExecutionControl,
    ): SearchExplanation? {
        if (stop.stoppedAfter((pathBack.size + pathForward.size).toLong() + 2L)) return null
        premises.clear()
        premises.add(diseqGuard)
        for (edge in pathBack) premises.add(fragment.edges[edge].guard)
        for (edge in pathForward) premises.add(fragment.edges[edge].guard)
        return if (stop()) null else premises.explanation()
    }

    // The witness over `count` source variables, with those outside the constraints at one of their bounds. Null when a
    // value leaves its bounds.
    @Suppress("ReturnCount")
    fun sourcePoint(
        count: Int,
        lower: (Int) -> BigFraction?,
        upper: (Int) -> BigFraction?,
        stop: ExecutionControl,
    ): List<BigFraction>? {
        val witness = engine.extractWitness(
            fragment.zeroNode, activeDiseq, diseqSource, diseqTarget, fragment.disequalities, stop,
        ) ?: return null
        val candidate = ArrayList<BigFraction>(count)
        var node = 0
        for (variable in 0 until count) {
            if (stop.stoppedAfter(2)) return null
            val low = lower(variable)
            val high = upper(variable)
            val value = if (fragment.nodes.getOrNull(node) == variable) {
                witness[node++]
            } else {
                low ?: high ?: BigFraction.ZERO
            }
            if ((low != null && value < low) || (high != null && value > high)) return null
            candidate += value
        }
        return candidate
    }

    companion object {
        // Guards below `sourceBools` arrive on the source trail; the others name registered atoms.
        // `prior` ran over fewer edges between the same nodes, and its potentials start the new propagation.
        @Suppress("ReturnCount")
        fun prepare(
            fragment: DifferenceSystem<*>,
            numBools: Int,
            stop: ExecutionControl,
            sourceBools: Int = numBools,
            prior: DifferencePropagation? = null,
        ): DifferencePropagation? {
            val litCount = numBools * 2
            val guardEdgeCounts = IntArray(litCount)
            val registeredEdges = IntArrayList()
            var alwaysEdgeCount = 0
            for (index in fragment.edges.indices) {
                if (stop.stoppedAfter()) return null
                val guard = fragment.edges[index].guard
                if (guard == DifferenceEdge.ALWAYS) {
                    alwaysEdgeCount++
                } else {
                    if (Lit.variable(guard) !in 0 until numBools) return null
                    guardEdgeCounts[guard]++
                    if (Lit.variable(guard) >= sourceBools) registeredEdges.add(index)
                }
            }
            val guardDiseqCounts = IntArray(litCount)
            var alwaysDiseqCount = 0
            val diseqSource = IntArray(fragment.disequalities.size)
            val diseqTarget = IntArray(fragment.disequalities.size)
            for (i in fragment.disequalities.indices) {
                if (stop.stoppedAfter()) return null
                val d = fragment.disequalities[i]
                val s = fragment.nodeOf(d.source)
                val t = fragment.nodeOf(d.target)
                if (s < 0 || t < 0) return null
                diseqSource[i] = s
                diseqTarget[i] = t
                val guard = d.guard
                if (guard == DifferenceEdge.ALWAYS) {
                    alwaysDiseqCount++
                } else {
                    if (Lit.variable(guard) !in 0 until numBools) return null
                    guardDiseqCounts[guard]++
                }
            }
            val scale = fragment.longScale(stop)
            if (stop()) return null
            val engine = DifferenceEngine.create(fragment, scale, stop, prior?.engine) ?: return null
            val guards = DifferenceGuards.create(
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
                if (guard == DifferenceEdge.ALWAYS) {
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
                if (guard == DifferenceEdge.ALWAYS) {
                    alwaysDisequalities[alwaysDiseqWrite++] = i
                } else {
                    guardDiseq[diseqCursor[guard]++] = i
                }
            }
            stop.charge((fragment.edges.size + fragment.disequalities.size).toLong() * 4L + litCount)
            return if (stop()) {
                null
            } else {
                DifferencePropagation(
                    fragment = fragment,
                    engine = engine,
                    guards = guards,
                    alwaysEdges = alwaysEdges,
                    guardEdgeStart = guardEdgeStart,
                    guardEdge = guardEdge,
                    registeredEdges = registeredEdges.toIntArray(),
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

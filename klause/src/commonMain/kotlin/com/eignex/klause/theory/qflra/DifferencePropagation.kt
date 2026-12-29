package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceActivation
import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceEngine
import com.eignex.klause.arithmetic.difference.DifferenceSystem
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.GenerationMarks
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// The first bucket is for ALWAYS (-1). Reverse scatter turns end offsets into starts in place
// and keeps each group in source order.
private class GuardIndex(private val start: IntArray, val items: IntArray) {
    fun first(guard: Int): Int = start.getOrElse(guard + 1) { items.size }

    fun end(guard: Int): Int = start.getOrElse(guard + 2) { items.size }

    inline fun forEach(guard: Int, visit: (Int) -> Unit) {
        for (position in first(guard) until end(guard)) visit(items[position])
    }

    companion object {
        @Suppress("ReturnCount")
        inline fun of(count: Int, literals: Int, stop: ExecutionControl, guardOf: (Int) -> Int): GuardIndex? {
            val start = IntArray(literals + 1)
            for (item in 0 until count) {
                if (stop.stoppedAfter()) return null
                start[guardOf(item) + 1]++
            }
            for (literal in 0 until literals) {
                if (stop.stoppedAfter()) return null
                start[literal + 1] += start[literal]
            }
            val items = IntArray(count)
            for (item in count - 1 downTo 0) {
                if (stop.stoppedAfter()) return null
                val bucket = guardOf(item) + 1
                start[bucket]--
                items[start[bucket]] = item
            }
            return GuardIndex(start, items)
        }
    }
}

// Incremental difference-logic propagator discharging conflicts, guard implications and exact witnesses of pure
// integer and pure real difference problems without constructing or pivoting a dual simplex tableau.
@Suppress("LongParameterList")
internal class DifferencePropagation private constructor(
    private val fragment: DifferenceSystem<*>,
    private val engine: DifferenceEngine,
    private val guards: DifferenceGuards?,
    private val edges: GuardIndex,
    private val registeredEdges: IntArray,
    private val disequalities: GuardIndex,
    private val diseqSource: IntArray,
    private val diseqTarget: IntArray,
    private val diseqScaledBounds: LongArray?,
) {
    // Position -1 owns the unguarded group. A partial group stays at its trail position.
    private var processedTrailPos = -1
    private var edgeOffset = 0
    private var diseqOffset = 0
    private var changed = false
    private var checkedDiseq = 0
    private val activeDiseq = IntArrayList()
    private val activeDiseqLevels = IntArrayList()
    private val premises = GuardPremises()
    private val entailedEdges = GenerationMarks(fragment.edges.size)

    val hasGuards: Boolean get() = guards != null

    fun retract(decisionLevel: Int, newBoolTrailSize: Int) {
        engine.retractTo(decisionLevel)
        while (!activeDiseq.isEmpty() && activeDiseqLevels.last() > decisionLevel) {
            activeDiseq.truncateTo(activeDiseq.size - 1)
            activeDiseqLevels.truncateTo(activeDiseqLevels.size - 1)
        }
        if (processedTrailPos >= newBoolTrailSize) {
            processedTrailPos = newBoolTrailSize
            edgeOffset = 0
            diseqOffset = 0
        }
        entailedEdges.clear()
        // Removing edges can only weaken the equalities proved for the surviving prefix.
        checkedDiseq = minOf(checkedDiseq, activeDiseq.size)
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
        if (processedTrailPos < 0) {
            activateGroup(DifferenceEdge.ALWAYS, 0, localStop)?.let { return it }
            changed = true
        }
        while (processedTrailPos < boolTrail.size) {
            if (edgeOffset == 0 && diseqOffset == 0 && localStop.stopBeforeItem()) return ComponentResult.Indeterminate
            val variable = boolTrail[processedTrailPos]
            val lit = Lit.make(variable, bools[variable] == LIRA_TRUE)
            activateGroup(lit, boolLevels[variable], localStop)?.let { return it }
        }
        // Registered atoms are not on the source trail. Their edges join at the current level, so a retraction can drop
        // an edge whose atom still holds, and each call looks for the ones to activate again.
        for (edge in registeredEdges) {
            if (localStop.stoppedAfter()) return ComponentResult.Indeterminate
            val guard = fragment.edges[edge].guard
            if (context.litTruth(guard) == true) {
                activate(edge, context.decisionLevel, localStop)?.let { return it }
            }
        }
        if (checkedDiseq < activeDiseq.size) {
            val diseqConflict = checkActiveDisequalities(localStop)
            if (diseqConflict != null) return diseqConflict
        }
        if (localStop.forcePoll()) return ComponentResult.Indeterminate
        return if (imply == null) {
            ComponentResult.Consistent
        } else {
            val sweep = changed
            changed = false
            guards?.propagate(
                sweep,
                context,
                stop,
                imply,
                onImpliedEdge = ::markEntailedComplement,
                onImpliedDiseq = ::markEntailedDiseqComplement,
            ) ?: ComponentResult.Consistent
        }
    }

    private fun DifferenceGuardStop.stopBeforeItem(): Boolean {
        charge(1L)
        return if (accounting == null) this() else forcePoll()
    }

    @Suppress("ReturnCount")
    private fun activateGroup(guard: Int, level: Int, stop: DifferenceGuardStop): ComponentResult? {
        var position = edges.first(guard) + edgeOffset
        val edgeEnd = edges.end(guard)
        while (position < edgeEnd) {
            if (stop.stopBeforeItem()) return ComponentResult.Indeterminate
            activate(edges.items[position++], level, stop)?.let { return it }
            edgeOffset++
        }
        position = disequalities.first(guard) + diseqOffset
        val diseqEnd = disequalities.end(guard)
        while (position < diseqEnd) {
            if (stop.stopBeforeItem()) return ComponentResult.Indeterminate
            activeDiseq.add(disequalities.items[position++])
            activeDiseqLevels.add(level)
            diseqOffset++
        }
        edgeOffset = 0
        diseqOffset = 0
        processedTrailPos++
        return null
    }

    // Null once `edge` is active.
    private fun activate(edge: Int, level: Int, stop: ExecutionControl): ComponentResult? {
        if (!engine.isActive(edge) && edge !in entailedEdges) {
            // Invalidate before any later activation can interrupt this pass.
            checkedDiseq = 0
            changed = true
        }
        return when (val result = engine.activateEdge(edge, level, stop)) {
            DifferenceActivation.Consistent -> null
            DifferenceActivation.Abandoned -> ComponentResult.Indeterminate
            is DifferenceActivation.Conflict -> {
                val explanation = cycleConflict(result.cycleEdges, stop) ?: return ComponentResult.Indeterminate
                ComponentResult.Conflict(explanation)
            }
        }
    }

    private fun markEntailedComplement(refutedEdge: Int, negGuard: Int) = edges.forEach(negGuard) { edge ->
        if (engine.isExactComplement(refutedEdge, edge)) entailedEdges.add(edge)
    }

    private fun markEntailedDiseqComplement(diseqIdx: Int, negGuard: Int) {
        val s = diseqSource[diseqIdx]
        val t = diseqTarget[diseqIdx]
        val bound = fragment.disequalities[diseqIdx].bound
        edges.forEach(negGuard) { edge ->
            if (engine.strict[edge]) return@forEach
            val weight = fragment.exactBound(edge)
            val forward = engine.source[edge] == s && engine.target[edge] == t && weight == bound
            val backward = engine.source[edge] == t && engine.target[edge] == s && weight == bound.negated()
            if (forward || backward) entailedEdges.add(edge)
        }
    }

    @Suppress("ReturnCount")
    private fun checkActiveDisequalities(stop: DifferenceGuardStop): ComponentResult? {
        if (!engine.ensureZeroReducedScc(stop)) return ComponentResult.Indeterminate
        while (checkedDiseq < activeDiseq.size) {
            if (stop.stoppedAfter()) return ComponentResult.Indeterminate
            val dIdx = activeDiseq[checkedDiseq]
            val s = diseqSource[dIdx]
            val t = diseqTarget[dIdx]
            val disequality = fragment.disequalities[dIdx]
            if (!engine.sameZeroReducedScc(s, t) ||
                !engine.potentialEquals(s, t, disequality.bound, diseqScaledBounds?.get(dIdx))
            ) {
                checkedDiseq++
                continue
            }
            val pathBack = engine.zeroReducedPath(t, s, stop) ?: return ComponentResult.Indeterminate
            val pathForward = engine.zeroReducedPath(s, t, stop) ?: return ComponentResult.Indeterminate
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
            val registeredEdges = IntArrayList()
            for (index in fragment.edges.indices) {
                if (stop.stoppedAfter()) return null
                val guard = fragment.edges[index].guard
                if (guard == DifferenceEdge.ALWAYS) continue
                if (Lit.variable(guard) !in 0 until numBools) return null
                if (Lit.variable(guard) >= sourceBools) registeredEdges.add(index)
            }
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
                if (guard != DifferenceEdge.ALWAYS && Lit.variable(guard) !in 0 until numBools) return null
            }
            val scale = fragment.longScale(stop)
            if (stop()) return null
            val engine = DifferenceEngine.create(fragment, scale, stop, prior?.engine) ?: return null
            val guards = DifferenceGuards.create(
                fragment, engine, scale, diseqSource, diseqTarget, numBools, stop,
            )
            if (stop()) return null
            val edges = GuardIndex.of(fragment.edges.size, litCount, stop) { fragment.edges[it].guard }
                ?: return null
            val disequalities = GuardIndex.of(fragment.disequalities.size, litCount, stop) {
                fragment.disequalities[it].guard
            } ?: return null
            return if (stop()) {
                null
            } else {
                DifferencePropagation(
                    fragment = fragment,
                    engine = engine,
                    guards = guards,
                    edges = edges,
                    registeredEdges = registeredEdges.toIntArray(),
                    disequalities = disequalities,
                    diseqSource = diseqSource,
                    diseqTarget = diseqTarget,
                    diseqScaledBounds = scale?.disequalityBounds,
                )
            }
        }
    }
}

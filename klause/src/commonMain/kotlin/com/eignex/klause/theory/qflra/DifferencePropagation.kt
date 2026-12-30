package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceActivation
import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceEngine
import com.eignex.klause.arithmetic.difference.DifferenceSystem
import com.eignex.klause.arithmetic.difference.RealDifferenceDisequality
import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.arithmetic.difference.RealDifferenceFragment
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.GenerationMarks
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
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
@Suppress("LongParameterList", "TooManyFunctions")
internal class DifferencePropagation private constructor(
    private val fragment: DifferenceSystem<*>,
    private val engine: DifferenceEngine,
    private var guards: DifferenceGuards?,
    private val edges: GuardIndex,
    private val registeredEdges: IntArray,
    private val disequalities: GuardIndex,
    private var diseqSource: IntArray,
    private var diseqTarget: IntArray,
    private var numBools: Int,
    private val dynamicEdges: ArrayList<RealDifferenceEdge>,
    private val dynamicDisequalities: ArrayList<RealDifferenceDisequality>,
) {
    // Position -1 owns the unguarded group. A partial group stays at its trail position.
    private var processedTrailPos = -1
    private var edgeOffset = 0
    private var diseqOffset = 0
    private var changed = false
    private var checkedDiseq = 0
    private val activeDiseq = IntArrayList()
    private val activeDiseqLevels = IntArrayList()

    // Active disequalities linked by source node in LIFO activation order so retraction unlinks the head in O(1).
    private val activeDiseqBySourceHead = IntArray(engine.numNodes) { -1 }

    // A rescan follows the high word to the next entry and tests the low word's target.
    // Targets are nonnegative, so even the last link in a chain is distinct from the inactive -1L.
    private var activeDiseqLinks = LongArray(diseqSource.size) { -1L }

    // Tight non-strict edges whose newly merged SCCs still need their checked active disequalities rechecked.
    private val pendingTightEdges = IntArrayList()
    private val pendingTightLevels = IntArrayList()
    private val affectedSccs = IntArrayList()
    private val affectedSccMarks = GenerationMarks(maxOf(1, engine.numNodes))
    private var recheckSccRevision = -1L
    private var recheckEdgePos = 0
    private var recheckSccPos = 0
    private var recheckNodePos = -1
    private var recheckDiseq = -1
    private val premises = GuardPremises()
    private var entailedCapacity = maxOf(1, fragment.edges.size)
    private var entailedEdges = GenerationMarks(entailedCapacity)
    private var dynamicEdgesByGuard: MutableIntObjectMap<IntArrayList>? = null
    private var dynamicDiseqsByGuard: MutableIntObjectMap<IntArrayList>? = null
    private var guardsEdgeCount = fragment.edges.size
    private var guardsDiseqCount = fragment.disequalities.size

    private val totalEdgeCount: Int get() = fragment.edges.size + dynamicEdges.size
    private val totalDiseqCount: Int get() = fragment.disequalities.size + dynamicDisequalities.size

    val hasGuards: Boolean get() = guards != null

    fun hasPendingTrail(trailSize: Int): Boolean =
        processedTrailPos < trailSize || checkedDiseq < activeDiseq.size || !pendingTightEdges.isEmpty()

    fun appendEdge(edge: RealDifferenceEdge): Int {
        if (fragment !is RealDifferenceFragment) return -1
        val s = fragment.nodeOf(edge.source)
        val t = fragment.nodeOf(edge.target)
        if (s < 0 || t < 0) return -1
        val index = totalEdgeCount
        dynamicEdges.add(edge)
        val engineIndex = engine.appendEdge(s, t, edge.bound, edge.strict)
        check(index == engineIndex)
        if (index >= entailedCapacity) {
            entailedCapacity = maxOf(index + 1, entailedCapacity * 2)
            entailedEdges = GenerationMarks(entailedCapacity)
        }
        val map = dynamicEdgesByGuard ?: MutableIntObjectMap<IntArrayList>().also { dynamicEdgesByGuard = it }
        val list = map[edge.guard] ?: IntArrayList().also { map.put(edge.guard, it) }
        list.add(index)
        if (edge.guard != DifferenceEdge.ALWAYS) {
            numBools = maxOf(numBools, Lit.variable(edge.guard) + 1)
        }
        return index
    }

    fun appendDisequality(diseq: RealDifferenceDisequality): Int {
        if (fragment !is RealDifferenceFragment) return -1
        val s = fragment.nodeOf(diseq.source)
        val t = fragment.nodeOf(diseq.target)
        if (s < 0 || t < 0) return -1
        val index = totalDiseqCount
        dynamicDisequalities.add(diseq)
        if (index >= diseqSource.size) {
            val nextSize = maxOf(index + 1, diseqSource.size * 2)
            diseqSource = diseqSource.copyOf(nextSize)
            diseqTarget = diseqTarget.copyOf(nextSize)
            val links = activeDiseqLinks
            activeDiseqLinks = links.copyOf(nextSize).also { it.fill(-1L, links.size) }
        }
        diseqSource[index] = s
        diseqTarget[index] = t
        engine.appendDisequality(index, diseq.bound)
        val map = dynamicDiseqsByGuard ?: MutableIntObjectMap<IntArrayList>().also { dynamicDiseqsByGuard = it }
        val list = map[diseq.guard] ?: IntArrayList().also { map.put(diseq.guard, it) }
        list.add(index)
        if (diseq.guard != DifferenceEdge.ALWAYS) {
            numBools = maxOf(numBools, Lit.variable(diseq.guard) + 1)
        }
        return index
    }

    private fun edgeGuard(edge: Int): Int =
        if (edge < fragment.edges.size) {
            fragment.edges[edge].guard
        } else {
            dynamicEdges[edge - fragment.edges.size].guard
        }

    private fun edgeBound(edge: Int): BigFraction =
        if (edge < fragment.edges.size) {
            fragment.exactBound(edge)
        } else {
            dynamicEdges[edge - fragment.edges.size].bound
        }

    private fun disequalityAt(index: Int): RealDifferenceDisequality =
        if (index < fragment.disequalities.size) {
            fragment.disequalities[index]
        } else {
            dynamicDisequalities[index - fragment.disequalities.size]
        }

    private fun guardSnapshot(): DifferenceSystem<*> {
        val realFragment = fragment as? RealDifferenceFragment ?: return fragment
        if (dynamicEdges.isEmpty() && dynamicDisequalities.isEmpty()) return realFragment
        val allEdges = ArrayList<RealDifferenceEdge>(totalEdgeCount)
        allEdges.addAll(realFragment.edges)
        allEdges.addAll(dynamicEdges)
        val allDiseqs = ArrayList<RealDifferenceDisequality>(totalDiseqCount)
        allDiseqs.addAll(realFragment.disequalities)
        allDiseqs.addAll(dynamicDisequalities)
        return RealDifferenceFragment(allEdges, allDiseqs, realFragment.nodes)
    }

    fun activateLateEdge(edge: Int, level: Int, stop: ExecutionControl): ComponentResult? =
        activate(edge, level, stop)

    fun activateLateDisequality(dIdx: Int, level: Int) {
        activateDisequality(dIdx, level)
    }

    fun retract(decisionLevel: Int, newBoolTrailSize: Int) {
        engine.retractTo(decisionLevel)
        while (!activeDiseq.isEmpty() && activeDiseqLevels.last() > decisionLevel) {
            val dIdx = activeDiseq.last()
            activeDiseq.truncateTo(activeDiseq.size - 1)
            activeDiseqLevels.truncateTo(activeDiseqLevels.size - 1)
            val s = diseqSource[dIdx]
            activeDiseqBySourceHead[s] = nextDisequality(dIdx)
            activeDiseqLinks[dIdx] = -1L
        }
        retractPendingTightEdges(decisionLevel)
        if (processedTrailPos >= newBoolTrailSize) {
            processedTrailPos = newBoolTrailSize
            edgeOffset = 0
            diseqOffset = 0
        }
        entailedEdges.clear()
        // Removing edges can only weaken the equalities proved for the surviving prefix.
        checkedDiseq = minOf(checkedDiseq, activeDiseq.size)
        if (checkedDiseq == 0) {
            pendingTightEdges.clear()
            pendingTightLevels.clear()
        }
        resetRecheckProgress()
        guards?.retract()
    }

    @Suppress("LongParameterList")
    fun propagate(
        boolTrail: IntArrayList,
        bools: IntArray,
        boolLevels: IntArray,
        context: SearchContext,
        stop: ExecutionControl,
        imply: ((Int, SearchExplanation) -> ComponentResult)?,
    ): ComponentResult = propagateWithLate(boolTrail, bools, boolLevels, context, stop, imply, activateLate = null)

    @Suppress("ReturnCount", "LongParameterList")
    fun propagateWithLate(
        boolTrail: IntArrayList,
        bools: IntArray,
        boolLevels: IntArray,
        context: SearchContext,
        stop: ExecutionControl,
        imply: ((Int, SearchExplanation) -> ComponentResult)?,
        activateLate: ((ExecutionControl) -> ComponentResult?)?,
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
        if (activateLate != null) {
            activateLate(localStop)?.let { return it }
        }
        if (checkedDiseq < activeDiseq.size || !pendingTightEdges.isEmpty()) {
            val diseqConflict = checkActiveDisequalities(localStop)
            if (diseqConflict != null) return diseqConflict
        }
        if (localStop.forcePoll()) return ComponentResult.Indeterminate
        return if (imply == null) {
            ComponentResult.Consistent
        } else {
            if (guardsEdgeCount < totalEdgeCount || guardsDiseqCount < totalDiseqCount) {
                guards = DifferenceGuards.create(
                    guardSnapshot(), engine, diseqSource, diseqTarget, numBools, localStop,
                )
                if (localStop.forcePoll()) return ComponentResult.Indeterminate
                guardsEdgeCount = totalEdgeCount
                guardsDiseqCount = totalDiseqCount
            }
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
        val staticEdgeStart = edges.first(guard)
        val staticEdgeCount = edges.end(guard) - staticEdgeStart
        val dynEdges = dynamicEdgesByGuard?.get(guard)
        val totalEdges = staticEdgeCount + (dynEdges?.size ?: 0)
        while (edgeOffset < totalEdges) {
            if (stop.stopBeforeItem()) return ComponentResult.Indeterminate
            val edge = if (edgeOffset < staticEdgeCount) {
                edges.items[staticEdgeStart + edgeOffset]
            } else {
                checkNotNull(dynEdges)[edgeOffset - staticEdgeCount]
            }
            activate(edge, level, stop)?.let { return it }
            edgeOffset++
        }
        val staticDiseqStart = disequalities.first(guard)
        val staticDiseqCount = disequalities.end(guard) - staticDiseqStart
        val dynDiseqs = dynamicDiseqsByGuard?.get(guard)
        val totalDiseqs = staticDiseqCount + (dynDiseqs?.size ?: 0)
        while (diseqOffset < totalDiseqs) {
            if (stop.stopBeforeItem()) return ComponentResult.Indeterminate
            val dIdx = if (diseqOffset < staticDiseqCount) {
                disequalities.items[staticDiseqStart + diseqOffset]
            } else {
                checkNotNull(dynDiseqs)[diseqOffset - staticDiseqCount]
            }
            activateDisequality(dIdx, level)
            diseqOffset++
        }
        edgeOffset = 0
        diseqOffset = 0
        processedTrailPos++
        return null
    }

    private fun activateDisequality(dIdx: Int, level: Int) {
        if (activeDiseqLinks[dIdx] != -1L) return
        activeDiseq.add(dIdx)
        activeDiseqLevels.add(level)
        val s = diseqSource[dIdx]
        activeDiseqLinks[dIdx] = (activeDiseqBySourceHead[s].toLong() shl 32) or diseqTarget[dIdx].toLong()
        activeDiseqBySourceHead[s] = dIdx
    }

    private fun nextDisequality(index: Int): Int = (activeDiseqLinks[index] shr 32).toInt()

    private inline fun forEachEdgeOfGuard(guard: Int, visit: (Int) -> Unit) {
        edges.forEach(guard, visit)
        val dyn = dynamicEdgesByGuard?.get(guard) ?: return
        for (i in 0 until dyn.size) visit(dyn[i])
    }

    // Null once `edge` is active.
    private fun activate(edge: Int, level: Int, stop: ExecutionControl): ComponentResult? {
        return when (val result = engine.activateEdge(edge, level, stop)) {
            DifferenceActivation.Consistent.AlreadyActive,
            DifferenceActivation.Consistent.Implied -> null
            DifferenceActivation.Consistent.Slack,
            DifferenceActivation.Consistent.OrderedTight -> {
                // Neither a slack edge nor an order-preserving tight edge can create a zero-reduced
                // cycle or force a new equality, though either can shorten a path for guard sweeps.
                if (edge !in entailedEdges) changed = true
                null
            }
            DifferenceActivation.Consistent.Tight -> {
                resetRecheckProgress()
                if (edge !in entailedEdges) {
                    changed = true
                    if (!engine.strict[edge] && checkedDiseq > 0) {
                        pendingTightEdges.add(edge)
                        pendingTightLevels.add(level)
                    }
                }
                null
            }
            DifferenceActivation.Abandoned -> ComponentResult.Indeterminate
            is DifferenceActivation.Conflict -> {
                val explanation = cycleConflict(result.cycleEdges, stop) ?: return ComponentResult.Indeterminate
                ComponentResult.Conflict(explanation)
            }
        }
    }

    private fun markEntailedComplement(refutedEdge: Int, negGuard: Int) = forEachEdgeOfGuard(negGuard) { edge ->
        if (engine.isExactComplement(refutedEdge, edge)) entailedEdges.add(edge)
    }

    private fun markEntailedDiseqComplement(diseqIdx: Int, negGuard: Int) {
        val s = diseqSource[diseqIdx]
        val t = diseqTarget[diseqIdx]
        val bound = disequalityAt(diseqIdx).bound
        forEachEdgeOfGuard(negGuard) { edge ->
            if (engine.strict[edge]) return@forEachEdgeOfGuard
            val weight = edgeBound(edge)
            val forward = engine.source[edge] == s && engine.target[edge] == t && weight == bound
            val backward = engine.source[edge] == t && engine.target[edge] == s && weight == bound.negated()
            if (forward || backward) entailedEdges.add(edge)
        }
    }

    private fun retractPendingTightEdges(decisionLevel: Int) {
        var kept = 0
        for (i in 0 until pendingTightEdges.size) {
            val level = pendingTightLevels[i]
            if (level <= decisionLevel) {
                pendingTightEdges[kept] = pendingTightEdges[i]
                pendingTightLevels[kept] = level
                kept++
            }
        }
        pendingTightEdges.truncateTo(kept)
        pendingTightLevels.truncateTo(kept)
    }

    private fun resetRecheckProgress() {
        recheckSccRevision = -1L
        recheckEdgePos = 0
        affectedSccs.clear()
        affectedSccMarks.clear()
        recheckSccPos = 0
        recheckNodePos = -1
        recheckDiseq = -1
    }

    private fun disequalityConsistent(index: Int): Boolean {
        val dIdx = activeDiseq[index]
        val source = diseqSource[dIdx]
        return disequalityConsistent(source, engine.zeroReducedSccOf(source), dIdx)
    }

    private fun disequalityConsistent(source: Int, scc: Int, dIdx: Int): Boolean {
        val target = activeDiseqLinks[dIdx].toInt()
        return engine.zeroReducedSccOf(target) != scc || !engine.matchesDisequalityBound(source, target, dIdx)
    }

    @Suppress("ReturnCount")
    private fun buildDisequalityConflict(dIdx: Int, stop: DifferenceGuardStop): ComponentResult {
        val s = diseqSource[dIdx]
        val t = diseqTarget[dIdx]
        val pathBack = engine.zeroReducedPath(t, s, stop) ?: return ComponentResult.Indeterminate
        val pathForward = engine.zeroReducedPath(s, t, stop) ?: return ComponentResult.Indeterminate
        val explanation = disequalityConflict(disequalityAt(dIdx).guard, pathBack, pathForward, stop)
            ?: return ComponentResult.Indeterminate
        return ComponentResult.Conflict(explanation)
    }

    // Any newly entailed equality must lie on a zero-weight cycle using at least one pending tight edge,
    // so both endpoints of any newly violated disequality belong to the SCC of such an edge's endpoints.
    @Suppress("ReturnCount")
    private fun collectAffectedSccs(stop: DifferenceGuardStop): Boolean {
        if (recheckSccRevision != engine.sccRevision) {
            resetRecheckProgress()
            recheckSccRevision = engine.sccRevision
        }
        while (recheckEdgePos < pendingTightEdges.size) {
            if (stop.stoppedAfter()) return false
            val edge = pendingTightEdges[recheckEdgePos]
            val u = engine.source[edge]
            val v = engine.target[edge]
            if (engine.sameZeroReducedScc(u, v)) {
                val scc = engine.zeroReducedSccOf(u)
                if (affectedSccMarks.add(scc)) affectedSccs.add(scc)
            }
            recheckEdgePos++
        }
        return true
    }

    @Suppress("ReturnCount")
    private fun checkAffectedNodeDisequalities(source: Int, scc: Int, stop: DifferenceGuardStop): ComponentResult? {
        while (recheckDiseq >= 0) {
            recheckDiseq = stop.advanceChainUnmetered(
                recheckDiseq,
                nextOf = { nextDisequality(it) },
                matches = { disequalityConsistent(source, scc, it) },
            )
            if (recheckDiseq < 0) break
            if (stop.stoppedAfter()) return ComponentResult.Indeterminate
            if (disequalityConsistent(source, scc, recheckDiseq)) {
                recheckDiseq = nextDisequality(recheckDiseq)
                continue
            }
            return buildDisequalityConflict(recheckDiseq, stop)
        }
        return null
    }

    @Suppress("ReturnCount")
    private fun checkAffectedSccs(stop: DifferenceGuardStop): ComponentResult? {
        if (!collectAffectedSccs(stop)) return ComponentResult.Indeterminate
        while (recheckSccPos < affectedSccs.size) {
            val scc = affectedSccs[recheckSccPos]
            if (recheckNodePos < 0) recheckNodePos = engine.zeroReducedSccStart(scc)
            val outcome = scanAffectedSccNodes(scc, stop)
            if (outcome != null) return outcome
            recheckSccPos++
            recheckNodePos = -1
        }
        return null
    }

    @Suppress("ReturnCount")
    private fun scanAffectedSccNodes(scc: Int, stop: DifferenceGuardStop): ComponentResult? {
        val sccEnd = engine.zeroReducedSccEnd(scc)
        while (recheckNodePos < sccEnd) {
            if (recheckDiseq < 0) {
                recheckNodePos = stop.advanceUnmetered(recheckNodePos, sccEnd) { pos ->
                    activeDiseqBySourceHead[engine.zeroReducedSccNode(pos)] < 0
                }
                if (recheckNodePos == sccEnd) break
                if (stop.stoppedAfter()) return ComponentResult.Indeterminate
                val head = activeDiseqBySourceHead[engine.zeroReducedSccNode(recheckNodePos)]
                if (head < 0) {
                    recheckNodePos++
                    continue
                }
                recheckDiseq = head
            }
            val conflict = checkAffectedNodeDisequalities(engine.zeroReducedSccNode(recheckNodePos), scc, stop)
            if (conflict != null) return conflict
            recheckNodePos++
        }
        return null
    }

    @Suppress("ReturnCount")
    private fun checkActiveDisequalities(stop: DifferenceGuardStop): ComponentResult? {
        if (!engine.ensureZeroReducedScc(stop)) return ComponentResult.Indeterminate
        if (!pendingTightEdges.isEmpty()) {
            val recheckConflict = checkAffectedSccs(stop)
            if (recheckConflict != null) return recheckConflict
            pendingTightEdges.clear()
            pendingTightLevels.clear()
            resetRecheckProgress()
        }
        while (checkedDiseq < activeDiseq.size) {
            checkedDiseq = stop.advanceUnmetered(checkedDiseq, activeDiseq.size, ::disequalityConsistent)
            if (checkedDiseq == activeDiseq.size) break
            if (stop.stoppedAfter()) return ComponentResult.Indeterminate
            if (disequalityConsistent(checkedDiseq)) {
                checkedDiseq++
                continue
            }
            return buildDisequalityConflict(activeDiseq[checkedDiseq], stop)
        }
        return null
    }

    private fun cycleConflict(cycleEdges: IntArray, stop: ExecutionControl): SearchExplanation? {
        if (stop.stoppedAfter(cycleEdges.size.toLong() + 1L)) return null
        premises.clear()
        for (edge in cycleEdges) premises.add(edgeGuard(edge))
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
        for (edge in pathBack) premises.add(edgeGuard(edge))
        for (edge in pathForward) premises.add(edgeGuard(edge))
        return if (stop()) null else premises.explanation()
    }

    // The witness over `count` source variables, with those outside the constraints at one of their bounds. Null when a
    // value leaves its bounds.
    @Suppress("ReturnCount", "LongParameterList")
    fun sourcePoint(
        count: Int,
        lower: (Int) -> BigFraction?,
        upper: (Int) -> BigFraction?,
        stop: ExecutionControl,
        marginColumn: Int = -1,
        integralOnly: Boolean = false,
    ): List<BigFraction>? {
        val witness = engine.extractWitness(
            fragment.zeroNode, activeDiseq, diseqSource, diseqTarget, stop,
            diseqBound = { disequalityAt(it).bound },
            integralOnly = integralOnly,
        ) ?: return null
        val candidate = ArrayList<BigFraction>(count)
        var node = 0
        for (variable in 0 until count) {
            if (stop.stoppedAfter(2)) return null
            if (variable == marginColumn) {
                candidate += BigFraction.ONE
                continue
            }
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
            val dynamicEdges = ArrayList<RealDifferenceEdge>()
            val dynamicDisequalities = ArrayList<RealDifferenceDisequality>()
            val staticEdges = fragment.edges.size
            val staticDiseqs = fragment.disequalities.size
            val engine = DifferenceEngine.create(
                fragment, scale, stop, prior?.engine,
                exactEdgeBound = { index ->
                    if (index < staticEdges) fragment.exactBound(index) else dynamicEdges[index - staticEdges].bound
                },
                exactDiseqBound = { index ->
                    if (index < staticDiseqs) {
                        fragment.disequalities[index].bound
                    } else {
                        dynamicDisequalities[index - staticDiseqs].bound
                    }
                },
            ) ?: return null
            val guards = DifferenceGuards.create(
                fragment, engine, diseqSource, diseqTarget, numBools, stop,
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
                    numBools = numBools,
                    dynamicEdges = dynamicEdges,
                    dynamicDisequalities = dynamicDisequalities,
                )
            }
        }
    }
}

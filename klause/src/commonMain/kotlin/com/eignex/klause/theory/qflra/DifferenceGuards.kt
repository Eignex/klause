package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceEngine
import com.eignex.klause.arithmetic.difference.DifferencePathCompletion
import com.eignex.klause.arithmetic.difference.DifferencePathScratch
import com.eignex.klause.arithmetic.difference.DifferenceSystem
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList

// Theory propagation of open difference guards whose edge would close a negative cycle (or whose
// disequality is refuted by entailed equality), following Cotton and Maler, "Fast and Flexible
// Difference Constraint Propagation for DPLL(T)", SAT 2006, https://doi.org/10.1007/11814948_19.
@Suppress("ReturnCount", "LongParameterList", "TooManyFunctions")
internal class DifferenceGuards private constructor(
    private val base: DifferenceSystem<*>,
    private val engine: DifferenceEngine,
    private val diseqSource: IntArray,
    private val diseqTarget: IntArray,
    private val bucketStart: IntArray,
    private val bucketEdge: IntArray,
    private val bucketGuard: IntArray,
    private val guardedDisequalities: IntArray,
) {
    private enum class BucketPhase { Idle, Scanning, Searching, Implying }

    private val violatedEdges = IntArrayList()
    private val scratch = DifferencePathScratch(base.numNodes)
    private val premises = GuardPremises()
    private var cursor = 0
    private var sweptSinceChange = 0
    private var bucketPhase = BucketPhase.Idle
    private var bucketVisit = 0
    private var bucketHasOpen = false
    private var violatedPos = 0
    private var diseqCursor = 0
    private var sweepingDisequalities = false
    private var sweepRevision = engine.potentialRevision

    fun retract() {
        sweptSinceChange = 0
        diseqCursor = 0
        sweepingDisequalities = false
        clearBucket()
        sweepRevision = engine.potentialRevision
    }

    private fun clearBucket() {
        bucketPhase = BucketPhase.Idle
        bucketVisit = 0
        bucketHasOpen = false
        violatedEdges.clear()
        violatedPos = 0
        scratch.completion = DifferencePathCompletion.Declined
    }

    private fun finishBucket() {
        if (bucketPhase != BucketPhase.Idle) clearBucket()
        cursor = if (cursor + 1 < base.numNodes) cursor + 1 else 0
        sweptSinceChange++
    }

    fun propagate(
        changed: Boolean,
        context: SearchContext,
        owner: ExecutionControl,
        imply: (Int, SearchExplanation) -> ComponentResult,
        onImpliedEdge: ((Int, Int) -> Unit)? = null,
        onImpliedDiseq: ((Int, Int) -> Unit)? = null,
    ): ComponentResult {
        if (changed || engine.potentialRevision != sweepRevision) {
            retract()
        }
        val stop = DifferenceGuardStop(context, owner)
        if (stop.forcePoll()) return ComponentResult.Indeterminate
        return sweep(context, stop, imply, onImpliedEdge, onImpliedDiseq)
    }

    private fun sweep(
        context: SearchContext,
        stop: DifferenceGuardStop,
        imply: (Int, SearchExplanation) -> ComponentResult,
        onImpliedEdge: ((Int, Int) -> Unit)?,
        onImpliedDiseq: ((Int, Int) -> Unit)?,
    ): ComponentResult {
        if (sweepingDisequalities) {
            val diseqResult = sweepDisequalities(context, stop, imply, onImpliedDiseq)
            if (diseqResult != null) return diseqResult
            return if (stop.forcePoll()) ComponentResult.Indeterminate else ComponentResult.Consistent
        }
        var heads = 0
        val numNodes = base.numNodes
        while (sweptSinceChange < numNodes && heads < DIFFERENCE_GUARD_HEAD_SWEEP_BUDGET) {
            if (stop()) return ComponentResult.Indeterminate
            val origin = cursor
            if (bucketPhase == BucketPhase.Idle && bucketStart[origin] == bucketStart[origin + 1]) {
                finishBucket()
                continue
            }
            val outcome = sweepBucket(origin, context, stop, imply, onImpliedEdge)
            if (outcome != null) return outcome
            val countedHead = bucketHasOpen
            finishBucket()
            if (countedHead) heads++
        }
        if (diseqCursor < guardedDisequalities.size) {
            sweepingDisequalities = true
            val diseqResult = sweepDisequalities(context, stop, imply, onImpliedDiseq)
            if (diseqResult != null) return diseqResult
        }
        return if (stop.forcePoll()) ComponentResult.Indeterminate else ComponentResult.Consistent
    }

    private fun sweepBucket(
        origin: Int,
        context: SearchContext,
        stop: DifferenceGuardStop,
        imply: (Int, SearchExplanation) -> ComponentResult,
        onImpliedEdge: ((Int, Int) -> Unit)?,
    ): ComponentResult? {
        if (bucketPhase == BucketPhase.Idle) {
            bucketPhase = BucketPhase.Scanning
            bucketVisit = bucketStart[origin]
            bucketHasOpen = false
            violatedEdges.clear()
            violatedPos = 0
            engine.prepareOpenBucket(origin, scratch)
        }
        if (bucketPhase == BucketPhase.Scanning) {
            val end = bucketStart[origin + 1]
            while (bucketVisit < end) {
                if (stop.stoppedAfter()) return ComponentResult.Indeterminate
                val visit = bucketVisit
                if (context.boolValue(Lit.variable(bucketGuard[visit])) == null) {
                    bucketHasOpen = true
                    val edge = bucketEdge[visit]
                    if (engine.recordOpenBucketEdge(edge, scratch, stop)) {
                        violatedEdges.add(edge)
                    }
                }
                bucketVisit = visit + 1
            }
            if (!bucketHasOpen || violatedEdges.isEmpty()) return null
            bucketPhase = BucketPhase.Searching
        }
        if (bucketPhase == BucketPhase.Searching) {
            if (stop.forcePoll()) return ComponentResult.Indeterminate
            when (engine.resumeOpenBucketPaths(scratch, stop)) {
                DifferencePathCompletion.Abandoned -> return ComponentResult.Indeterminate
                DifferencePathCompletion.Declined -> return null
                DifferencePathCompletion.Completed -> {
                    bucketPhase = BucketPhase.Implying
                    violatedPos = 0
                }
            }
        }
        return implyViolated(origin, context, stop, imply, onImpliedEdge)
    }

    private fun implyViolated(
        origin: Int,
        context: SearchContext,
        stop: DifferenceGuardStop,
        imply: (Int, SearchExplanation) -> ComponentResult,
        onImpliedEdge: ((Int, Int) -> Unit)?,
    ): ComponentResult? {
        while (violatedPos < violatedEdges.size) {
            if (stop.stoppedAfter()) return ComponentResult.Indeterminate
            val outcome = checkViolatedEdge(origin, violatedEdges[violatedPos], context, stop, imply, onImpliedEdge)
            if (outcome != null) {
                if (outcome is ComponentResult.Conflict) retract()
                return outcome
            }
            violatedPos++
        }
        return null
    }

    private fun checkViolatedEdge(
        origin: Int,
        edge: Int,
        context: SearchContext,
        stop: DifferenceGuardStop,
        imply: (Int, SearchExplanation) -> ComponentResult,
        onImpliedEdge: ((Int, Int) -> Unit)?,
    ): ComponentResult? {
        val guard = base.edges[edge].guard
        val src = engine.source[edge]
        if (context.boolValue(Lit.variable(guard)) != null || !scratch.settled(src)) return null
        stop.charge(3)
        if (!engine.mayCloseNegativeCycle(origin, edge, scratch, stop)) return null
        if (stop.forcePoll()) return ComponentResult.Indeterminate
        val path = scratch.pathTo(src, engine.source, stop)
            ?: return if (stop()) ComponentResult.Indeterminate else null
        val reason = edgeReason(edge, path, context, stop)
            ?: return if (stop()) ComponentResult.Indeterminate else null
        if (stop.forcePoll()) return ComponentResult.Indeterminate
        val negGuard = Lit.negate(guard)
        val outcome = imply(negGuard, reason)
        if (outcome !is ComponentResult.Consistent) return outcome
        onImpliedEdge?.invoke(edge, negGuard)
        return null
    }

    private fun sweepDisequalities(
        context: SearchContext,
        stop: DifferenceGuardStop,
        imply: (Int, SearchExplanation) -> ComponentResult,
        onImpliedDiseq: ((Int, Int) -> Unit)?,
    ): ComponentResult? {
        if (!engine.ensureZeroReducedScc(stop)) return ComponentResult.Indeterminate
        while (diseqCursor < guardedDisequalities.size) {
            if (stop.stoppedAfter()) return ComponentResult.Indeterminate
            val outcome = checkDisequality(guardedDisequalities[diseqCursor], context, stop, imply, onImpliedDiseq)
            if (outcome != null) {
                if (outcome is ComponentResult.Conflict) retract()
                return outcome
            }
            diseqCursor++
        }
        sweepingDisequalities = false
        return null
    }

    private fun checkDisequality(
        idx: Int,
        context: SearchContext,
        stop: DifferenceGuardStop,
        imply: (Int, SearchExplanation) -> ComponentResult,
        onImpliedDiseq: ((Int, Int) -> Unit)?,
    ): ComponentResult? {
        val guard = base.disequalities[idx].guard
        if (context.boolValue(Lit.variable(guard)) != null) return null
        val s = diseqSource[idx]
        val t = diseqTarget[idx]
        if (!engine.sameZeroReducedScc(s, t) || !engine.matchesDisequalityBound(s, t, idx)) return null
        val pathBack = engine.zeroReducedPath(t, s, stop)
            ?: return if (stop()) ComponentResult.Indeterminate else null
        val pathForward = engine.zeroReducedPath(s, t, stop)
            ?: return if (stop()) ComponentResult.Indeterminate else null
        val reason = disequalityReason(guard, pathBack, pathForward, context, stop)
            ?: return if (stop()) ComponentResult.Indeterminate else null
        if (stop.forcePoll()) return ComponentResult.Indeterminate
        val negGuard = Lit.negate(guard)
        val outcome = imply(negGuard, reason)
        if (outcome !is ComponentResult.Consistent) return outcome
        onImpliedDiseq?.invoke(idx, negGuard)
        return null
    }

    private fun edgeReason(
        edge: Int,
        path: IntArray,
        context: SearchContext,
        stop: DifferenceGuardStop,
    ): SearchExplanation? {
        stop.charge(path.size * 2L + 1L)
        if (stop.forcePoll()) return null
        if (!engine.verifyNegativeCycle(edge, path, stop)) return null
        premises.clear()
        premises.add(base.edges[edge].guard)
        for (step in path) {
            if (stop.stoppedAfter()) return null
            if (!premises.addHeld(base.edges[step].guard, context)) return null
        }
        stop.charge(premises.size.toLong())
        return if (stop.forcePoll()) null else premises.explanation()
    }

    private fun disequalityReason(
        diseqGuard: Int,
        pathBack: IntArray,
        pathForward: IntArray,
        context: SearchContext,
        stop: DifferenceGuardStop,
    ): SearchExplanation? {
        stop.charge((pathBack.size + pathForward.size) * 2L + 1L)
        if (stop.forcePoll()) return null
        premises.clear()
        premises.add(diseqGuard)
        if (!collectPathPremises(pathBack, context, stop) || !collectPathPremises(pathForward, context, stop)) {
            return null
        }
        stop.charge(premises.size.toLong())
        return if (stop.forcePoll()) null else premises.explanation()
    }

    private fun collectPathPremises(
        path: IntArray,
        context: SearchContext,
        stop: ExecutionControl,
    ): Boolean {
        for (step in path) {
            stop.charge(1)
            if (stop() || step !in base.edges.indices || !engine.isActive(step)) return false
            if (!premises.addHeld(base.edges[step].guard, context)) return false
        }
        return true
    }

    internal companion object {
        @Suppress("LongParameterList")
        fun create(
            base: DifferenceSystem<*>,
            engine: DifferenceEngine,
            diseqSource: IntArray,
            diseqTarget: IntArray,
            numBools: Int,
            stop: ExecutionControl,
        ): DifferenceGuards? {
            val bucketStart = IntArray(base.numNodes + 1)
            var guardedEdges = 0
            for (edgeIndex in base.edges.indices) {
                if (stop.stoppedAfter()) return null
                val guard = base.edges[edgeIndex].guard
                if (guard == DifferenceEdge.ALWAYS) continue
                if (Lit.variable(guard) !in 0 until numBools) return null
                bucketStart[engine.target[edgeIndex] + 1]++
                guardedEdges++
            }
            val guardedDiseqList = IntArrayList()
            for (index in base.disequalities.indices) {
                if (stop.stoppedAfter()) return null
                val guard = base.disequalities[index].guard
                if (guard == DifferenceEdge.ALWAYS) continue
                if (Lit.variable(guard) !in 0 until numBools) return null
                guardedDiseqList.add(index)
            }
            if (guardedEdges == 0 && guardedDiseqList.isEmpty()) return null
            if (stop.stoppedAfter(guardedEdges * 4L + base.numNodes * 16L)) return null
            for (node in 1..base.numNodes) {
                bucketStart[node] += bucketStart[node - 1]
            }
            val bucketEdge = IntArray(guardedEdges)
            val bucketGuard = IntArray(guardedEdges)
            val incoming = bucketStart.copyOf()
            for (edgeIndex in base.edges.indices) {
                if (stop.stoppedAfter()) return null
                val guard = base.edges[edgeIndex].guard
                if (guard != DifferenceEdge.ALWAYS) {
                    val slot = incoming[engine.target[edgeIndex]]++
                    bucketEdge[slot] = edgeIndex
                    bucketGuard[slot] = guard
                }
            }
            val prepared = DifferenceGuards(
                base = base,
                engine = engine,
                diseqSource = diseqSource,
                diseqTarget = diseqTarget,
                bucketStart = bucketStart,
                bucketEdge = bucketEdge,
                bucketGuard = bucketGuard,
                guardedDisequalities = guardedDiseqList.toIntArray(),
            )
            return if (stop()) null else prepared
        }
    }
}

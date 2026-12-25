package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferencePathCompletion
import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.arithmetic.difference.RealDifferenceEngine
import com.eignex.klause.arithmetic.difference.RealDifferenceFragment
import com.eignex.klause.arithmetic.difference.RealDifferenceLongScale
import com.eignex.klause.arithmetic.difference.RealDifferencePathScratch
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Theory propagation of open real-difference guards whose edge would close a negative cycle (or whose
// disequality is refuted by entailed equality), following Cotton and Maler, "Fast and Flexible
// Difference Constraint Propagation for DPLL(T)", SAT 2006, https://doi.org/10.1007/11814948_19.
@Suppress("ReturnCount", "LongParameterList")
internal class RealDifferenceGuards private constructor(
    private val base: RealDifferenceFragment,
    private val engine: RealDifferenceEngine,
    private val diseqSource: IntArray,
    private val diseqTarget: IntArray,
    private val diseqScaledBounds: LongArray?,
    private val bucketStart: IntArray,
    private val bucketEdge: IntArray,
    private val bucketGuard: IntArray,
    private val guardedDisequalities: IntArray,
) {
    private val openEdges = IntArrayList()
    private val violatedEdges = IntArrayList()
    private val scratch = RealDifferencePathScratch(base.numNodes)
    private val reasonSeen = IntHashSet()
    private val reasonLits = IntArrayList()
    private var cursor = 0
    private var sweptSinceChange = 0
    private var diseqSwept = false
    private var reset = true

    fun retract() {
        reset = true
        sweptSinceChange = 0
        diseqSwept = false
        scratch.completion = DifferencePathCompletion.Declined
    }

    fun propagate(
        changed: Boolean,
        context: SearchContext,
        owner: ExecutionControl,
        imply: (Int, SearchExplanation) -> ComponentResult,
    ): ComponentResult {
        var interrupted = false
        var remaining = DIFFERENCE_GUARD_POLL_INTERVAL
        fun nativeStop(): Boolean {
            if (!interrupted) interrupted = context.executionControls.exhausted
            return interrupted
        }
        fun forcePoll(): Boolean {
            remaining = DIFFERENCE_GUARD_POLL_INTERVAL
            if (!nativeStop()) interrupted = context.cancelled() || owner.isCancelled()
            return nativeStop()
        }
        fun advance(units: Long): Boolean {
            if (nativeStop()) return true
            if (units >= remaining) return forcePoll()
            remaining -= units.toInt()
            return false
        }
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = advance(1)

            override fun deadline() = owner.deadline()
            override val accounting get() = owner.accounting

            override val admission get() = admissionFrom(owner)
        }
        if (forcePoll()) {
            reset = true
            scratch.completion = DifferencePathCompletion.Declined
            return ComponentResult.Indeterminate
        }
        if (changed || reset) {
            sweptSinceChange = 0
            diseqSwept = false
            reset = false
        }
        scratch.completion = DifferencePathCompletion.Declined
        val result = sweep(context, stop, ::forcePoll, imply)
        if (result is ComponentResult.Indeterminate) {
            reset = true
            scratch.completion = DifferencePathCompletion.Declined
        }
        return result
    }

    private fun sweep(
        context: SearchContext,
        stop: ExecutionControl,
        forcePoll: () -> Boolean,
        imply: (Int, SearchExplanation) -> ComponentResult,
    ): ComponentResult {
        var heads = 0
        val numNodes = base.numNodes
        while (sweptSinceChange < numNodes && heads < DIFFERENCE_GUARD_HEAD_SWEEP_BUDGET) {
            if (stop()) return ComponentResult.Indeterminate
            val origin = cursor
            cursor = if (cursor + 1 < numNodes) cursor + 1 else 0
            sweptSinceChange++
            val first = bucketStart[origin]
            val end = bucketStart[origin + 1]
            if (first == end) continue
            openEdges.clear()
            for (visit in first until end) {
                stop.charge(1)
                if (stop()) return ComponentResult.Indeterminate
                if (context.boolValue(Lit.variable(bucketGuard[visit])) == null) {
                    openEdges.add(bucketEdge[visit])
                }
            }
            if (openEdges.isEmpty()) continue
            val completion = engine.shortestPathsForOpenBucket(origin, openEdges, violatedEdges, scratch, stop)
            if (violatedEdges.isEmpty()) {
                if (completion == DifferencePathCompletion.Abandoned || stop()) return ComponentResult.Indeterminate
                continue
            }
            heads++
            if (forcePoll()) return ComponentResult.Indeterminate
            when (completion) {
                DifferencePathCompletion.Abandoned -> return ComponentResult.Indeterminate
                DifferencePathCompletion.Declined -> continue
                DifferencePathCompletion.Completed -> Unit
            }
            var impliedAny = false
            for (i in 0 until violatedEdges.size) {
                stop.charge(1)
                if (stop()) return ComponentResult.Indeterminate
                val edge = violatedEdges[i]
                val guard = base.edges[edge].guard
                val src = engine.source[edge]
                if (context.boolValue(Lit.variable(guard)) != null || !scratch.settled(src)) continue
                stop.charge(3)
                if (!engine.closesNegativeCycle(origin, edge, scratch, stop)) continue
                if (forcePoll()) return ComponentResult.Indeterminate
                val path = scratch.pathTo(src, engine.source, stop)
                    ?: if (stop()) return ComponentResult.Indeterminate else continue
                val reason = edgeReason(edge, path, context, stop, forcePoll)
                    ?: if (stop()) return ComponentResult.Indeterminate else continue
                if (forcePoll()) return ComponentResult.Indeterminate
                val outcome = imply(Lit.negate(guard), reason)
                if (outcome !is ComponentResult.Consistent) {
                    scratch.completion = DifferencePathCompletion.Declined
                    return outcome
                }
                impliedAny = true
            }
            if (impliedAny) {
                scratch.completion = DifferencePathCompletion.Declined
                return ComponentResult.Consistent
            }
        }
        if (guardedDisequalities.isNotEmpty() && !diseqSwept) {
            val diseqResult = sweepDisequalities(context, stop, forcePoll, imply)
            if (diseqResult != null) return diseqResult
        }
        return if (forcePoll()) ComponentResult.Indeterminate else ComponentResult.Consistent
    }

    private fun sweepDisequalities(
        context: SearchContext,
        stop: ExecutionControl,
        forcePoll: () -> Boolean,
        imply: (Int, SearchExplanation) -> ComponentResult,
    ): ComponentResult? {
        if (!engine.ensureZeroReducedScc(stop)) return ComponentResult.Indeterminate
        var impliedAny = false
        for (idx in guardedDisequalities) {
            stop.charge(1)
            if (stop()) return ComponentResult.Indeterminate
            val disequality = base.disequalities[idx]
            val guard = disequality.guard
            if (context.boolValue(Lit.variable(guard)) != null) continue
            val s = diseqSource[idx]
            val t = diseqTarget[idx]
            if (!engine.sameZeroReducedScc(s, t)) continue
            if (!engine.potentialEquals(s, t, disequality.bound, diseqScaledBounds?.get(idx))) continue
            val pathBack = engine.zeroReducedPath(t, s, stop)
                ?: if (stop()) return ComponentResult.Indeterminate else continue
            val pathForward = engine.zeroReducedPath(s, t, stop)
                ?: if (stop()) return ComponentResult.Indeterminate else continue
            val reason = disequalityReason(guard, pathBack, pathForward, context, stop, forcePoll)
                ?: if (stop()) return ComponentResult.Indeterminate else continue
            if (forcePoll()) return ComponentResult.Indeterminate
            val outcome = imply(Lit.negate(guard), reason)
            if (outcome !is ComponentResult.Consistent) {
                scratch.completion = DifferencePathCompletion.Declined
                return outcome
            }
            impliedAny = true
        }
        diseqSwept = true
        if (impliedAny) {
            scratch.completion = DifferencePathCompletion.Declined
            return ComponentResult.Consistent
        }
        return null
    }

    private fun edgeReason(
        edge: Int,
        path: IntArray,
        context: SearchContext,
        stop: ExecutionControl,
        forcePoll: () -> Boolean,
    ): SearchExplanation? {
        stop.charge(path.size * 2L + 1L)
        if (forcePoll()) return null
        if (!engine.verifyNegativeCycle(edge, path, stop)) return null
        reasonSeen.clear()
        reasonLits.clear()
        val impliedLit = Lit.negate(base.edges[edge].guard)
        reasonSeen.add(impliedLit)
        reasonLits.add(impliedLit)
        for (step in path) {
            stop.charge(1)
            if (stop()) return null
            val guard = base.edges[step].guard
            if (guard != RealDifferenceEdge.ALWAYS) {
                if (context.boolValue(Lit.variable(guard)) != Lit.isPositive(guard)) return null
                val negated = Lit.negate(guard)
                if (reasonSeen.add(negated)) reasonLits.add(negated)
            }
        }
        stop.charge(reasonLits.size.toLong())
        return if (forcePoll()) null else SearchExplanation(reasonLits.toIntArray())
    }

    private fun disequalityReason(
        diseqGuard: Int,
        pathBack: IntArray,
        pathForward: IntArray,
        context: SearchContext,
        stop: ExecutionControl,
        forcePoll: () -> Boolean,
    ): SearchExplanation? {
        stop.charge((pathBack.size + pathForward.size) * 2L + 1L)
        if (forcePoll()) return null
        reasonSeen.clear()
        reasonLits.clear()
        val impliedLit = Lit.negate(diseqGuard)
        reasonSeen.add(impliedLit)
        reasonLits.add(impliedLit)
        if (!collectPathPremises(pathBack, context, stop) || !collectPathPremises(pathForward, context, stop)) {
            return null
        }
        stop.charge(reasonLits.size.toLong())
        return if (forcePoll()) null else SearchExplanation(reasonLits.toIntArray())
    }

    private fun collectPathPremises(
        path: IntArray,
        context: SearchContext,
        stop: ExecutionControl,
    ): Boolean {
        for (step in path) {
            stop.charge(1)
            if (stop() || step !in base.edges.indices || !engine.isActive(step)) return false
            val guard = base.edges[step].guard
            if (guard != RealDifferenceEdge.ALWAYS) {
                if (context.boolValue(Lit.variable(guard)) != Lit.isPositive(guard)) return false
                val negated = Lit.negate(guard)
                if (reasonSeen.add(negated)) reasonLits.add(negated)
            }
        }
        return true
    }

    internal companion object {
        @Suppress("LongParameterList")
        fun create(
            base: RealDifferenceFragment,
            engine: RealDifferenceEngine,
            scale: RealDifferenceLongScale?,
            diseqSource: IntArray,
            diseqTarget: IntArray,
            numBools: Int,
            stop: ExecutionControl,
        ): RealDifferenceGuards? {
            val bucketStart = IntArray(base.numNodes + 1)
            var guardedEdges = 0
            for (edgeIndex in base.edges.indices) {
                stop.charge(1)
                if (stop()) return null
                val guard = base.edges[edgeIndex].guard
                if (guard == RealDifferenceEdge.ALWAYS) continue
                if (Lit.variable(guard) !in 0 until numBools) return null
                bucketStart[engine.target[edgeIndex] + 1]++
                guardedEdges++
            }
            val guardedDiseqList = IntArrayList()
            for (index in base.disequalities.indices) {
                stop.charge(1)
                if (stop()) return null
                val guard = base.disequalities[index].guard
                if (guard == RealDifferenceEdge.ALWAYS) continue
                if (Lit.variable(guard) !in 0 until numBools) return null
                guardedDiseqList.add(index)
            }
            if (guardedEdges == 0 && guardedDiseqList.isEmpty()) return null
            stop.charge(guardedEdges * 4L + base.numNodes * 16L)
            if (stop()) return null
            for (node in 1..base.numNodes) {
                bucketStart[node] += bucketStart[node - 1]
            }
            val bucketEdge = IntArray(guardedEdges)
            val bucketGuard = IntArray(guardedEdges)
            val incoming = bucketStart.copyOf()
            for (edgeIndex in base.edges.indices) {
                stop.charge(1)
                if (stop()) return null
                val guard = base.edges[edgeIndex].guard
                if (guard != RealDifferenceEdge.ALWAYS) {
                    val slot = incoming[engine.target[edgeIndex]]++
                    bucketEdge[slot] = edgeIndex
                    bucketGuard[slot] = guard
                }
            }
            val prepared = RealDifferenceGuards(
                base = base,
                engine = engine,
                diseqSource = diseqSource,
                diseqTarget = diseqTarget,
                diseqScaledBounds = scale?.disequalityBounds,
                bucketStart = bucketStart,
                bucketEdge = bucketEdge,
                bucketGuard = bucketGuard,
                guardedDisequalities = guardedDiseqList.toIntArray(),
            )
            return if (stop()) null else prepared
        }
    }
}

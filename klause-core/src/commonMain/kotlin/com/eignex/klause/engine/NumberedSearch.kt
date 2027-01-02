package com.eignex.klause.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
fun SolveResult.inSourceOrder(scope: NumberedBooleanScope): SolveResult = when (this) {
    is SolveResult.Sat -> copy(assignment = scope.lift(assignment))
    is SolveResult.Unknown -> this
    is SolveResult.Unsat -> copy(assumptionCore = assumptionCore?.let { pins ->
        Assumptions(
            IntArray(pins.numBools) { scope.layout.sourceId(pins.boolKeys[it]) }, pins.boolValues,
            pins.intKeys, pins.intValues, pins.deductions,
        )
    })
}

@InternalKlauseApi
fun MinimizeResult.inSourceOrder(scope: NumberedBooleanScope): MinimizeResult = when (this) {
    is MinimizeResult.Optimal -> copy(sample = scope.lift(sample))
    is MinimizeResult.BestFound -> copy(sample = scope.lift(sample))
    is MinimizeResult.Unbounded -> copy(sample = scope.lift(sample))
    is MinimizeResult.Infeasible, is MinimizeResult.Unknown -> this
}

@InternalKlauseApi
fun ResumableSolve.inSourceOrder(scope: NumberedBooleanScope): ResumableSolve =
    object : ResumableSolve by this, SlicePreparation {
        override val slicePreparationOnly: Boolean
            get() = (this@inSourceOrder as? SlicePreparation)?.slicePreparationOnly == true

        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
            this@inSourceOrder.runSlice(global, sliceMillis, sliceNodes)?.inSourceOrder(scope)
    }

@InternalKlauseApi
fun ResumableSearch.inSourceOrder(scope: NumberedBooleanScope): ResumableSearch =
    object : ResumableSearch by this, SlicePreparation, GapBoundedSearch {
        override val slicePreparationOnly: Boolean
            get() = (this@inSourceOrder as? SlicePreparation)?.slicePreparationOnly == true

        override val appliedOptimalityGap: Boolean
            get() = (this@inSourceOrder as? GapBoundedSearch)?.appliedOptimalityGap == true

        override val gapFloor: Double
            get() = (this@inSourceOrder as? GapBoundedSearch)?.gapFloor ?: Double.POSITIVE_INFINITY

        override val exhaustionBound: Double
            get() = (this@inSourceOrder as? GapBoundedSearch)?.exhaustionBound ?: Double.NaN

        override fun runSlice(
            global: ExecutionControl,
            sliceMillis: Long,
            sliceNodes: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = this@inSourceOrder.runSlice(global, sliceMillis, sliceNodes) {
            onIncumbent(it.inSourceOrder(scope) as MinimizeResult.WithSample)
        }?.inSourceOrder(scope)
    }

@InternalKlauseApi
fun SearchStream<MinimizeResult>.inSourceOrder(scope: NumberedBooleanScope): SearchStream<MinimizeResult> =
    PullSearchStream(
        pull = { if (hasNext()) next().inSourceOrder(scope) else null },
        release = ::close,
        terminal = { isDone },
    )

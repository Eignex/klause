package com.eignex.klause.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.ExecutionControl

// The same search with [transform] applied to every result a slice returns.
@InternalKlauseApi
fun ResumableSolve.mapResults(transform: (SolveResult) -> SolveResult): ResumableSolve =
    if (this is InstructionSlicedSolve) MappedInstructionSolve(this, transform) else MappedSolve(this, transform)

@InternalKlauseApi
fun InstructionSlicedSolve.mapResults(transform: (SolveResult) -> SolveResult): InstructionSlicedSolve =
    MappedInstructionSolve(this, transform)

private class MappedSolve(
    private val source: ResumableSolve,
    private val transform: (SolveResult) -> SolveResult,
) : ResumableSolve by source {
    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        source.runSlice(global, sliceMillis, sliceNodes)?.let(transform)
}

private class MappedInstructionSolve(
    private val source: InstructionSlicedSolve,
    private val transform: (SolveResult) -> SolveResult,
) : InstructionSlicedSolve by source {
    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        source.runSlice(global, sliceMillis, sliceNodes)?.let(transform)

    override fun runSlice(allowance: SliceAllowance): SolveResult? = source.runSlice(allowance)?.let(transform)
}

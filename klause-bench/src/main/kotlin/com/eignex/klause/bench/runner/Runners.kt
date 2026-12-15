package com.eignex.klause.bench.runner

import com.eignex.klause.bench.catalog.ProblemRef

/** Picks the source resolver for a catalog problem. */
object Runners {
    private val miniZinc = MiniZincRunner()
    private val exactMiniZinc = MiniZincRunner(exactFloats = true)

    internal fun runnerFor(ref: ProblemRef, exact: Boolean = false): Runner = when {
        miniZinc.supports(ref) -> if (exact) exactMiniZinc else miniZinc
        SourceCliRunner.supports(ref) -> SourceCliRunner
        InProcessRunner.supports(ref) -> InProcessRunner
        else -> error("${ref.name}: no runner supports format ${ref.format}")
    }

    internal fun resolve(ref: ProblemRef, exact: Boolean = false): ResolvedProblem = runnerFor(ref, exact).resolve(ref)
}

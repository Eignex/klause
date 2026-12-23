package com.eignex.klause.cli.driver

import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.result.TerminationReason

internal fun interruptedSolvable(reason: TerminationReason, admissionElapsedMs: Long): Solvable =
    sourceSolvable(SourceRendering.Interrupted(reason), admissionElapsedMs)

internal fun polynomialAssignment(sample: Sample): OpenTheoryAssignment = OpenTheoryAssignment.Sampled(sample)

private fun sourceSolvable(rendering: SourceRendering, admissionElapsedMs: Long): Solvable = Solvable(
    finite = null,
    render = { error("an open source witness is rendered without narrowing to Sample") },
    objectiveValue = null,
    rendering = rendering,
    routingElapsedMs = admissionElapsedMs,
)

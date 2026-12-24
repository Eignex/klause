package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.pipeline.linear.sourceAnswer
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf

internal fun oneOver(denominator: Long): SemanticRational = SemanticRational.of(BIG_ONE, bigIntOf(denominator))

internal fun mpsSemantics(
    tolerance: SourceTolerance = SourceTolerance(),
    gap: OptimalityTolerance? = null,
): EffectiveSourceSemantics =
    SourceSemantics(SourceFormat.MPS, feasibilityTolerance = tolerance, optimalityTolerance = gap).resolve()

// An integer column and a real column, each from 0 to 1, that add up to at least one half.
internal fun halfCover(objective: LinearSourceObjective): LinearSourceProblem = LinearSourceProblem(
    listOf(sourceVariable("x", true, 0L, 1L), sourceVariable("r", false, 0L, 1L)),
    listOf(LinearSourceRow(sourceTerms(0 to 1L, 1 to 1L), lower = oneOver(2))),
    objective,
)

internal fun PreparedSourceInvocation.solveFinite(
    callbacks: SourceExecutionCallbacks = SourceExecutionCallbacks(),
    request: (FiniteSolveShape) -> FiniteSolveRequest = { finiteRequest(it) },
): SourceExecutionResult = SourceSetup.execute(SourceExecutionRequest(this, finiteRequest = request), callbacks)

internal fun PreparedSourceInvocation.solveUnpresolved(
    options: ExecutionOptions = ExecutionOptions(),
): SourceExecutionResult =
    SourceSetup.execute(SourceExecutionRequest(this, options, presolveConfig = PresolveConfig.NONE))

internal fun nativeOptimum(point: Sample, value: BigFraction): OpenTheoryExecution.Optimize =
    OpenTheoryExecution.Optimize(
        OpenTheoryOptimum.Optimal(OpenTheoryAssignment.Sampled(point), value, SolveStats.EMPTY),
    )

// Checks the claim of a native lane that accepted `published` before it ended with `native`.
internal fun PreparedSourceInvocation.conclude(
    native: OpenTheoryExecution,
    published: Sample? = null,
): SourceExecutionResult =
    executeLinearSource(SourceExecutionRequest(this), SourceExecutionCallbacks()) { _, hooks, _ ->
        published?.let { hooks.finite.onSample(it) }
        SourceExecutionResult.Linear(this, native, native.sourceAnswer(this))
    }

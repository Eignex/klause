package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceRow
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.pipeline.linear.sourceAnswer
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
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
        SourceExecutionResult(this, native.sourceAnswer(this), NativeEvidence.Open(native))
    }

// Maximizes a tenth of an open integer column that a row holds to 3. A distinct extension keeps the source from
// binding a linear authority, so its proved optimum carries no linear result.
internal fun exactOpenMaximumWithoutLinearResult(): PreparedSourceInvocation {
    val distinct = LinearSourceExtension.Logical(
        listOf(
            LinearSourcePredicate.Distinct(
                listOf(
                    LinearSourcePredicate.Affine(sourceTerms(0 to 1L), BigFraction.ZERO),
                    LinearSourcePredicate.Affine(emptyList(), BigFraction.ofLong(4L)),
                ),
            ),
        ),
        root = 0,
    )
    val source = LinearSourceProblem(
        listOf(sourceVariable("n", true, 0L)),
        listOf(sourceRow(0 to 2L, upper = 7L)),
        LinearSourceObjective(listOf(LinearSourceTerm(0, oneOver(10))), sense = ObjectiveSense.MAXIMIZE),
        mpsSemantics(),
        binaryColumns = emptySet(),
        extensions = listOf(distinct),
    )
    return prepareSource(
        SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        maximize = true, boundCancellation = ExecutionControl { true },
    )
}

internal fun relativeSlack(denominator: Long) =
    SemanticOverrides(feasibilityTolerance = SourceTolerance(relative = oneOver(denominator)))

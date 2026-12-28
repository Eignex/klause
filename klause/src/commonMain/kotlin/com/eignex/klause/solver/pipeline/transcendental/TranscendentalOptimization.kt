package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.TranscendentalOptimizationExecution
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.TranscendentalTheoryRequest
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.asQuadraticExecution
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.transcendental.TranscendentalCondition
import com.eignex.klause.theory.transcendental.TranscendentalObjectiveQuery
import com.eignex.klause.theory.transcendental.TranscendentalWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.time.TimeSource

internal fun TranscendentalOptimizationExecution.asQuadraticExecution(
    invocation: PreparedSourceInvocation,
): QuadraticOptimizationExecution {
    // The publication retains source units even when the open result reports a minimized score.
    val accepted = result.acceptedIncumbent
    val answer = when (result.result) {
        is OpenTheoryOptimum.Infeasible -> SourceAnswer.Infeasible
        is OpenTheoryOptimum.Unbounded -> error("function objective descent requires a ray to report unboundedness")
        is OpenTheoryOptimum.Bounded ->
            accepted?.let { SourceAnswer.Incumbent(OpenTheoryAssignment.Sampled(it.sample), it.value) }
        is OpenTheoryOptimum.Optimal, is OpenTheoryOptimum.ExactOptimal ->
            accepted?.let { SourceAnswer.Optimal(OpenTheoryAssignment.Sampled(it.sample), it.value) }
    }
    return result.asQuadraticExecution(invocation, answer ?: SourceAnswer.Undecided(), workSpent)
}

// Optimize the request's captured objective and observe exact incumbent improvements.
internal fun OpenTheoryPipeline.optimize(
    request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams = TranscendentalTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    onAccepted: ((SourceIncumbentPublication) -> Unit)? = null,
): TranscendentalOptimizationExecution = optimizeTranscendental(request, params, engine, onAccepted)

internal fun optimizeTranscendental(
    request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams,
    engine: FiniteEngine,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    validate: ((TranscendentalAssignment, ExecutionControl) -> TerminationReason?)? = null,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): TranscendentalOptimizationExecution {
    val plan = request.preparedPlan
    val semantics = request.problem.semantics
    val completion = (plan.execution as? PreparedExecution.Transcendental)?.completion
    // Exported finite clauses would outlive the cutoff under which they were learned.
    if (!plan.capabilities.admission(engine, ExecutionOperation.OPTIMIZE).runnable ||
        !params.supportsInvocation(engine, completion != null)
    ) {
        val reason = if (plan.decline == PreparedPlanDecline.RESOURCE) TerminationReason.BudgetExhausted
        else TerminationReason.Unsupported
        return TranscendentalOptimizationExecution(OpenTheoryExecution.Optimize(
            OpenTheoryOptimum.Bounded(null, null, reason, SolveStats.EMPTY, semantics = semantics)), 0L, false)
    }
    val publication = SourcePublicationObserver(onAccepted)
    val objective = request.problem.objective ?: request.problem.objectiveExpression(
        requireNotNull(plan.quadraticObjective ?: plan.objective?.toQuadraticObjectiveSpec()),
    )
    val sense = when {
        request.problem.hasObjective -> request.problem.objectiveSense
        plan.quadraticObjective != null -> plan.quadraticSense
        plan.maximize -> ObjectiveSense.MAXIMIZE
        else -> ObjectiveSense.MINIMIZE
    }
    val traversal = if (engine == FiniteEngine.FIXED) engine else FiniteEngine.BACKTRACK
    return publication.execute {
        TranscendentalWorkerAdapter(
            completion?.problem ?: request.problem,
            params,
            traversal,
            composition = completion,
            bnbTuning = bnbTuning,
            localSearchTuning = localSearchTuning,
            backtrackTuning = backtrackTuning,
            lpEngineTuning = lpEngineTuning,
        ).use { worker ->
            TranscendentalDescent(worker, params, objective, sense, publication, validate).use { descent ->
                val result = requireNotNull(descent.advance(ExecutionControl.Never, Long.MAX_VALUE, -1L))
                    .withSourceSemantics(semantics)
                val execution = OpenTheoryExecution.Optimize(result, OpenEvidence(publication = publication.latest))
                TranscendentalOptimizationExecution(execution, worker.nativeWork, worker.representationDeclined)
            }
        }
    }
}

internal class TranscendentalDescent(
    private val worker: TranscendentalWorkerAdapter,
    private val params: TranscendentalTheoryParams,
    private val objective: TranscendentalExpression,
    private val sense: ObjectiveSense,
    private val publication: SourcePublicationObserver,
    private val validate: ((TranscendentalAssignment, ExecutionControl) -> TerminationReason?)? = null,
) : AutoCloseable {
    private val started = TimeSource.Monotonic.markNow()
    private var finishedStats = SolveStats.EMPTY
    private var incumbent: TranscendentalWitness? = null
    private var candidate: Pair<Sample, TranscendentalWitness>? = null
    private var round: ResumableSolve? = null
    private var result: OpenTheoryOptimum? = null
    private var closed = false
    private var decisions = 0L
    private val backtrack = params.strategy.backtrack
    private val lifetime = worker.stop or backtrack.cancellation
    private val decisionObserver = object : SearchBranchAttemptObserver {
        override fun onAttempt(decision: SearchDecision, context: SearchContext) {
            backtrack.branchObserver?.onAttempt(decision, context)
        }

        override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
            decisions++
            backtrack.branchObserver?.onCommit(decision, decisionLevel)
        }
    }

    // A fresh cutoff has a new proof scope. The native worker and caller budgets span all scopes.
    private fun openRound(): ResumableSolve {
        val root = worker.root
        val condition = TranscendentalCondition(root.rational, root.lowerStrict, root.upperStrict,
            TranscendentalObjectiveQuery(objective, sense, incumbent))
        val controls = backtrack.copy(maxDecisions = (backtrack.maxDecisions - decisions).coerceAtLeast(0L),
            maxInstructions = backtrack.maxInstructions?.let { (it - decisions).coerceAtLeast(0L) },
            branchObserver = decisionObserver)
        return worker.completeHandle(condition, controls) { witness ->
            worker.capture(witness).also { candidate = it to witness }
        }
    }

    private val stats: SolveStats get() = finishedStats.mergedWith(round?.stats ?: SolveStats.EMPTY).copy(
        run = RunStats("transcendental-optimize", started.elapsedNow().inWholeMilliseconds, params.timeout()))

    private val work: Long get() = saturatedAdd(worker.nativeWork, decisions)

    fun advance(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): OpenTheoryOptimum? {
        result?.let { return it }
        check(!closed) { "transcendental descent is closed" }
        val stop = lifetime or global
        val slice = TimeSource.Monotonic.markNow()
        val startWork = work
        while (!stop()) {
            val millis = if (sliceMillis == Long.MAX_VALUE) sliceMillis
            else (sliceMillis - slice.elapsedNow().inWholeMilliseconds).coerceAtLeast(0L)
            val nodes = if (sliceNodes < 0L) sliceNodes else (sliceNodes - (work - startWork)).coerceAtLeast(0L)
            if (millis == 0L || nodes == 0L) return null
            val active = try {
                round ?: openRound().also { round = it }
            } catch (interrupted: SearchInitializationCancelled) {
                finishedStats = finishedStats.mergedWith(interrupted.stats)
                break
            }
            val answer = active.runSlice(stop, millis, nodes) ?: return null
            active.close()
            finishedStats = finishedStats.mergedWith(active.stats)
            round = null
            when (answer) {
                is SolveResult.Sat -> accept(answer.assignment, global)?.let { return finish(partial(it)) }
                is SolveResult.Unsat -> return finish(refuted())
                is SolveResult.Unknown -> return finish(partial(if (stop()) stopReason(global) else answer.reason))
            }
        }
        return finish(partial(stopReason(global)))
    }

    private fun accept(sample: Sample, global: ExecutionControl): TerminationReason? {
        val (captured, witness) = requireNotNull(candidate)
        check(captured === sample) { "transcendental witness differs from the completed source sample" }
        candidate = null
        validate?.invoke(TranscendentalAssignment(sample), backtrack.cancellation or global)?.let { return it }
        incumbent = witness
        val value = requireNotNull(witness.objectiveValue)
        val score = value.rational?.let { SourceValue.Rational(it) }
            ?: value.algebraic?.let { SourceValue.Algebraic(it) }
            ?: SourceValue.Symbolic(value)
        publication.accepted(sample, score)
        return null
    }

    private fun refuted(): OpenTheoryOptimum {
        val accepted = publication.latest ?: return OpenTheoryOptimum.Infeasible(stats)
        val assignment = TranscendentalAssignment(accepted.sample)
        val value = minimized(accepted)
        return if (value != null) OpenTheoryOptimum.Optimal(assignment, value, stats)
        else OpenTheoryOptimum.ExactOptimal(assignment, accepted.value, stats)
    }

    private fun minimized(accepted: SourceIncumbentPublication): BigFraction? {
        val value = (accepted.value as? SourceValue.Rational)?.value ?: return null
        return if (sense == ObjectiveSense.MAXIMIZE) value.negated() else value
    }

    private fun partial(reason: TerminationReason): OpenTheoryOptimum.Bounded {
        val accepted = publication.latest
        return OpenTheoryOptimum.Bounded(accepted?.sample?.let(::TranscendentalAssignment),
            accepted?.let(::minimized), reason, stats)
    }

    private fun stopReason(global: ExecutionControl): TerminationReason {
        val reason = worker.reason()
        return when {
            reason != TerminationReason.BudgetExhausted -> reason
            global() -> TerminationReason.Cancelled
            worker.representationDeclined -> TerminationReason.RepresentationDeclined
            else -> reason
        }
    }

    private fun finish(value: OpenTheoryOptimum): OpenTheoryOptimum = value.also { result = it }

    override fun close() {
        if (closed) return
        closed = true
        round?.close()
        round = null
    }
}

private fun TranscendentalProblem.objectiveExpression(spec: QuadraticObjectiveSpec): TranscendentalExpression {
    fun variable(value: QuadraticVariable): TranscendentalExpression = when (value) {
        is QuadraticVariable.Bool -> TranscendentalExpression.Conditional(
            TranscendentalFormula.BooleanVariable(value.id), constant(SemanticRational.ONE),
            constant(SemanticRational.ZERO),
        )
        is QuadraticVariable.Int -> TranscendentalExpression.Variable(SourceRealId(integerCoordinates[value.id.index]))
        is QuadraticVariable.Real -> TranscendentalExpression.Variable(SourceRealId(realCoordinates[value.id.index]))
    }
    val summands = buildList {
        if (spec.constant != SemanticRational.ZERO) add(constant(spec.constant))
        for (term in spec.terms) {
            if (term.coefficient == SemanticRational.ZERO) continue
            val factors = buildList {
                if (term.coefficient != SemanticRational.ONE) add(constant(term.coefficient))
                add(variable(term.first))
                term.second?.let { add(variable(it)) }
            }
            add(factors.singleOrNull() ?: TranscendentalExpression.Product(factors))
        }
    }
    return when (summands.size) {
        0 -> constant(SemanticRational.ZERO)
        1 -> summands.single()
        else -> TranscendentalExpression.Sum(summands)
    }
}

private fun constant(coefficient: SemanticRational) = TranscendentalExpression.Constant(
    PolynomialExpression.Constant.of(coefficient.numerator, coefficient.denominator),
)

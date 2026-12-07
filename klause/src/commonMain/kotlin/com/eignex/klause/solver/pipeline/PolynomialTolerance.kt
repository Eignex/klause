package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.global.Distinct
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialRow
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.ToleranceReading
import com.eignex.klause.solver.validation.acceptsPublished
import com.eignex.klause.solver.validation.capturedSourceSlack
import com.eignex.klause.solver.validation.readsSlack
import com.eignex.klause.solver.validation.slackCoordinates
import com.eignex.klause.solver.validation.toleranceReading
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.saturatedAdd
import kotlin.time.TimeMark
import kotlin.time.TimeSource

// The formula and publication share the source's tolerance scope. A smaller scale gives a subset for witness search.
internal class PolynomialTolerance private constructor(
    private val source: Problem,
    private val policy: SourceTolerance,
    private val scope: RealToleranceScope,
    private val scale: BigFraction,
) {
    private val absolute = capturedSourceSlack(policy, BigFraction.ZERO) * scale
    private val relative = BigFraction.of(policy.relative.numerator, policy.relative.denominator) * scale

    fun widens(factor: Factor): Boolean {
        val reals = factor.variables.reals
        return reals.isNotEmpty() && factor !is Distinct && !scope.isExact(reals[0])
    }

    fun declaration(id: Int, bound: BigFraction): BigFraction =
        if (scope.isExact(id)) BigFraction.ZERO else capturedSourceSlack(policy, bound) * scale

    // A fixed-width residual can keep its existing isolated definition when no coordinate changes operand roles.
    fun substitutions(factor: Factor): IntArray? = if (relative.isZero) factor.slackCoordinates() else null

    fun coordinates(factor: Factor, encoding: PolynomialEncodingContext): PolynomialRealFormula? =
        PolynomialToleranceCoordinates(formula(encoding), encoding).relation(factor)

    // Whether widened [factor] is read as rows, so that [rows] states it.
    fun readsRows(factor: Factor): Boolean = factor.toleranceReading() == ToleranceReading.ROWS

    // A reified predicate keeps its exact false side. An inactive indicator imposes no row. Each row reads the absolute
    // slack on its equilibrated scale in [Problem.toleranceRowScale], built under the encoding's cancellation.
    fun rows(factor: Factor, encoding: PolynomialEncodingContext): PolynomialRealFormula {
        val rowScale = source.toleranceRowScale(encoding.cancellation) ?: throw PolynomialSourceInterrupted()
        fun row(row: LinearRow, position: Int): PolynomialRealFormula {
            ScanMeter(encoding.cancellation).use { scan ->
                if (!scan.visit(row.size.toLong() + 1) || !scan.check()) throw PolynomialSourceInterrupted()
            }
            val exponent = rowScale.exponent(encoding.sourceFactorIndex, position)
            val formula = PolynomialToleranceFormula(absoluteRowSlack(absolute, exponent), relative, encoding)
            return polynomialRow(row, { encoding.integer(SourceIntId(it)) },
                { encoding.real(SourceRealId(it)) }, encoding::conditional, (formula::row).takeIf { row.readsSlack })
        }
        if (factor is LinearIndicator) {
            val inactive = PolynomialRealFormula.Atom(encoding.integer(SourceIntId(factor.indicator)),
                PolynomialRelation.NE, PolynomialRealLowering.constant(
                    BigFraction.ofLong(if (factor.whenOne) 1 else 0)))
            return PolynomialRealFormula.Or(listOf(inactive, row(factor.row, 0)))
        }
        val form = checkNotNull(factor.linearForm)
        val rows = form.rows.mapIndexed { position, row -> row(row, position) }
        return if (form is LinearForm.Disjunction) PolynomialRealFormula.Or(rows) else PolynomialRealFormula.And(rows)
    }

    // `abs(value - exact) <= slack`.
    fun band(value: PolynomialExpression, exact: PolynomialExpression): PolynomialRealFormula {
        val residual = PolynomialRealLowering.sum(listOf(value, PolynomialRealLowering.negate(exact)))
        return PolynomialRealFormula.And(listOf(
            PolynomialRealFormula.Atom(residual, PolynomialRelation.LE, PolynomialRealLowering.constant(absolute)),
            PolynomialRealFormula.Atom(residual, PolynomialRelation.GE,
                PolynomialRealLowering.constant(absolute.negated())),
        ))
    }

    fun acceptsPublished(sample: Sample, control: ExecutionControl, onRejected: ((VarList) -> Unit)?): Boolean =
        scope.acceptsPublished(source, sample, policy, control.withAdmittedCharges(), onRejected)

    fun scaled(scale: BigFraction): PolynomialTolerance = PolynomialTolerance(source, policy, scope, this.scale * scale)

    private fun formula(encoding: PolynomialEncodingContext) = PolynomialToleranceFormula(absolute, relative, encoding)

    companion object {
        fun of(source: Problem, scale: BigFraction = BigFraction.ONE): PolynomialTolerance? {
            val policy = source.semantics.effective.feasibilityTolerance
            if (policy == null || policy.isExact || source.numRealVars == 0) return null
            val scope = RealToleranceScope.of(source)
            return if (scope.readsSlack) PolynomialTolerance(source, policy, scope, scale) else null
        }
    }
}

private val publicationScale = BigFraction.ONE - BigFraction.of(BIG_ONE, bigIntOf(256L))

// This request's source lowered with [tolerance], or null when its widened encoding declines. A widened
// source enters the theory without presolve, whose reductions are exact.
private fun PolynomialTheoryRequest.widened(
    tolerance: PolynomialTolerance,
    native: QuadraticNativeScope,
): PolynomialTheoryRequest? {
    if (native.stopped || native.polynomial.admission?.exhausted == true) return null
    val source = resolvedModel().source
    val projections = preparedPlan.factorProjections ?: return null
    val plan = source.preparePolynomialExecutionPlan(original = preparedPlan.originalSource,
        projections = projections, cancellation = native.polynomial.withAdmittedCharges(), widening = tolerance)
    return if (plan.execution is PreparedExecution.Polynomial) plan.polynomialRequest() else null
}

// Selected encoders and the source verifier debit whole rows before doing their work.
private fun ExecutionControl.withAdmittedCharges(): ExecutionControl {
    val source = admission?.takeIf { it.metered } ?: return this
    val parent = this
    return object : ExecutionControl(parent) {
        private var stopped = false

        override val accounting = WorkMeter { units ->
            var remaining = units
            while (remaining > 0L && !isCancelled()) {
                val grant = source.reserve(minOf(remaining, Int.MAX_VALUE.toLong()).toInt())
                if (grant == null) {
                    stopped = true
                } else {
                    grant.settle(grant.capacity)
                    remaining -= grant.capacity
                }
            }
        }

        override fun isCancelled(): Boolean {
            stopped = stopped || parent() || source.exhausted
            return stopped
        }
    }
}

internal fun PolynomialTheoryParams.remaining(spent: Long): PolynomialTheoryParams =
    copy(maximumWork = maximumWork?.let { (it - spent).coerceAtLeast(0) })

internal fun PolynomialTheoryParams.declineReason(): TerminationReason = when {
    timeout() -> TerminationReason.Timeout
    cancellation() -> TerminationReason.Cancelled
    maximumWork == 0L || cancellation.admission?.exhausted == true -> TerminationReason.BudgetExhausted
    else -> TerminationReason.RepresentationDeclined
}

// Whether an undecided widened run found a witness whose floats acceptance refuses, rather than reaching a limit.
private fun PolynomialTheoryExecution.refusedPublication(): Boolean =
    (result as? OpenTheoryResult.Unknown)?.reason == TerminationReason.Unsupported && resource == null

private fun QuadraticOptimizationExecution.refusedPublication(): Boolean =
    (result as? QuadraticOptimizationResult.Unknown)?.reason == TerminationReason.Unsupported && resource == null

// The share of [this] an exact witness search spends before the widened decision: a quarter of what remains of the
// deadline and of the work allowance, or [EXACT_PROBE_WORK] when neither bounds the invocation. An exact point holds
// every relation, so it is a point of the tolerance model; an exact refutation or optimum decides nothing there.
internal fun PolynomialTheoryParams.exactProbe(): PolynomialTheoryParams {
    val end = timeout.deadline() ?: cancellation.deadline()
    val now = TimeSource.Monotonic.markNow()
    return copy(
        timeout = if (end == null || end <= now) timeout else {
            timeout or ExecutionControl.until(now + (end - now) / EXACT_PROBE_SHARE)
        },
        maximumWork = maximumWork?.let { it / EXACT_PROBE_SHARE } ?: EXACT_PROBE_WORK.takeIf { end == null },
    )
}

private const val EXACT_PROBE_SHARE = 4

// About two seconds of polynomial work, several times what the exact witnesses of small float systems take.
private const val EXACT_PROBE_WORK = 1L shl 22

internal fun PolynomialTheoryRequest.executeWidened(
    tolerance: PolynomialTolerance,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    probe: PolynomialTheoryExecution?,
): PolynomialTheoryExecution {
    if (probe?.result is OpenTheoryResult.Sat) return probe
    var stats = probe?.stats ?: PolynomialTheoryStats()
    var searchStats = SolveStats.EMPTY
    fun concluded(reason: TerminationReason) = PolynomialTheoryExecution(
        OpenTheoryResult.Unknown(reason, searchStats), stats,
    ).withSourceSemantics(preparedPlan.sourceSemantics)
    fun retain(execution: PolynomialTheoryExecution): PolynomialTheoryExecution {
        stats = stats.plus(execution.stats)
        searchStats = execution.result.stats
        return execution.copy(stats = stats).withSourceSemantics(preparedPlan.sourceSemantics)
    }
    fun lower(widening: PolynomialTolerance): PolynomialTheoryRequest? {
        val native = QuadraticNativeScope(params.remaining(stats.workSpent), concurrent = false)
        val lowered = widened(widening, native)
        stats = stats.plus(native.polynomialStats)
        return lowered
    }
    val stop = params.timeout.includingStop(params.cancellation)
    val full = lower(tolerance) ?: return concluded(params.remaining(stats.workSpent).declineReason())
    val publication = PolynomialPublicationAttempt(tolerance, integerColumns = full.resolvedModel().integerColumns)
    val first = retain(executePolynomial(full, params.remaining(stats.workSpent), engine, cores, publication))
    if (!first.refusedPublication()) return first

    val exclusion = publication.exclusion
    val shrunken = lower(tolerance.scaled(publicationScale))
    if (shrunken != null) {
        val available = params.remaining(stats.workSpent)
        val followUp = if (exclusion == null) available else available.exactProbe()
        val result = retain(OpenTheoryPipeline.execute(shrunken, followUp, engine, cores))
        if (result.result is OpenTheoryResult.Sat) return result
        if (exclusion == null && result.result is OpenTheoryResult.Unknown && !result.refusedPublication()) {
            return result
        }
    }
    val available = params.remaining(stats.workSpent)
    return if (exclusion == null || stop()) concluded(available.declineReason())
    else retain(full.recoverPublication(exclusion, available, engine, cores).attempt)
}

internal fun PolynomialTheoryRequest.optimizeWidened(
    tolerance: PolynomialTolerance,
    objective: LinearObjective,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    sense: ObjectiveSense,
    cores: Int,
    onAccepted: ((QuadraticIncumbentPublication) -> Unit)?,
    probe: ((QuadraticIncumbentPublication) -> Unit) -> QuadraticOptimizationExecution?,
): QuadraticOptimizationExecution {
    val spec = objective.toQuadraticObjectiveSpec()
    val search = WidenedOptimization(this, spec, params, sense, onAccepted)
    val stop = search.stop
    probe(search::observe)?.let(search::record)
    val full = search.prepare(tolerance) ?: return search.concluded()
    val publication = PolynomialPublicationAttempt(tolerance, integerColumns = full.resolvedModel().integerColumns)
    val first = optimizeQuadratic(full.affineOperation(objective, sense), spec, search.remaining, engine, sense,
        cores, search::observe, publication)
    search.record(first)
    when (val result = first.result) {
        is QuadraticOptimizationResult.Unknown -> {
            search.bound = result.bound
            if (!first.refusedPublication()) return search.concluded(result.reason)
        }
        is QuadraticOptimizationResult.BestFound -> {
            search.bound = result.bound
            return search.concluded(result.reason)
        }
        is QuadraticOptimizationResult.Infeasible -> {
            return if (search.incumbent == null) search.settled(first) else search.concluded()
        }
        else -> return search.settled(first)
    }

    val exclusion = publication.exclusion
    val shrunken = search.prepare(tolerance.scaled(publicationScale))
    if (shrunken != null) {
        val followUp = if (exclusion == null) search.remaining else search.remaining.exactProbe()
        val second = OpenTheoryPipeline.optimize(shrunken, objective, followUp, engine, sense, cores, search::observe)
        search.record(second)
        when (val result = second.result) {
            // An unbounded ray of a subset also supplies a ray of its superset.
            is QuadraticOptimizationResult.Unbounded -> return search.settled(second)
            is QuadraticOptimizationResult.Unknown -> if (exclusion == null && !second.refusedPublication()) {
                return search.concluded(result.reason)
            }
            is QuadraticOptimizationResult.BestFound -> if (exclusion == null) return search.concluded(result.reason)
            else -> Unit
        }
    }
    if (stop()) return search.concluded()
    if (search.incumbent == null && exclusion != null) {
        val recovery = full.recoverPublication(exclusion, search.remaining, engine, cores)
        search.recordRecovery(recovery.attempt)
        val sample = recovery.accepted
            ?: return search.concluded((recovery.attempt.result as OpenTheoryResult.Unknown).reason)
        if (!search.acceptRecovered(sample)) return search.concluded()
    }
    val restored = search.incumbent?.let { incumbent ->
        when (val result = publication.unpublishedOptimum) {
            is QuadraticOptimizationResult.Unbounded -> result.copy(incumbent = incumbent, evidence = null)
            is QuadraticOptimizationResult.UnattainedLimit -> result.copy(incumbent = incumbent, evidence = null)
            is QuadraticOptimizationResult.Optimal -> if (result.bound.value.rational == incumbent.value.rational) {
                result.copy(incumbent = incumbent, evidence = null)
            } else null
            else -> null
        }
    }
    return if (restored == null || stop()) search.concluded() else search.settled(first.copy(result = restored))
}

private class WidenedOptimization(
    private val request: PolynomialTheoryRequest,
    private val objective: QuadraticObjectiveSpec,
    private val params: PolynomialTheoryParams,
    private val sense: ObjectiveSense,
    private val onAccepted: ((QuadraticIncumbentPublication) -> Unit)?,
) {
    private var work = 0L
    private var numericalWork = 0L
    private var polynomialStats = PolynomialTheoryStats()
    private var last: QuadraticOptimizationExecution? = null
    private var published: QuadraticIncumbentPublication? = null
    var bound: QuadraticObjectiveBound? = null
    val incumbent: QuadraticIncumbent? get() = published?.incumbent
    val remaining: PolynomialTheoryParams get() = params.remaining(work)
    val stop = params.timeout.includingStop(params.cancellation)

    fun prepare(tolerance: PolynomialTolerance): PolynomialTheoryRequest? {
        val native = QuadraticNativeScope(remaining, concurrent = false)
        val widened = request.widened(tolerance, native)
        charge(native)
        return widened
    }

    fun observe(accepted: QuadraticIncumbentPublication) {
        if (stop()) return
        val value = requireNotNull(accepted.incumbent.value.rational)
        val current = incumbent?.value?.rational
        val improves = current == null || if (sense == ObjectiveSense.MINIMIZE) value < current else value > current
        if (!improves) return
        val update = accepted.copy(version = (published?.version ?: 0) + 1)
        published = update
        onAccepted?.invoke(update)
    }

    fun record(execution: QuadraticOptimizationExecution) {
        last = execution
        work = saturatedAdd(work, execution.nativeWork)
        numericalWork = saturatedAdd(numericalWork, execution.numericalWork)
        polynomialStats = polynomialStats.plus(execution.polynomialStats)
    }

    fun recordRecovery(execution: PolynomialTheoryExecution) {
        work = saturatedAdd(work, execution.stats.workSpent)
        polynomialStats = polynomialStats.plus(execution.stats)
        last = last?.let {
            it.copy(result = it.result.withPortfolioStats(execution.result.stats), resource = execution.resource)
        }
    }

    fun acceptRecovered(sample: Sample): Boolean {
        val native = QuadraticNativeScope(remaining, concurrent = false)
        val point = objective.publishedIncumbent(sample, native.polynomial)
        charge(native)
        if (point == null || stop()) return false
        observe(QuadraticIncumbentPublication(0, point))
        return incumbent != null
    }

    fun concluded(reason: TerminationReason = remaining.declineReason()): QuadraticOptimizationExecution {
        val stats = last?.result?.stats ?: SolveStats.EMPTY
        val point = incumbent
        val result = if (point == null) {
            QuadraticOptimizationResult.Unknown(bound, reason, sense, stats)
        } else {
            val retained = bound?.takeUnless { authority(it, point) == PolynomialPublicationAuthority.NONE }
            val stopped = remaining.declineReason()
            QuadraticOptimizationResult.BestFound(point, retained,
                if (stopped == TerminationReason.RepresentationDeclined) reason else stopped, sense, stats)
        }
        return summarize(result, last?.resource)
    }

    fun settled(execution: QuadraticOptimizationExecution): QuadraticOptimizationExecution {
        val result = execution.result
        val withPoint = result as? QuadraticOptimizationResult.WithIncumbent
        withPoint?.incumbent?.let {
            observe(QuadraticIncumbentPublication(0, it))
        }
        val point = incumbent
        val terminalBound = withPoint?.publicationBound()
        if (terminalBound != null && point != null) {
            val checked = authority(terminalBound, point, result is QuadraticOptimizationResult.Optimal)
            return summarize(withPoint.withPublicationAuthority(point, checked, remaining.declineReason()),
                execution.resource)
        }
        return summarize(result, execution.resource)
    }

    private fun authority(
        known: QuadraticObjectiveBound,
        point: QuadraticIncumbent,
        checkGap: Boolean = false,
    ): PolynomialPublicationAuthority {
        val available = remaining
        val native = QuadraticNativeScope(available, concurrent = false)
        val gap = if (checkGap) request.publicationGap() else null
        return objective.publicationAuthority(known, point, sense, available, native.polynomial, gap)
            .also { charge(native) }
    }

    private fun charge(native: QuadraticNativeScope) {
        work = saturatedAdd(work, native.work)
        polynomialStats = polynomialStats.plus(native.polynomialStats)
    }

    private fun summarize(result: QuadraticOptimizationResult, resource: PolynomialTheoryResource?) =
        QuadraticOptimizationExecution(result, polynomialStats, numericalWork, work, resource,
            request.preparedPlan.sourceSemantics)
            .also { it.retainPublication(published) }
}

private fun SolveStats.since(started: TimeMark): SolveStats =
    copy(run = run.copy(wallMs = started.elapsedNow().inWholeMilliseconds))

// This decision with its wall time spanning everything since [started]: presolve, the exact witness search and every
// band run, of which the result's own statistics cover only the last.
internal fun PolynomialTheoryExecution.since(started: TimeMark): PolynomialTheoryExecution = copy(
    result = when (val decided = result) {
        is OpenTheoryResult.Sat -> decided.copy(stats = decided.stats.since(started))
        is OpenTheoryResult.Unsat -> decided.copy(stats = decided.stats.since(started))
        is OpenTheoryResult.Unknown -> decided.copy(stats = decided.stats.since(started))
    },
)

internal fun QuadraticOptimizationExecution.since(started: TimeMark): QuadraticOptimizationExecution =
    copy(result = result.withPortfolioStats(result.stats.since(started))).also {
        it.retainPublication(acceptedIncumbent)
    }

internal fun PolynomialTheoryStats.plus(other: PolynomialTheoryStats): PolynomialTheoryStats = copy(
    projectedPolynomials = saturatedAdd(projectedPolynomials, other.projectedPolynomials),
    liftedCells = saturatedAdd(liftedCells, other.liftedCells),
    workSpent = saturatedAdd(workSpent, other.workSpent),
)

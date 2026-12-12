package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.NumericalEnvelopeInterval
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.solver.search.completedSearchSample
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.readsRealSlack
import com.eignex.klause.theory.qfnia.IntegerWindow
import com.eignex.klause.theory.qfnia.checkNonlinearSource
import com.eignex.klause.theory.qfnia.integerBounds
import com.eignex.klause.theory.qfnia.integerCandidateTuples
import com.eignex.klause.theory.qfnia.sourceIntegerHints
import com.eignex.klause.theory.qfnra.NumericalPolynomialCompletion
import com.eignex.klause.theory.qfnra.NumericalPolynomialSearch
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialTheoryService
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal fun executeNumericalNonlinearInteger(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
): PolynomialTheoryExecution {
    val polynomial = params.polynomial
    val backtrack = polynomial.strategy.backtrack.withAssumptions(polynomial.strategy.assumptions)
    val budget = params.nodeBudget ?: backtrack.nodeBudget ?: polynomial.strategy.localSearch.nodeBudget
    val scope = QuadraticNativeScope(polynomial, concurrent = false)
    val stop = scope.numerical or backtrack.cancellation
    val limit = minOf(params.maximumCandidates, backtrack.maxDecisions, backtrack.maxInstructions ?: Long.MAX_VALUE)
    val work = FiniteNonlinearIntegerWork(limit, budget)
    val source = projection.model
    val owner = projection.finiteOwnership ?: ComponentPlan(
        source, Array(source.numIntVars) { IntVariableOwner.THEORY },
        Array(source.numFactors) { FactorOwner.THEORY }, ProblemPipeline.UNSUPPORTED_OPEN,
        factorProjections = projection.projections,
    )
    val cp = owner.cpProjection(source, emptyMap(), stop)
    if (cp == null || stop() || work.remaining == 0L) {
        return PolynomialTheoryExecution(OpenTheoryResult.Unknown(
            if (stop()) scope.reason() else TerminationReason.BudgetExhausted, SolveStats.EMPTY,
        ), scope.polynomialStats)
    }
    if (backtrack.assumptions.hasOpenIntegerRestrictions(cp)) {
        return PolynomialTheoryExecution(OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY),
            scope.polynomialStats)
    }
    val fixed = buildMap {
        backtrack.assumptions.forEachInt { id, value ->
            if (cp.cpId(id) < 0) put(id, BigFraction.ofLong(value))
        }
    }
    val sink = LpStatsSink(LpRoute.STANDALONE)
    val component = NumericalNonlinearIntegerComponent(projection, cp, fixed, polynomial, scope, stop, work, sink)
    val solved = BacktrackSolver(cp.problem, LpSolveContext.finite(numerical = true)).solve(backtrack.copy(
        assumptions = backtrack.assumptions.forFiniteNonlinearPeer(cp),
        cancellation = stop,
        nodeBudget = budget,
        clauseExchange = null,
        cutExchange = null,
        globalVarBoundSink = null,
        globalVarLowerSupplier = null,
        globalVarUpperSupplier = null,
        globalVarImportSink = null,
        pooledIncumbents = null,
        componentFactory = { listOf(component) },
    ))
    val deferredWitness = if (solved is SolveResult.Unknown && !stop()) component.completeDeferred() else null
    val stats = solved.stats.copy(lp = solved.stats.lp.mergedWith(sink.snapshot()))
    val result = when {
        solved is SolveResult.Sat && !stop() ->
            OpenTheoryResult.Sat(OpenTheoryAssignment.Sampled(solved.assignment), stats)
        deferredWitness != null && !stop() -> OpenTheoryResult.Sat(OpenTheoryAssignment.Sampled(deferredWitness), stats)
        solved is SolveResult.Unsat && !stop() && projection.refutesNumerically -> OpenTheoryResult.Unsat(stats)
        else -> OpenTheoryResult.Unknown(when {
            polynomial.timeout() || stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
            polynomial.cancellation() || backtrack.cancellation() -> TerminationReason.Cancelled
            scope.resource != null -> TerminationReason.RepresentationDeclined
            scope.stopped -> scope.reason()
            stop() -> TerminationReason.Cancelled
            work.remaining == 0L -> TerminationReason.BudgetExhausted
            solved is SolveResult.Unknown -> solved.reason
            else -> TerminationReason.RepresentationDeclined
        }, stats)
    }
    return PolynomialTheoryExecution(result, PolynomialTheoryStats(workSpent = scope.work), scope.resource,
        nativeWorkScope = "numerical-nonlinear-integer")
}

private fun Assumptions.hasOpenIntegerRestrictions(cp: CpProblemProjection): Boolean =
    with(deductions) {
        intMinKeys.any { cp.cpId(it) < 0 } || intMaxKeys.any { cp.cpId(it) < 0 } ||
            intHoleVarIds.any { cp.cpId(it) < 0 } || intSetKeys.any { cp.cpId(it) < 0 }
    }

private val FactorPolynomialProjection.refutesNumerically: Boolean
    get() = refutesSource && !original.readsRealSlack()

private class NumericalNonlinearIntegerComponent(
    private val projection: FactorPolynomialProjection,
    private val cp: CpProblemProjection,
    private val fixed: Map<Int, BigFraction>,
    private val params: PolynomialTheoryParams,
    private val scope: QuadraticNativeScope,
    private val stop: ExecutionControl,
    private val work: FiniteNonlinearIntegerWork,
    private val sink: LpStatsSink,
) : SearchComponent {
    private val source = projection.formula
    private val realAcceptance = projection.discreteWitnessFormula?.let { RealToleranceScope.of(projection.original) }
    private val deferred = LinkedHashMap<Pins, Leaf>()
    private var witness: Sample? = null

    private class Leaf(val attempts: Iterator<ComponentCheck>, val arithmetic: PolynomialArithmetic)
    private data class Pins(val integers: Map<Int, BigFraction>, val booleans: List<Boolean>)

    override fun retract(decisionLevel: Int) {
        witness = null
    }

    override fun check(context: SearchContext): ComponentCheck {
        witness = null
        if (context.cancelled() || !context.consumeCheck() || work.remaining == 0L) return ComponentCheck.Indeterminate
        val pins = fixed.toMutableMap()
        for (local in 0 until cp.problem.numIntVars) {
            stop.charge(1L)
            pins[cp.sourceId(local)] = BigFraction.ofLong(requireNotNull(context.intLowerBound(local)))
        }
        val bools = BooleanArray(source.boolCount) { requireNotNull(context.boolValue(it)) }
        val key = Pins(pins, bools.toList())
        val leaf = deferred.remove(key) ?: run {
            val arithmetic = PolynomialArithmetic(scope.polynomial or stop,
                PolynomialLimits(params.maximumDenseCoefficients, params.maximumMatrixCells))
            Leaf(attempts(pins, bools, arithmetic).iterator(), arithmetic)
        }
        // A finite peer can surface another branch before an unbounded tuple enumeration spends the call.
        val grant = if (projection.finiteOwnership == null && bools.isEmpty()) Long.MAX_VALUE else PEER_QUANTUM
        val result = advance(leaf, grant)
        if (result != ComponentCheck.Paused) return result
        deferred[key] = leaf
        return ComponentCheck.Indeterminate
    }

    fun completeDeferred(): Sample? {
        while (deferred.isNotEmpty() && !stop() && work.remaining > 0) {
            val (key, leaf) = deferred.entries.first()
            deferred.remove(key)
            when (advance(leaf, PEER_QUANTUM)) {
                ComponentCheck.Feasible -> return witness
                ComponentCheck.Paused -> deferred[key] = leaf
                else -> Unit
            }
        }
        return null
    }

    private fun advance(leaf: Leaf, grant: Long): ComponentCheck {
        val initial = work.remaining
        return try {
            while (!stop() && work.remaining > 0 && initial - work.remaining < grant && leaf.attempts.hasNext()) {
                val result = leaf.attempts.next()
                if (result != ComponentCheck.Paused) return result
            }
            if (stop() || work.remaining == 0L) ComponentCheck.Indeterminate else ComponentCheck.Paused
        } catch (_: PolynomialInterrupted) {
            ComponentCheck.Indeterminate
        } catch (failure: PolynomialResourceLimit) {
            scope.decline(failure.resource)
            ComponentCheck.Indeterminate
        } finally {
            leaf.arithmetic.execution.flush()
        }
    }

    private fun attempts(
        pins: Map<Int, BigFraction>,
        bools: BooleanArray,
        arithmetic: PolynomialArithmetic,
    ): Sequence<ComponentCheck> = sequence {
        val active = stop
        val boolMap = bools.indices.associateWith { bools[it] }
        val condition = source.integerBounds(PolynomialCondition(boolMap, pins, pins), arithmetic)
        val windows = source.integerCoordinates.map { column ->
            IntegerWindow(
                condition.lower[column]?.ceilInteger(),
                condition.upper[column]?.let { -it.negated().ceilInteger() },
            )
        }
        if (windows.any { it.empty() }) {
            yield(ComponentCheck.Infeasible())
            return@sequence
        }
        val open = windows.indices.filter { !windows[it].fixed() }
        val boxes = List(source.numericCount) { column -> interval(column, windows) }
        val algebraic = AlgebraicArithmetic(arithmetic)
        fun checkPoint(integers: List<BigInt>, point: DoubleArray?): Boolean {
            val values = List(source.numericCount) { column ->
                arithmetic.step()
                if (column < integers.size) algebraic.rational(BigFraction.of(integers[column], BIG_ONE))
                else algebraic.rational(BigFraction.ofDouble(requireNotNull(point)[column]) ?: return false)
            }
            val formula = projection.discreteWitnessFormula ?: source.formula
            if (!checkNonlinearSource(formula, QfNraAssignment(bools, values), arithmetic) || active()) return false
            val longs = if (integers.all { it.fitsLong() }) LongArray(integers.size) { integers[it].toLongExact() }
            else LongArray(0)
            val candidate = Sample(bools, longs, DoubleArray(source.realCoordinates.size) { id ->
                requireNotNull(point)[source.realCoordinates[id]]
            }, exactInts = integers)
            if (realAcceptance != null && realAcceptance.verify(projection.original, candidate,
                    requireNotNull(source.semantics.effective.feasibilityTolerance), active,
                    integerRows = false) !is Verification.Accepted
            ) return false
            witness = candidate
            return true
        }
        val spatial = NumericalPolynomialSearch(
            PolynomialTheoryService(source.formula, source.boolCount, source.numericCount),
            arithmetic,
            active,
            sink.certificationObserver(LpRoute.STANDALONE),
            enterNode = { enter(active) },
            remainingWork = { params.maximumWork?.let { (it - scope.work).coerceAtLeast(0L) } },
        )
        yieldAll(search(windows, open, boxes, boolMap, arithmetic, spatial, active, ::checkPoint))
    }

    private fun search(
        windows: List<IntegerWindow>,
        open: List<Int>,
        boxes: List<NumericalEnvelopeInterval>,
        bools: Map<Int, Boolean>,
        arithmetic: PolynomialArithmetic,
        spatial: NumericalPolynomialSearch,
        active: ExecutionControl,
        check: (List<BigInt>, DoubleArray?) -> Boolean,
    ): Sequence<ComponentCheck> = sequence {
        val hints = sourceIntegerHints(source.formula, arithmetic)
        for (integers in integerCandidateTuples(windows, open, hints, arithmetic)) {
            if (!enter(active)) break
            if (source.numericCount == integers.size) {
                if (check(integers, null)) {
                    yield(ComponentCheck.Feasible)
                    return@sequence
                }
                yield(ComponentCheck.Paused)
                continue
            }
            val pinned = boxes.toMutableList()
            var representable = true
            for ((column, integer) in integers.withIndex()) {
                arithmetic.step()
                val value = BigFraction.of(integer, BIG_ONE)
                val projected = value.toDouble()
                if (BigFraction.ofDouble(projected) != value) {
                    representable = false
                    break
                }
                pinned[column] = NumericalEnvelopeInterval(projected, projected)
            }
            if (representable) {
                val result = spatial.search(
                    bools, pinned, DoubleArray(0), 0.0, { check(integers, it) }, { false }, { 0.0 },
                )
                if (result == NumericalPolynomialCompletion.WITNESS) {
                    yield(ComponentCheck.Feasible)
                    return@sequence
                }
                if (
                    result == NumericalPolynomialCompletion.EXHAUSTED && open.isEmpty() && projection.refutesNumerically
                ) {
                    yield(ComponentCheck.Infeasible())
                    return@sequence
                }
            }
            yield(ComponentCheck.Paused)
        }
        yield(if (!active() && work.remaining > 0L && source.numericCount == windows.size &&
            windows.all { it.bounded() } && projection.refutesNumerically
        ) ComponentCheck.Infeasible() else ComponentCheck.Indeterminate)
    }

    private fun interval(column: Int, windows: List<IntegerWindow>): NumericalEnvelopeInterval {
        if (column in windows.indices) return NumericalEnvelopeInterval()
        val real = projection.model
        val id = column - windows.size
        return if (id < real.numRealVars) NumericalEnvelopeInterval(real.realLower[id], real.realUpper[id])
        else NumericalEnvelopeInterval()
    }

    private fun enter(active: ExecutionControl): Boolean {
        if (active() || work.remaining == 0L) return false
        work.spend(1L)
        return true
    }

    override fun contributeModel(model: SearchModel, context: SearchContext) {
        model.contribute(completedSearchSample, requireNotNull(witness))
    }
}

private const val PEER_QUANTUM = 8L

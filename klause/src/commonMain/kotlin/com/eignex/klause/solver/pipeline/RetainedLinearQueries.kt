package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.HeuristicBooleanBranching
import com.eignex.klause.solver.search.SearchBoolValue
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchRestart
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchRunObserver
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.SearchStopCause
import com.eignex.klause.solver.search.SearchTheoryDecision
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.Vsids
import com.eignex.klause.theory.qflra.ExactLiraSearchComponent
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.coroutines.cancellation.CancellationException

internal class RetainedLinearQueries(
    private val model: Problem,
    private val params: TheoryParams,
    private val objective: LinearObjective?,
    private val hints: (ExecutionControl, OpenTheorySolveState) -> SearchCandidateHints = { _, _ ->
        SearchCandidateHints.None
    },
    private val sourceOpeningStage: () -> String = { "Session" },
    private val open: (ExecutionControl, OpenTheorySolveState) -> PlannedSearch?,
) : ExactNeighborhoodCompletion, AutoCloseable {
    private val state = OpenTheorySolveState(params)
    private val scope = ConditionedQueryScope(params.timeout.withAccounting(params.cancellation) or params.cancellation)
    private var planned: PlannedSearch? = null
    private var sourceRefuted = false
    private var sourceDeclined = false
    private var checking = false
    private var closed = false
    private var borrowedStages: MutableMap<String, Long>? = null
    private val marker = object : SearchTheoryDecision {}
    val work: Long get() = state.work.spent
    val stats: SolveStats get() {
        val smt = state.smt.snapshot()
        val stages = borrowedStages?.let { smt.completeSearchStages.orEmpty() + it }
        return SolveStats(openTheory = state.work.snapshot(),
            smt = if (stages == null) smt else smt.copy(completeSearchStages = stages),
            openTheoryClauses = planned?.session?.learnedClauseStats() ?: state.clauses, openHints = state.hints,
            search = state.progress(planned?.session))
    }
    val declined: Boolean get() = sourceDeclined
    val exhausted: Boolean get() = sourceDeclined || !state.work.hasAllowance() ||
        state.work.acceptedChecks >= params.maxLeaves

    fun checkPoint(sample: Sample, cancellation: ExecutionControl): Verification<Sample, Unit> {
        check(!closed && !checking) { "point checking requires an idle query owner" }
        if (cancellation()) return Verification.Indeterminate("source point checking cancelled")
        if (sample.numBoolVars != model.numBoolVars || sample.numIntVars != model.numIntVars ||
            sample.numRealVars != model.numRealVars
        ) return Verification.Rejected("assignment does not cover the source coordinates")
        val reals = sample.exactReals.orEmpty()
        if (reals.size != model.numRealVars) {
            return Verification.Indeterminate("linear point checking requires rational real coordinates")
        }
        val bools = LinkedHashMap<Int, Boolean>()
        val coordinates = LinkedHashMap<Int, BigFraction>()
        for (id in 0 until model.numBoolVars) {
            cancellation.charge(1)
            if (cancellation()) return Verification.Indeterminate("source point checking cancelled")
            bools[id] = sample.boolValue(id)
        }
        for (id in 0 until model.numIntVars) {
            cancellation.charge(1)
            if (cancellation()) return Verification.Indeterminate("source point checking cancelled")
            coordinates[id] = BigFraction.of(sample.exactIntValue(id), BIG_ONE)
        }
        for (id in reals.indices) {
            cancellation.charge(1)
            if (cancellation()) return Verification.Indeterminate("source point checking cancelled")
            coordinates[model.numIntVars + id] = reals[id]
        }
        return when (check(ExactNeighborhoodCondition(bools, coordinates, coordinates), cancellation)) {
            is ExactNeighborhoodResult.Witness -> Verification.Accepted(Candidate(sample, Unit))
            ExactNeighborhoodResult.Refuted -> Verification.Rejected("captured source relations refute the point")
            ExactNeighborhoodResult.Undecided, ExactNeighborhoodResult.Paused ->
                Verification.Indeterminate("captured source point check undecided")
        }
    }

    fun <T> withCondition(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl, action: () -> T): T {
        check(!closed) { "conditioned query owner is closed" }
        validate(condition)
        return scope.withCondition(condition, cancellation) { action() }
    }

    fun prepareBooleanCenter(cancellation: ExecutionControl): Boolean {
        check(!closed) { "conditioned query owner is closed" }
        check(!checking) { "a worker may execute one conditioned query at a time" }
        val empty = ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())
        return scope.withCondition(empty, cancellation) {
            if (scope.stop() || exhausted) return@withCondition false
            checking = true
            try {
                val search = prepared()
                (search != null || sourceRefuted) && !scope.stop() && !exhausted
            } catch (_: CancellationException) {
                false
            } finally {
                checking = false
            }
        }
    }

    fun rootBooleanValue(variable: Int): Boolean? {
        check(!closed && !checking) { "root values require an idle conditioned query owner" }
        val session = planned?.session ?: return null
        check(session.decisionLevel == 0) { "a generated center may only read the source root" }
        return session.boolValue(variable)
    }

    override fun check(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl): ExactNeighborhoodResult =
        check(condition, cancellation, null)

    fun check(
        condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl,
        onConditioned: (() -> Unit)?,
    ): ExactNeighborhoodResult {
        check(!closed) { "conditioned query owner is closed" }
        check(!checking) { "a worker may execute one conditioned query at a time" }
        validate(condition)
        return scope.withCondition(condition, cancellation) { conditions ->
            checking = true
            try {
                decide(conditions, onConditioned)
            } catch (_: CancellationException) {
                ExactNeighborhoodResult.Undecided
            } finally {
                checking = false
            }
        }
    }

    private fun decide(
        conditions: List<ExactNeighborhoodCondition>,
        onConditioned: (() -> Unit)?,
    ): ExactNeighborhoodResult {
        fun observe(stage: String) {
            if (onConditioned == null) return
            val stages = borrowedStages ?: mutableMapOf<String, Long>().also { borrowedStages = it }
            val key = "openNeighborhoodBorrowed$stage"
            stages[key] = (stages[key] ?: 0L) + 1L
        }
        observe("Attempted")
        if (scope.stop() || exhausted) {
            observe("StoppedBeforeSource")
            return ExactNeighborhoodResult.Undecided
        }
        if (sourceRefuted) return ExactNeighborhoodResult.Refuted
        val search = prepared(forCondition = onConditioned != null) ?: run {
            if (onConditioned != null) observe("StoppedAt${sourceOpeningStage()}")
            return if (sourceRefuted) ExactNeighborhoodResult.Refuted else ExactNeighborhoodResult.Undecided
        }
        observe("SourceReady")
        val session = search.session
        if (model.numIntVars + model.numRealVars == 0 && !session.consumeCheck()) {
            return ExactNeighborhoodResult.Undecided
        }
        if (onConditioned != null) {
            session.allowConditionNames(conditions.sumOf { it.lower.size.toLong() + it.upper.size })
        }
        val enclosingLevel = session.decisionLevel
        var replaceFullSession = false
        return try {
            val asserted = if (onConditioned == null) {
                applyConditions(session, conditions) {}
            } else {
                session.deferPropagation {
                    applyConditions(session, conditions, privateScope = true) { observe("BoundaryOpened") }
                }
            }
            if (asserted !is ComponentResult.Consistent) {
                replaceFullSession = onConditioned != null && asserted == ComponentResult.Indeterminate &&
                    session.conditionNamesFull
                if (replaceFullSession) observe("ConditionNamesFull")
                return asserted.result()
            }
            if (onConditioned != null) {
                observe("ConditionAsserted")
                val theory = search.theory as? ExactLiraSearchComponent
                if (theory != null && model.numRealVars > 0) {
                    val batched = session.dispatchConditionBounds(theory) { theory.assertConditionBounds(it, session) }
                    if (batched != null) {
                        if (batched !is ComponentResult.Consistent) return batched.result()
                        observe("BoundBatchApplied")
                    }
                }
                val propagated = session.propagate()
                if (!scope.stop() && propagated !is ComponentResult.Indeterminate) {
                    observe("ConditionApplied")
                    onConditioned()
                }
                if (propagated !is ComponentResult.Consistent) return propagated.result()
            }
            val cutoff = conditions.mapNotNull { it.cutoff }
                .reduceOrNull { left, right -> if (left <= right) left else right }
            val policy = cutoffPolicy(session, cutoff)
            val branching = when (params.openBranching) {
                OpenBranching.SourceOrder, OpenBranching.Automatic -> BooleanBranching.SourceOrder(model.numBoolVars)
                OpenBranching.Activity -> HeuristicBooleanBranching(Vsids(), model.numBoolVars)
            }
            val run = session.openConditionedRun(model.numBoolVars,
                SearchSolveParams(maxDecisions = state.remainingDecisions().coerceAtLeast(0),
                    restart = params.sharedRestart?.let(SearchRestart::Every) ?: SearchRestart.Never),
                decisionBudget = state.decisionBudget,
                nodePolicy = policy, booleanBranching = branching,
                candidateHints = observedCandidateHints(hints(scope.stop, state), search.candidateHints,
                    state.smt.hintUsage),
                observer = branching as? SearchRunObserver ?: SearchRunObserver.None)
            when (val event = run.next()) {
                is SearchRunEvent.Satisfied -> {
                    val sample = event.model.sample()
                    if (conditions.all { matches(it, sample) }) ExactNeighborhoodResult.Witness(sample)
                    else ExactNeighborhoodResult.Undecided
                }
                SearchRunEvent.Exhausted -> ExactNeighborhoodResult.Refuted
                SearchRunEvent.Paused, is SearchRunEvent.Indeterminate -> ExactNeighborhoodResult.Undecided
            }
        } finally {
            session.popTo(enclosingLevel)
            if (replaceFullSession) {
                planned = null
                search.close()
            }
        }
    }

    @Suppress("TooGenericExceptionCaught") // Invocation cleanup preserves an arbitrary primary failure.
    private fun prepared(forCondition: Boolean = false): PlannedSearch? {
        planned?.let { return it }
        // Preparing the same source repeats its decline, so only a stop leaves the source reopenable.
        val created = open(scope.stop, state) ?: run {
            sourceDeclined = !scope.stop()
            return null
        }
        var retained = false
        var failure: Throwable? = null
        try {
            val session = created.session
            session.bindOpenTheoryWork(state.work)
            val initialized = if (forCondition) session.initializeForCondition() else session.initialize()
            when (initialized) {
                ComponentResult.Consistent -> if (!scope.stop()) {
                    planned = created
                    retained = true
                    return created
                }
                is ComponentResult.Conflict -> sourceRefuted = true
                // A root representation decline belongs to the source, so a later query would decline the same way.
                ComponentResult.Indeterminate -> sourceDeclined = !scope.stop() &&
                    created.session.executionControls.stopCause == SearchStopCause.RepresentationDecline
            }
            return null
        } catch (primary: Throwable) {
            failure = primary
            throw primary
        } finally {
            if (!retained) created.closeAfter(failure)
        }
    }

    private fun applyConditions(
        session: SearchSession,
        conditions: List<ExactNeighborhoodCondition>,
        privateScope: Boolean = false,
        onBoundaryOpened: () -> Unit,
    ): ComponentResult {
        val boundary = session.push(SearchDecision.Theory(marker))
        if (boundary !is ComponentResult.Consistent) return boundary
        onBoundaryOpened()
        for (condition in conditions) {
            val applied = apply(session, condition, privateScope)
            if (applied !is ComponentResult.Consistent) return applied
        }
        return ComponentResult.Consistent
    }

    private fun apply(
        session: SearchSession,
        condition: ExactNeighborhoodCondition,
        privateScope: Boolean,
    ): ComponentResult {
        for ((id, value) in condition.bools) {
            if (scope.stop() || exhausted) return ComponentResult.Indeterminate
            val literal = Lit.make(id, value)
            val result = if (privateScope) session.assertConditionLiteral(literal)
            else session.push(SearchDecision.Bool(literal))
            if (result !is ComponentResult.Consistent) return result
        }
        for ((upper, bounds) in listOf(false to condition.lower, true to condition.upper)) {
            for ((coordinate, threshold) in bounds) {
                if (scope.stop() || exhausted) return ComponentResult.Indeterminate
                val term = SourceBoundTerm(if (coordinate < model.numIntVars) SearchIntValue(coordinate)
                else SearchRealValue(coordinate - model.numIntVars), BigFraction.ONE)
                val result = assertBound(session, listOf(term), threshold, upper, privateScope = privateScope)
                if (result !is ComponentResult.Consistent) return result
            }
        }
        return ComponentResult.Consistent
    }

    private fun assertBound(
        session: SearchSession,
        terms: List<SourceBoundTerm>,
        threshold: BigFraction,
        upper: Boolean,
        strict: Boolean = false,
        privateScope: Boolean = false,
    ): ComponentResult {
        val atom = SourceBoundAtom.rationalSplit(session, terms, threshold, strict = if (upper) strict else !strict)
            ?: return ComponentResult.Indeterminate
        val bound = if (upper) atom.positive else atom.negative
        return if (privateScope) session.assertConditionLiteral(bound.literal)
        else session.push(SearchDecision.Theory(bound))
    }

    private fun cutoffPolicy(session: SearchSession, cutoff: BigFraction?): SearchNodePolicy {
        if (objective == null || cutoff == null) return SearchNodePolicy.ExpandAll
        val terms = ArrayList<SourceBoundTerm>()
        for (id in objective.intCoefficientValues.indices) {
            val coefficient = objective.intCoefficientValues[id]
            if (coefficient != 0L) terms += SourceBoundTerm(SearchIntValue(id), BigFraction.ofLong(coefficient))
        }
        for (id in objective.realCoefficientValues.indices) {
            val coefficient = objective.realCoefficientValues[id]
            if (coefficient != 0.0) terms += SourceBoundTerm(SearchRealValue(id),
                requireNotNull(BigFraction.ofDouble(coefficient)))
        }
        return object : SearchNodePolicy {
            override fun beforeBranch(context: com.eignex.klause.solver.search.SearchContext): SearchNodeDisposition {
                if ((0 until model.numBoolVars).any { context.boolValue(it) == null }) {
                    return SearchNodeDisposition.Expand
                }
                if (scope.stop() || exhausted) return SearchNodeDisposition.Indeterminate
                var threshold = cutoff - BigFraction.ofLong(objective.constant)
                for (id in objective.boolWeightValues.indices) {
                    if (context.boolValue(id) == true) threshold -= BigFraction.ofLong(objective.boolWeightValues[id])
                }
                if (terms.isEmpty()) return if (BigFraction.ZERO < threshold) SearchNodeDisposition.Expand
                else SearchNodeDisposition.Prune
                return when (assertBound(session, terms, threshold, upper = true, strict = true)) {
                    ComponentResult.Consistent -> SearchNodeDisposition.Expand
                    is ComponentResult.Conflict -> SearchNodeDisposition.Prune
                    ComponentResult.Indeterminate -> SearchNodeDisposition.Indeterminate
                }
            }
        }
    }

    private fun AssembledSearchModel.sample(): Sample {
        val integers = List(model.numIntVars) { requireNotNull(valueOf(SearchExactIntValue(SourceIntId(it)))) }
        val reals = List(model.numRealVars) { requireNotNull(valueOf(SearchExactRealValue(SourceRealId(it)))) }
        val finite = if (integers.all { it.fitsLong() }) LongArray(integers.size) { integers[it].toLongExact() }
        else LongArray(0)
        return Sample(BooleanArray(model.numBoolVars) { requireNotNull(valueOf(SearchBoolValue(it))) },
            finite,
            DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals, exactInts = integers)
    }

    private fun validate(condition: ExactNeighborhoodCondition) {
        require(condition.bools.keys.all { it in 0 until model.numBoolVars })
        val coordinates = condition.lower.keys + condition.upper.keys
        require(coordinates.all { it in 0 until model.numIntVars + model.numRealVars })
        require(condition.cutoff == null || objective != null) { "a cutoff requires the source objective" }
    }

    private fun matches(condition: ExactNeighborhoodCondition, sample: Sample): Boolean {
        fun coordinate(id: Int): BigFraction = if (id < model.numIntVars) {
            BigFraction.of(sample.exactIntValue(id), BIG_ONE)
        } else {
            requireNotNull(sample.exactReals)[id - model.numIntVars]
        }
        return condition.bools.all { (id, value) -> sample.boolValue(id) == value } &&
            condition.lower.all { (id, value) -> coordinate(id) >= value } &&
            condition.upper.all { (id, value) -> coordinate(id) <= value } &&
            (condition.cutoff == null || requireNotNull(objective).evaluateExact(sample) < condition.cutoff)
    }

    override fun close() {
        if (closed) return
        closed = true
        val search = planned
        planned = null
        val resources = SearchInvocationResources()
        search?.let(resources::own)
        resources.own(AutoCloseable { state.capture(search?.session) })
        resources.own(scope)
        resources.close()
    }
}

private fun ComponentResult.result(): ExactNeighborhoodResult = when (this) {
    is ComponentResult.Conflict -> ExactNeighborhoodResult.Refuted
    ComponentResult.Consistent -> error("a consistent assertion has no query verdict")
    ComponentResult.Indeterminate -> ExactNeighborhoodResult.Undecided
}

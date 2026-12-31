package com.eignex.klause.localsearch

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.resources.lpWorkToMoves
import com.eignex.klause.solver.validation.DiscreteFloatRows
import com.eignex.klause.stats.CompletionRefutationStage
import com.eignex.klause.stats.LocalSearchStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCursor
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.WorkStep
import com.eignex.klause.util.counting
import com.eignex.util.numbers.saturatedAdd

// An exact rational completion need not have a zero-violation floating representation.
internal fun LocalSearchEngine.fixedDiscreteContinuous(state: LocalSearchState): Boolean {
    if (completion == null || problem.numRealVars == 0) return false
    for (b in 0 until problem.numBoolVars) {
        if (state.assumptions.boolValueOrNull(b) == null) return false
    }
    for (i in 0 until problem.numIntVars) {
        val d = state.rootDomains[i]
        if (d.min != d.max && state.assumptions.intValueOrNull(i) == null) return false
    }
    return true
}

// Unscored constraints and continuous columns need candidate checks before publication.
@Suppress("LongParameterList")
internal suspend fun <T> SequenceScope<T?>.decide(
    engine: LocalSearchEngine,
    state: LocalSearchState,
    candidate: Sample,
    cancellation: ExecutionControl,
    stats: LocalSearchStatsSink?,
    checkpoint: LocalSearchCheckpoint?,
    moves: Long,
    reportProgress: () -> Unit,
    completer: CandidateCompletion? = engine.completion,
    charge: (Long) -> Unit,
): Completion = with(engine) {
    if (unscoredCandidateCheck == null && completer == null && discreteFloatRows == null) {
        return@with Completion.Witness(candidate)
    }
    val checkBefore = unscoredCandidateCheck?.requiresReals == false
    val preliminary = if (checkBefore) {
        checkNotNull(unscoredCandidateCheck).check(candidate, state.assumptions, cancellation)
    } else Completion.Witness(candidate)
    val control = checkpoint as? LocalSearchRunControl
    val cursor = if (preliminary is Completion.Witness && control != null &&
        completer is ResumableCandidateCompletion
    ) {
        completer.openCompletion(candidate, control.completionStop)
    } else null
    var charged = 0L
    val real = when {
        cursor != null -> advanceCompletion(cursor, checkNotNull(control), moves) { spent ->
            charge(spent - charged)
            charged = spent
            reportProgress()
        }
        preliminary is Completion.Witness -> completeCandidate(candidate, preliminary, completer, cancellation)
        else -> preliminary
    }
    val compatible = if (real is Completion.Witness &&
        (real.sample.numBoolVars != candidate.numBoolVars || real.sample.numIntVars != candidate.numIntVars ||
            (problem.numRealVars > 0 && real.sample.numRealVars != candidate.numRealVars) ||
            candidate.hammingDistanceTo(real.sample) != 0)
    ) Completion.Undecided(real.work) else real
    // A slice ending during the final checks must not discard the completed simplex result.
    val stop = if (cursor != null) checkNotNull(control).completionStop else cancellation
    val sourceChecked = if (!checkBefore && compatible is Completion.Witness) {
        when (val checked = unscoredCandidateCheck?.check(compatible.sample, state.assumptions, stop)) {
            null, is Completion.Witness -> compatible
            is Completion.Refuted -> Completion.Refuted(checked.factors, compatible.work + checked.work)
            is Completion.Undecided -> Completion.Undecided(compatible.work + checked.work)
        }
    } else compatible
    val decided = if (sourceChecked is Completion.Witness && stop()) {
        Completion.Undecided(sourceChecked.work)
    } else sourceChecked
    charge((decided.work - charged).coerceAtLeast(0L))
    val refutationStage = when {
        preliminary is Completion.Refuted -> CompletionRefutationStage.PRECHECK
        real is Completion.Refuted -> CompletionRefutationStage.PROVIDER
        else -> CompletionRefutationStage.POSTCHECK
    }
    stats?.recordCompletion(
        refuted = decided is Completion.Refuted,
        undecided = decided is Completion.Undecided,
        stage = refutationStage,
    )
    if (decided is Completion.Refuted) {
        val weights = state.weights.factorWeights
        for (f in decided.factors) weights[f] += 1.0
    }
    decided
}

// A paused simplex stays on this candidate. Charge the cumulative work once, even across many short slices.
private suspend fun <T> SequenceScope<T?>.advanceCompletion(
    cursor: WorkCursor<Completion>,
    control: LocalSearchRunControl,
    moves: Long,
    report: (Long) -> Unit,
): Completion {
    control.pendingCompletion = cursor
    try {
        fun spent() = if (cursor.work == 0L) 0L else lpWorkToMoves(cursor.work.toDouble())
        while (!control.outOfMoves()) {
            val step = cursor.advance {
                control.pauseCompletion() || saturatedAdd(moves, spent()) >= control.limit
            }
            if (step is WorkStep.Completed) return step.value
            val used = spent()
            control.shouldPause(saturatedAdd(moves, used))
            report(used)
            yield(null)
        }
        return Completion.Undecided(spent())
    } finally {
        control.pendingCompletion = null
        cursor.close()
    }
}

private fun LocalSearchEngine.completeCandidate(
    candidate: Sample,
    preliminary: Completion.Witness,
    completer: CandidateCompletion?,
    cancellation: ExecutionControl,
): Completion {
    val completed = completer?.complete(candidate, cancellation) ?: preliminary
    if (completed !is Completion.Witness || discreteFloatRows == null) return completed
    return discreteFloatRows.decide(completed.sample, cancellation).after(completed.work)
}

// The verdict of the binary64 rows over discrete columns on `candidate`, whose reals they leave open.
internal fun DiscreteFloatRows.decide(candidate: Sample, cancellation: ExecutionControl): Completion {
    var work = 0L
    val violated = violatedBy(candidate, cancellation.counting { work += it })
    return when {
        violated == null -> Completion.Undecided(work)
        violated.isEmpty() -> Completion.Witness(candidate, work)
        else -> Completion.Refuted(violated, work)
    }
}

internal fun Completion.after(earlier: Long): Completion = if (earlier == 0L) this else when (this) {
    is Completion.Witness -> Completion.Witness(sample, earlier + work)
    is Completion.Refuted -> Completion.Refuted(factors, earlier + work)
    is Completion.Undecided -> Completion.Undecided(earlier + work)
}

// Continue from the completion's exact point rather than the search's floating-point guess. Returns whether the walk
// moved.
internal fun LocalSearchEngine.adoptReals(state: LocalSearchState, solution: Sample): Boolean {
    val moved = setReals(state, solution)
    // Setting an input recomputes the definitions that read it, and a scored walk stands on the point it valued.
    if (moved && state.scoredGuide != null && state.realDefinitions != null) setReals(state, solution)
    return moved
}

private fun LocalSearchEngine.setReals(state: LocalSearchState, solution: Sample): Boolean {
    var moved = false
    for (r in 0 until problem.numRealVars) {
        val value = solution.approximateRealValue(r)
        if (value.toRawBits() != state.assignment.realValue(r).toRawBits()) {
            state.apply(Move.RealSet(r, value))
            moved = true
        }
    }
    return moved
}

// Every invariant scores any domain exactly: linear rows keep their sum in the narrowest exact form and the rest use
// saturating arithmetic, which is zero exactly when the factor holds. Built-in Cumulative scoring needs enumerable
// 32-bit domains. Continuous columns are scored in floating point, so they also need a CandidateCompletion.
internal fun localSearchSupports(model: LocalSearchModel, completes: Boolean = false): Boolean =
    localSearchSupportSteps(model, completes, null).filterNotNull().first()

internal fun localSearchSupportSteps(
    model: LocalSearchModel,
    completes: Boolean,
    work: WorkMeter?,
): Sequence<Boolean?> = sequence {
    val problem = model.problem
    if (problem.numRealVars != 0 && !completes) {
        yield(false)
        return@sequence
    }
    val selection = model.selection
    val domains = model.domains
    var wide = false
    for (v in domains.indices) {
        work?.charge(1L)
        if (!isNarrow(domains[v])) {
            wide = true
            break
        }
        if ((v + 1) % INITIALIZATION_BATCH == 0) yield(null)
    }
    for (id in problem.factors.indices) {
        val factor = problem.factors[id]
        val scoringCapability = selection?.capabilities(id)?.scoring ?: factor.scoringCapability()
        val assignmentCheck = selection?.capabilities(id)?.assignmentCheck ?: factor.scoringAssignmentCheck()
        work?.charge(1L)
        if (scoringCapability == ScoringCapability.UNSUPPORTED ||
            (assignmentCheck == AssignmentCheckCapability.UNSUPPORTED &&
                factor.variables.reals.isNotEmpty()) ||
            (wide && factor is Cumulative && selection?.usesBuiltInScoring(id) != false &&
                factor.intVars.any { !isNarrow(domains[it]) })
        ) {
            yield(false)
            return@sequence
        }
        if ((id + 1) % INITIALIZATION_BATCH == 0) yield(null)
    }
    yield(true)
}

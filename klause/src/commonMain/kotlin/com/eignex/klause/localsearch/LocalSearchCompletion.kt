package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.authoredSize
import com.eignex.klause.lp.ExactColumnValues
import com.eignex.klause.lp.exactComparison
import com.eignex.klause.solver.AssignmentCheckCapability
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.ScoringCapability
import com.eignex.klause.solver.executionCapabilities
import com.eignex.klause.solver.result.CompletionRefutationStage
import com.eignex.klause.solver.result.LocalSearchStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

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
internal fun LocalSearchEngine.decide(
    state: LocalSearchState,
    candidate: Sample,
    cancellation: ExecutionControl,
    stats: LocalSearchStatsSink?,
    completer: CandidateCompletion? = completion,
    charge: (Long) -> Unit,
): Completion {
    if (unscoredCandidateCheck == null && completer == null && discreteFloatFactorIds.isEmpty()) {
        return Completion.Witness(candidate)
    }
    val checkBefore = unscoredCandidateCheck?.requiresReals == false
    val preliminary = if (checkBefore) {
        checkNotNull(unscoredCandidateCheck).check(candidate, state.assumptions, cancellation)
    } else Completion.Witness(candidate)
    val real = if (preliminary is Completion.Witness) {
        completeCandidate(candidate, preliminary, completer, cancellation)
    } else preliminary
    val compatible = if (real is Completion.Witness &&
        (real.sample.numBoolVars != candidate.numBoolVars || real.sample.numIntVars != candidate.numIntVars ||
            (problem.numRealVars > 0 && real.sample.numRealVars != candidate.numRealVars) ||
            candidate.hammingDistanceTo(real.sample) != 0)
    ) Completion.Undecided(real.work) else real
    val sourceChecked = if (!checkBefore && compatible is Completion.Witness) {
        when (val checked = unscoredCandidateCheck?.check(compatible.sample, state.assumptions, cancellation)) {
            null, is Completion.Witness -> compatible
            is Completion.Refuted -> Completion.Refuted(checked.factors, compatible.work + checked.work)
            is Completion.Undecided -> Completion.Undecided(compatible.work + checked.work)
        }
    } else compatible
    val decided = if (sourceChecked is Completion.Witness && cancellation()) {
        Completion.Undecided(sourceChecked.work)
    } else sourceChecked
    charge(decided.work)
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
    return decided
}

private fun LocalSearchEngine.completeCandidate(
    candidate: Sample,
    preliminary: Completion.Witness,
    completer: CandidateCompletion?,
    cancellation: ExecutionControl,
): Completion {
    val completed = completer?.complete(candidate, cancellation) ?: preliminary
    if (completed !is Completion.Witness || discreteFloatFactorIds.isEmpty()) return completed
    val certified = checkDiscreteFloatFactors(problem, discreteFloatFactorIds, completed.sample, cancellation)
    return when (certified) {
        is Completion.Witness -> Completion.Witness(completed.sample, completed.work + certified.work)
        is Completion.Refuted -> Completion.Refuted(certified.factors, completed.work + certified.work)
        is Completion.Undecided -> Completion.Undecided(completed.work + certified.work)
    }
}

// Rows with binary64 constants over integers and Booleans alone, which propagation leaves to a check of the point.
internal fun Problem.discreteFloatFactorIds(): IntArray = factors.indices.filter { id ->
    val factor = factors[id]
    factor is Linear && factor.hasRealStorage && factor.realVars.isEmpty()
}.toIntArray()

internal fun checkDiscreteFloatFactors(
    problem: Problem,
    factorIds: IntArray,
    candidate: Sample,
    cancellation: ExecutionControl,
): Completion {
    val values = object : ExactColumnValues {
        override fun at(column: Int): BigFraction = BigFraction.of(candidate.exactIntValue(column), BIG_ONE)
    }
    var work = 0L
    var refuted: MutableList<Int>? = null
    for (id in factorIds) {
        val factor = problem.factors[id] as Linear
        val rows = if (factor.isImplied) {
            val lit = factor.activatorLit
            if (!Lit.evaluate(lit, candidate.boolValue(Lit.variable(lit)))) continue
            checkNotNull(factor.guardedForm).rows
        } else {
            checkNotNull(factor.linearForm).rows
        }
        var ok = true
        for (row in rows) {
            val cost = row.authoredSize.toLong() + 1L
            cancellation.charge(cost)
            work += cost
            if (cancellation()) return Completion.Undecided(work)
            val active = row.activator == LinearRow.ALWAYS || candidate.boolValue(row.activator)
            if (!row.exactComparison(0, active, candidate::boolValue).holdsAt(values)) {
                ok = false
                break
            }
        }
        if (!ok) {
            if (refuted == null) refuted = mutableListOf()
            refuted.add(id)
        }
    }
    return if (refuted == null) {
        Completion.Witness(candidate, work)
    } else {
        Completion.Refuted(refuted.toIntArray(), work)
    }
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
internal fun localSearchSupports(model: LocalSearchModel, completes: Boolean = false): Boolean {
    val problem = model.problem
    if (problem.numRealVars != 0 && !completes) return false
    val selection = model.selection
    if (problem.factors.indices.any { id ->
            val capabilities = selection?.capabilities(id) ?: problem.factors[id].executionCapabilities()
            capabilities.scoring == ScoringCapability.UNSUPPORTED ||
                (capabilities.assignmentCheck == AssignmentCheckCapability.UNSUPPORTED &&
                    problem.factors[id].variables.reals.isNotEmpty())
        }
    ) return false
    val domains = model.domains
    if (domains.all(::isNarrow)) return true
    return problem.factors.indices.none { id ->
        val factor = problem.factors[id]
        factor is Cumulative && selection?.usesBuiltInScoring(id) != false &&
            factor.intVars.any { !isNarrow(domains[it]) }
    }
}

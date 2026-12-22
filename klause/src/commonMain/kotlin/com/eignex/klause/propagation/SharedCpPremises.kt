package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchPremiseReplayBudget
import com.eignex.klause.solver.search.SearchSession
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

private const val SHARED_PREMISE_VISIT_LIMIT = 4096

internal class SharedCpPremiseStack {
    val literals = IntArrayList(4)
    val children = ArrayList<IntArray?>(4)
    private var reusable = true

    fun pushLeaves(leaves: IntArray) {
        for (leaf in leaves) {
            literals.add(leaf)
            children.add(null)
        }
        // A wide reason may enqueue more entries than the traversal can visit. Keep that growth temporary.
        if (literals.size > SHARED_PREMISE_VISIT_LIMIT) reusable = false
    }

    fun recycle(): SharedCpPremiseStack? {
        if (!reusable) return null
        literals.truncateTo(0)
        children.clear()
        return this
    }
}

internal class CpPublicationPremises(
    private val owner: CpSearchComponent,
    private val context: SearchContext,
    private val rootLevel: Int,
) {
    // Publication builds no proof: a bound above the root is a handle that a reader expands from the native journal.
    fun bound(variable: Int, upper: Boolean): SearchAtomPremise {
        val session = owner.session
        val state = session.explanationState
        if (state.runCancelled) return SearchAtomPremise.Unavailable
        val level = state.endpointLevel(variable, upper)
        if (level <= rootLevel) return SearchAtomPremise.All(emptyList())
        val domain = state.intDomains[variable]
        val value = if (upper) domain.max else domain.min
        val rawAnt = if (upper) state.intMaxAntecedents[variable] else state.intMinAntecedents[variable]
        if (rawAnt == null) {
            val source = owner.sourceIntId(variable)
            return context.sharedIntegerPremise(
                if (upper) SearchDecision.IntAtMost(source, value) else SearchDecision.IntAtLeast(source, value),
            )
        }
        if (state.bindingLearnedFloor >= 0 && state.isObjectiveCutoffLazyReason(rawAnt)) {
            return SearchAtomPremise.Unavailable
        }
        val shared = context as? SearchSession ?: return SearchAtomPremise.Unavailable
        val origin = session.premiseOrigin(rootLevel) ?: return SearchAtomPremise.Unavailable
        val prefix = shared.premisePrefix()
        return SearchAtomPremise.All.deferred(prefix) { active, budget ->
            replayPublicationBound(active, owner, origin, variable, upper, value, level, budget)
        }
    }
}

private fun replayPublicationBound(
    shared: SearchSession,
    owner: CpSearchComponent,
    origin: PropagationSession.PremiseOrigin,
    variable: Int,
    upper: Boolean,
    value: Long,
    level: Int,
    budget: SearchPremiseReplayBudget,
): SearchAtomPremise? {
    val state = owner.session.premiseState(origin) ?: return budget.lostHistory()
    if (state.runCancelled || shared.cancelled()) return null
    if (budget.remaining < 2) return budget.exhaust()
    budget.visit()
    return try {
        state.checkFiniteWork()
        if (state.boundAt(variable, lower = !upper, atTrail = origin.position) != value) return budget.lostHistory()
        // Read the active journal so any retained factor ids use the current store's numbering.
        val endpoint = state.boundEstablishment(variable, value, lower = !upper)
        if (state.runCancelled) return null
        if (endpoint?.level != level) return budget.lostHistory()
        val reason = endpoint.reason ?: return budget.lostHistory()
        if (reason.size > budget.remaining) return budget.exhaust()
        val asserted = IntArray(reason.size) { reason[it] xor 1 }
        state.sharedPremise(asserted, shared, owner::sourceIntId, origin.root, budget)
    } catch (_: FinitePropagationInterrupted) {
        state.runCancelled = true
        null
    }
}

internal fun PropagationSession.sharedBooleanPremise(
    variable: Int,
    context: SearchContext,
    sourceIntId: (Int) -> Int,
    rootLevel: Int,
): SearchAtomPremise? {
    val state = explanationState
    val raw = state.booleanReasons.antecedentsAt(variable)
    if (state.bindingLearnedFloor >= 0 && state.isObjectiveCutoffLazyReason(raw)) return null
    val antecedents = state.reasonOf(raw) ?: return null
    return state.sharedPremise(
        IntArray(antecedents.size) { antecedents[it] xor 1 },
        context,
        sourceIntId,
        rootLevel,
    )
}

private fun PropagationState.sharedPremise(
    asserted: IntArray,
    context: SearchContext,
    sourceIntId: (Int) -> Int,
    rootLevel: Int,
    replayBudget: SearchPremiseReplayBudget? = null,
): SearchAtomPremise {
    val stack = sharedCpPremiseStack ?: SharedCpPremiseStack()
    sharedCpPremiseStack = null
    val prevDecline = declineCutoffReasons
    declineCutoffReasons = bindingLearnedFloor >= 0
    cutoffReasonDeclined = false
    return try {
        expandSharedPremise(asserted, context, sourceIntId, rootLevel, stack, replayBudget)
    } finally {
        declineCutoffReasons = prevDecline
        cutoffReasonDeclined = false
        sharedCpPremiseStack = stack.recycle()
    }
}

private fun PropagationState.expandSharedPremise(
    asserted: IntArray,
    context: SearchContext,
    sourceIntId: (Int) -> Int,
    rootLevel: Int,
    stack: SharedCpPremiseStack,
    replayBudget: SearchPremiseReplayBudget?,
): SearchAtomPremise {
    var proofs: MutableIntObjectMap<SearchAtomPremise>? = null
    fun remember(literal: Int, premise: SearchAtomPremise) {
        (proofs ?: MutableIntObjectMap<SearchAtomPremise>().also { proofs = it }).put(literal, premise)
    }
    var visiting: IntHashSet? = null
    val pendingLiterals = stack.literals
    val pendingChildren = stack.children
    stack.pushLeaves(asserted)
    var remaining = SHARED_PREMISE_VISIT_LIMIT
    while (!pendingLiterals.isEmpty()) {
        if (replayBudget == null) {
            work++
        } else {
            if (!replayBudget.visit()) return SearchAtomPremise.Unavailable
            checkFiniteWork()
        }
        if (runCancelled) return SearchAtomPremise.Unavailable
        if (remaining-- <= 0) {
            replayBudget?.exhaust()
            return SearchAtomPremise.Unavailable
        }
        val index = pendingLiterals.size - 1
        val literal = pendingLiterals[index]
        pendingLiterals.truncateTo(index)
        val children = pendingChildren.removeAt(index)
        if (proofs?.containsKey(literal) == true) continue
        if (children != null) {
            val leaves = children.map { proofs?.get(it) ?: return SearchAtomPremise.Unavailable }
            remember(literal, SearchAtomPremise.All(leaves))
            visiting?.remove(literal)
            continue
        }
        if (litTruth(literal) != true) return SearchAtomPremise.Unavailable
        val variable = Lit.variable(literal)
        if (variable < problem.numBoolVars) {
            if (context.boolValue(variable) != Lit.isPositive(literal)) return SearchAtomPremise.Unavailable
            remember(literal, SearchAtomPremise.Asserted(SearchDecision.Bool(literal)))
            continue
        }
        val atom = atomIdOf(variable)
        if (atomLevelForConflict(atom) <= rootLevel) {
            remember(literal, SearchAtomPremise.All(emptyList()))
            continue
        }
        if (replayBudget?.remaining == 0) return SearchAtomPremise.Unavailable
        val antecedents = atomAntecedentsDerived(atom)
        if (runCancelled || cutoffReasonDeclined) return SearchAtomPremise.Unavailable
        if (antecedents == null) {
            // Inherited integer proofs can contain Unavailable below a conjunction.
            val premise = sharedIntegerLeaf(atom, Lit.isPositive(literal), context, sourceIntId)
            if (premise === SearchAtomPremise.Unavailable) return premise
            remember(literal, premise)
            continue
        }
        val active = visiting ?: IntHashSet().also { visiting = it }
        if (!active.add(literal)) return SearchAtomPremise.Unavailable
        if (replayBudget != null && antecedents.size >= replayBudget.remaining - pendingLiterals.size) {
            replayBudget.exhaust()
            return SearchAtomPremise.Unavailable
        }
        val next = IntArray(antecedents.size) { antecedents[it] xor 1 }
        pendingLiterals.add(literal)
        pendingChildren.add(next)
        stack.pushLeaves(next)
    }
    return SearchAtomPremise.All(asserted.map { proofs?.get(it) ?: return SearchAtomPremise.Unavailable })
}
private fun PropagationState.sharedIntegerLeaf(
    atom: Int,
    positive: Boolean,
    context: SearchContext,
    sourceIntId: (Int) -> Int,
): SearchAtomPremise {
    val variable = sourceIntId(atoms.intVar[atom])
    val threshold = atoms.threshold[atom]
    val decisions = when (atoms.kind[atom]) {
        AtomKind.GE -> if (positive) {
            listOf(SearchDecision.IntAtLeast(variable, threshold))
        } else if (threshold > Long.MIN_VALUE) {
            listOf(SearchDecision.IntAtMost(variable, threshold - 1L))
        } else {
            return SearchAtomPremise.Unavailable
        }

        AtomKind.LE -> if (positive) {
            listOf(SearchDecision.IntAtMost(variable, threshold))
        } else if (threshold < Long.MAX_VALUE) {
            listOf(SearchDecision.IntAtLeast(variable, threshold + 1L))
        } else {
            return SearchAtomPremise.Unavailable
        }

        AtomKind.EQ -> if (positive) {
            listOf(SearchDecision.IntAtLeast(variable, threshold), SearchDecision.IntAtMost(variable, threshold))
        } else {
            return SearchAtomPremise.Unavailable
        }
    }
    val premises = decisions.map { decision ->
        val premise = context.sharedIntegerPremise(decision)
        if (premise === SearchAtomPremise.Unavailable) return premise
        premise
    }
    return SearchAtomPremise.All(premises)
}

private fun SearchContext.sharedIntegerPremise(decision: SearchDecision): SearchAtomPremise {
    val literal = atomLiteral(decision)
    if (literal != null && boolValue(literal ushr 1) == Lit.isPositive(literal)) {
        return SearchAtomPremise.Asserted(decision)
    }
    return when (decision) {
        is SearchDecision.IntAtLeast -> {
            if (intLowerBound(decision.variable)?.let { it >= decision.lower } == true) {
                intLowerBoundPremise(decision.variable)
            } else {
                SearchAtomPremise.Unavailable
            }
        }

        is SearchDecision.IntAtMost -> {
            if (intUpperBound(decision.variable)?.let { it <= decision.upper } == true) {
                intUpperBoundPremise(decision.variable)
            } else {
                SearchAtomPremise.Unavailable
            }
        }

        else -> SearchAtomPremise.Unavailable
    }
}

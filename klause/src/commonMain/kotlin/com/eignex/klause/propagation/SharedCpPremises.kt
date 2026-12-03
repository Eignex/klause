package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

private const val SHARED_PREMISE_VISIT_LIMIT = 4096

internal class CpPublicationPremises(
    private val session: PropagationSession,
    private val context: SearchContext,
    private val sourceIntId: (Int) -> Int,
    private val rootLevel: Int,
) {
    private val memo = MutableIntObjectMap<SearchAtomPremise>()
    private var nativePosition = session.explanationState.undo.size
    private var sharedLevel = context.decisionLevel

    fun bound(variable: Int, upper: Boolean): SearchAtomPremise {
        val state = session.explanationState
        val position = state.undo.size
        val level = context.decisionLevel
        if (!state.undoLogging || position != nativePosition || level != sharedLevel) memo.clear()
        nativePosition = position
        sharedLevel = level
        return state.sharedBoundPremise(variable, upper, context, sourceIntId, rootLevel,
            if (state.undoLogging) memo else null)
    }
}

internal fun PropagationSession.sharedBoundPremise(
    variable: Int,
    upper: Boolean,
    context: SearchContext,
    sourceIntId: (Int) -> Int,
    rootLevel: Int,
): SearchAtomPremise = explanationState.sharedBoundPremise(variable, upper, context, sourceIntId, rootLevel)

internal fun PropagationSession.sharedBooleanPremise(
    variable: Int,
    context: SearchContext,
    sourceIntId: (Int) -> Int,
    rootLevel: Int,
): SearchAtomPremise? = explanationState.reasonOf(explanationState.boolAntecedents[variable])?.let { antecedents ->
    explanationState.sharedPremise(
        IntArray(antecedents.size) { antecedents[it] xor 1 },
        context,
        sourceIntId,
        rootLevel,
    )
}

private fun PropagationState.sharedBoundPremise(
    variable: Int,
    upper: Boolean,
    context: SearchContext,
    sourceIntId: (Int) -> Int,
    rootLevel: Int,
    memo: MutableIntObjectMap<SearchAtomPremise>? = null,
): SearchAtomPremise {
    if (runCancelled) return SearchAtomPremise.Unavailable
    if (endpointLevel(variable, upper) <= rootLevel) return SearchAtomPremise.All(emptyList())
    endpointReason(variable, upper)?.let { antecedents ->
        return sharedPremise(IntArray(antecedents.size) { antecedents[it] xor 1 }, context, sourceIntId, rootLevel,
            memo)
    }
    if (runCancelled) return SearchAtomPremise.Unavailable
    val domain = intDomains[variable]
    val source = sourceIntId(variable)
    val decision = if (upper) {
        SearchDecision.IntAtMost(source, domain.max)
    } else {
        SearchDecision.IntAtLeast(source, domain.min)
    }
    return context.sharedIntegerPremise(decision)
}

// Freeze the native graph while the producing fixpoint is live. Later endpoint moves must not replace its proof.
private fun PropagationState.sharedPremise(
    asserted: IntArray,
    context: SearchContext,
    sourceIntId: (Int) -> Int,
    rootLevel: Int,
    memo: MutableIntObjectMap<SearchAtomPremise>? = null,
): SearchAtomPremise {
    var proofs: MutableIntObjectMap<SearchAtomPremise>? = null
    var visiting: IntHashSet? = null
    fun proofOf(literal: Int): SearchAtomPremise? = proofs?.get(literal) ?: memo?.get(literal)
    fun remember(literal: Int, premise: SearchAtomPremise, reusable: Boolean) {
        if (reusable && memo?.retain(literal, premise) == true) return
        val local = proofs ?: MutableIntObjectMap<SearchAtomPremise>().also { proofs = it }
        local.put(literal, premise)
    }
    val pendingLiterals = IntArrayList(4)
    val pendingChildren = ArrayList<IntArray?>(4)
    for (literal in asserted) {
        pendingLiterals.add(literal)
        pendingChildren.add(null)
    }
    var remaining = SHARED_PREMISE_VISIT_LIMIT
    while (!pendingLiterals.isEmpty()) {
        work++
        if (runCancelled) return SearchAtomPremise.Unavailable
        if (remaining-- <= 0) return SearchAtomPremise.Unavailable
        val index = pendingLiterals.size - 1
        val literal = pendingLiterals[index]
        pendingLiterals.truncateTo(index)
        val children = pendingChildren.removeAt(index)
        if (proofs?.containsKey(literal) == true) continue
        if (children != null) {
            val leaves = children.map { proofOf(it) ?: return SearchAtomPremise.Unavailable }
            val premise = SearchAtomPremise.All(leaves)
            remember(literal, premise, memo != null && children.all { memo.containsKey(it) })
            visiting?.remove(literal)
            continue
        }
        if (litTruth(literal) != true) return SearchAtomPremise.Unavailable
        val retained = memo?.get(literal)
        if (retained != null) continue
        val variable = Lit.variable(literal)
        if (variable < problem.numBoolVars) {
            if (context.boolValue(variable) != Lit.isPositive(literal)) return SearchAtomPremise.Unavailable
            val premise = SearchAtomPremise.Asserted(SearchDecision.Bool(literal))
            remember(literal, premise, reusable = true)
            continue
        }
        val atom = atomIdOf(variable)
        if (atomLevelForConflict(atom) <= rootLevel) {
            val premise = SearchAtomPremise.All(emptyList())
            remember(literal, premise, reusable = true)
            continue
        }
        val antecedents = atomAntecedentsDerived(atom)
        if (runCancelled) return SearchAtomPremise.Unavailable
        if (antecedents == null) {
            // Inherited integer proofs can contain Unavailable below a conjunction.
            var directlyNamed = 0
            val premise = sharedIntegerLeaf(atom, Lit.isPositive(literal), context, sourceIntId) {
                directlyNamed = it
            }
            if (premise === SearchAtomPremise.Unavailable) return premise
            val reusable = memo != null && if (directlyNamed > 0 && !runCancelled) {
                // Account for validating the conjunction and each child in the owning proof grant.
                work += directlyNamed + 1L
                true
            } else {
                namedIntegerLeaf(premise, context)
            }
            remember(literal, premise, reusable)
            continue
        }
        val active = visiting ?: IntHashSet().also { visiting = it }
        if (!active.add(literal)) return SearchAtomPremise.Unavailable
        val next = IntArray(antecedents.size) { antecedents[it] xor 1 }
        pendingLiterals.add(literal)
        pendingChildren.add(next)
        for (child in next) {
            pendingLiterals.add(child)
            pendingChildren.add(null)
        }
    }
    return SearchAtomPremise.All(asserted.map { proofOf(it) ?: return SearchAtomPremise.Unavailable })
}

private fun MutableIntObjectMap<SearchAtomPremise>.retain(literal: Int, premise: SearchAtomPremise): Boolean {
    if (size >= SHARED_PREMISE_VISIT_LIMIT) return false
    put(literal, premise)
    return true
}

private fun PropagationState.namedIntegerLeaf(premise: SearchAtomPremise, context: SearchContext): Boolean {
    var pending: ArrayDeque<SearchAtomPremise>? = null
    var expanded: HashSet<SearchAtomPremise.All>? = null
    var current: SearchAtomPremise? = premise
    var remaining = SHARED_PREMISE_VISIT_LIMIT
    while (current != null) {
        work++
        if (runCancelled || remaining-- <= 0) return false
        when (val next = current) {
            is SearchAtomPremise.Asserted -> {
                val literal = context.atomLiteral(next.decision) ?: return false
                if (context.boolValue(Lit.variable(literal)) != Lit.isPositive(literal)) return false
            }
            is SearchAtomPremise.All -> {
                if (expanded?.add(next) != false) {
                    val children = next.premises
                    if (children.size > remaining - (pending?.size ?: 0)) return false
                    if (children.size == 1) {
                        current = children[0]
                        continue
                    }
                    if (children.size > 1) {
                        if (expanded == null) expanded = hashSetOf(next)
                        val stack = pending ?: ArrayDeque<SearchAtomPremise>().also { pending = it }
                        stack.addAll(children)
                    }
                }
            }
            SearchAtomPremise.Unavailable -> return false
        }
        current = pending?.removeLastOrNull()
    }
    return true
}

private inline fun PropagationState.sharedIntegerLeaf(
    atom: Int,
    positive: Boolean,
    context: SearchContext,
    sourceIntId: (Int) -> Int,
    onAllNamesActive: (Int) -> Unit,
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
    var named = 0
    val premises = decisions.map { decision ->
        val premise = context.sharedIntegerPremise(decision) { named++ }
        if (premise === SearchAtomPremise.Unavailable) return premise
        premise
    }
    if (named == premises.size) onAllNamesActive(named)
    return SearchAtomPremise.All(premises)
}

private inline fun SearchContext.sharedIntegerPremise(
    decision: SearchDecision,
    onActiveName: () -> Unit = {},
): SearchAtomPremise {
    val literal = atomLiteral(decision)
    if (literal != null && boolValue(literal ushr 1) == Lit.isPositive(literal)) {
        onActiveName()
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

package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.NonAssertingComponent
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BigFraction

/**
 * Nelson-Oppen / model-based equality-sharing [SearchComponent] coordinating
 * [CongruenceClosureComponent] and [IncrementalLiraComponent].
 *
 * Equalities derived between shared integer or real interface terms in congruence closure propagate
 * eagerly to linear arithmetic through canonical shared Boolean literals. At candidate leaves, equal
 * values in the exact arithmetic model that are not yet equated in congruence closure either propagate
 * known disequalities back to arithmetic or trigger a binary interface equality split until both
 * components agree on the arrangement of all shared terms.
 */
class EqualitySharingComponent(
    private val cc: CongruenceClosureComponent,
    private val lira: IncrementalLiraComponent,
) : SearchComponent,
    NonAssertingComponent,
    SearchBrancher,
    SearchBranchProposal {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic

    private val sharedInts = ArrayList<SharedTerm>()
    private val sharedReals = ArrayList<SharedTerm>()
    private val intTermToLiraVar = MutableIntIntMap()
    private val realTermToLiraVar = MutableIntIntMap()

    private val classTerms = ClassTerms(cc, kinds = 2)

    private val sharedEqLiterals = MutableLongIntMap()
    private val arrangementByRep = MutableIntIntMap()
    private var pendingSplit: List<SearchDecision.Bool>? = null
    private var context: SearchContext? = null

    private var ccListenersAttached = false

    private fun ensureCcListenersAttached() {
        if (ccListenersAttached) return
        ccListenersAttached = true
        cc.addMergeListener { absorbedRep, survivingRep ->
            classTerms.merge(absorbedRep, survivingRep, context?.decisionLevel ?: 0)
        }
        cc.addRetractListener { decisionLevel ->
            pendingSplit = null
            classTerms.retract(decisionLevel)
        }
    }

    /** Register [term] in [cc] as sharing its interpretation with integer variable [liraIntVar] in [lira]. */
    fun shareIntTerm(term: Int, liraIntVar: Int) {
        require(term in 0 until cc.termCount) { "CC term $term out of range" }
        require(liraIntVar in 0 until lira.intVarCount) { "LIRA int variable $liraIntVar out of range" }
        shareTerm(term, liraIntVar, isInt = true)
    }

    /** Register [term] in [cc] as sharing its interpretation with real variable [liraRealVar] in [lira]. */
    fun shareRealTerm(term: Int, liraRealVar: Int) {
        require(term in 0 until cc.termCount) { "CC term $term out of range" }
        require(liraRealVar in 0 until lira.realVarCount) { "LIRA real variable $liraRealVar out of range" }
        shareTerm(term, liraRealVar, isInt = false)
    }

    private fun shareTerm(term: Int, liraVar: Int, isInt: Boolean) {
        ensureCcListenersAttached()
        val liraVars = if (isInt) intTermToLiraVar else realTermToLiraVar
        val existing = liraVars.getOrDefault(term, -1)
        if (existing >= 0) {
            require(existing == liraVar) {
                "term $term already shared with another ${if (isInt) "integer" else "real"} variable"
            }
            return
        }
        liraVars.put(term, liraVar)
        (if (isInt) sharedInts else sharedReals).add(SharedTerm(term, liraVar))
        classTerms.register(term, if (isInt) INT_TERMS else REAL_TERMS, context?.decisionLevel ?: 0)
        context?.requestPropagation()
    }

    /**
     * Return a shared canonical equality literal for [termA] and [termB] when both are registered
     * shared terms of the same arithmetic sort, or delegate to [CongruenceClosureComponent.equalityLiteral].
     */
    fun equalityLiteral(context: SearchContext, termA: Int, termB: Int): Int? {
        if (intTermToLiraVar.getOrDefault(termA, -1) >= 0 && intTermToLiraVar.getOrDefault(termB, -1) >= 0) {
            return sharedEqualityLiteral(context, termA, termB, isInt = true)
        }
        if (realTermToLiraVar.getOrDefault(termA, -1) >= 0 && realTermToLiraVar.getOrDefault(termB, -1) >= 0) {
            return sharedEqualityLiteral(context, termA, termB, isInt = false)
        }
        return cc.equalityLiteral(context, termA, termB)
    }

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        return propagate(context)
    }

    override fun retract(decisionLevel: Int) {
        classTerms.pendingLinks.clear()
        pendingSplit = null
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (classTerms.pendingLinks.isEmpty()) return ComponentResult.Consistent
        if (context.cancelled()) return ComponentResult.Indeterminate
        return assertClassEqualities(context)
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        val split = pendingSplit ?: return null
        pendingSplit = null
        return split.takeIf { context.boolValue(it[0].literal ushr 1) == null }
    }

    override fun check(context: SearchContext): ComponentCheck {
        this.context = context
        if (sharedInts.size < 2 && sharedReals.size < 2 && classTerms.pendingLinks.isEmpty()) {
            return ComponentCheck.Feasible
        }
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val ccCheck = cc.check(context)
        if (ccCheck !is ComponentCheck.Feasible) return ccCheck
        val propagated = assertClassEqualities(context)
        if (propagated !is ComponentResult.Consistent) return propagated.toCheck()
        val liraCheck = lira.check(context)
        if (liraCheck !is ComponentCheck.Feasible) return liraCheck
        checkSortArrangement(
            context = context,
            shared = sharedInts,
            isInt = true,
            valueOf = { lira.currentIntValue(it) },
        )?.let { return it }
        checkSortArrangement(
            context = context,
            shared = sharedReals,
            isInt = false,
            valueOf = { lira.currentRealValue(it) },
        )?.let { return it }
        return ComponentCheck.Feasible
    }

    override fun onRestart(context: SearchContext) {
        classTerms.pendingLinks.clear()
        pendingSplit = null
    }

    private fun assertClassEqualities(context: SearchContext): ComponentResult =
        classTerms.assertLinks(context) { link ->
            sharedEqualityLiteral(context, link.termA, link.termB, isInt = link.kind == INT_TERMS)
        }

    private fun <V : Any> checkSortArrangement(
        context: SearchContext,
        shared: List<SharedTerm>,
        isInt: Boolean,
        valueOf: (Int) -> V?,
    ): ComponentCheck? {
        val count = shared.size
        if (count < 2) return null
        val byRep = arrangementByRep
        byRep.clear()
        val values = ArrayList<V>(count)
        val byValue = HashMap<V, SharedTerm>(count * 2)
        var propagatedAny = false
        var splitTermA = -1
        var splitTermB = -1
        var charged = 0L
        try {
            for (i in 0 until count) {
                charged++
                if ((i and EUF_CANCELLATION_POLL_MASK) == 0) {
                    context.executionControls.cancellation.charge(charged)
                    charged = 0L
                    if (context.cancelled()) return ComponentCheck.Indeterminate
                }
                val entry = shared[i]
                val value = valueOf(entry.liraVar) ?: return ComponentCheck.Indeterminate
                values.add(value)
                val rep = cc.representative(entry.term)
                val existingIdx = byRep.getOrDefault(rep, -1)
                byRep.put(rep, i)
                if (existingIdx >= 0 && values[existingIdx] != value) {
                    propagateRepMismatch(context, shared[existingIdx].term, entry.term, isInt)?.let { return it }
                    propagatedAny = true
                }
                val sameVal = byValue[value]
                if (sameVal == null) {
                    byValue[value] = entry
                } else if (!cc.areEqual(sameVal.term, entry.term)) {
                    when (val collision = handleValueCollision(context, sameVal.term, entry.term, isInt)) {
                        CollisionOutcome.Propagated -> propagatedAny = true
                        CollisionOutcome.NeedsSplit -> if (splitTermA < 0) {
                            splitTermA = sameVal.term
                            splitTermB = entry.term
                        }
                        CollisionOutcome.NoAction -> Unit
                        is CollisionOutcome.Terminal -> return collision.check
                    }
                }
            }
        } finally {
            if (charged > 0L) context.executionControls.cancellation.charge(charged)
        }
        if (propagatedAny) {
            context.requestPropagation()
            return ComponentCheck.Feasible
        }
        if (splitTermA >= 0) return enqueueArrangementSplit(context, splitTermA, splitTermB, isInt)
        return null
    }

    private fun handleValueCollision(
        context: SearchContext,
        termA: Int,
        termB: Int,
        isInt: Boolean,
    ): CollisionOutcome {
        val existingLit = sharedEqLiterals.getOrDefault(CongruenceClosure.unorderedPair(termA, termB), -1)
        val disequal = cc.areDisequal(termA, termB)
        if (existingLit < 0 && !disequal) return CollisionOutcome.NeedsSplit
        val eqLit = if (existingLit >= 0) {
            existingLit
        } else {
            sharedEqualityLiteral(context, termA, termB, isInt)
                ?: return CollisionOutcome.Terminal(ComponentCheck.Indeterminate)
        }
        val boolVal = context.boolValue(eqLit ushr 1)
        val positive = (eqLit and 1) == 0
        if (boolVal != null) {
            return if (boolVal == positive) CollisionOutcome.Propagated else CollisionOutcome.NoAction
        }
        if (!disequal) return CollisionOutcome.NeedsSplit
        val proof = cc.explainDisequality(termA, termB)
            ?: return CollisionOutcome.Terminal(ComponentCheck.Indeterminate)
        val diseqLit = eqLit xor 1
        val res = context.imply(diseqLit, SearchExplanation(proof + diseqLit))
        return if (res is ComponentResult.Consistent) {
            CollisionOutcome.Propagated
        } else {
            CollisionOutcome.Terminal(res.toCheck())
        }
    }

    private fun enqueueArrangementSplit(
        context: SearchContext,
        termA: Int,
        termB: Int,
        isInt: Boolean,
    ): ComponentCheck? {
        val eqLit = sharedEqualityLiteral(context, termA, termB, isInt) ?: return ComponentCheck.Indeterminate
        val boolVal = context.boolValue(eqLit ushr 1)
        val positive = (eqLit and 1) == 0
        if (boolVal == null) {
            pendingSplit = listOf(SearchDecision.Bool(eqLit), SearchDecision.Bool(eqLit xor 1))
            context.requestPropagation()
            return ComponentCheck.Feasible
        }
        if (boolVal == positive) {
            context.requestPropagation()
            return ComponentCheck.Feasible
        }
        return null
    }

    // Propagate a CC-entailed equality whose two terms received distinct values in LIRA; returns null when consistent.
    private fun propagateRepMismatch(
        context: SearchContext,
        termA: Int,
        termB: Int,
        isInt: Boolean,
    ): ComponentCheck? {
        val eqLit = sharedEqualityLiteral(context, termA, termB, isInt) ?: return ComponentCheck.Indeterminate
        val res = classTerms.assertEquality(context, eqLit, termA, termB) ?: return ComponentCheck.Indeterminate
        return if (res is ComponentResult.Consistent) null else res.toCheck()
    }

    private fun sharedEqualityLiteral(context: SearchContext, termA: Int, termB: Int, isInt: Boolean): Int? {
        val key = CongruenceClosure.unorderedPair(termA, termB)
        val cached = sharedEqLiterals.getOrDefault(key, -1)
        if (cached >= 0) return cached
        val varA = if (isInt) intTermToLiraVar.getOrDefault(termA, -1) else realTermToLiraVar.getOrDefault(termA, -1)
        val varB = if (isInt) intTermToLiraVar.getOrDefault(termB, -1) else realTermToLiraVar.getOrDefault(termB, -1)
        if (varA < 0 || varB < 0) return null
        val terms = if (isInt) {
            listOf(
                SourceBoundTerm(SearchIntValue(varA), BigFraction.ONE),
                SourceBoundTerm(SearchIntValue(varB), BigFraction.MINUS_ONE),
            )
        } else {
            listOf(
                SourceBoundTerm(SearchRealValue(varA), BigFraction.ONE),
                SourceBoundTerm(SearchRealValue(varB), BigFraction.MINUS_ONE),
            )
        }
        val literal = lira.equalityLiteral(context, terms, BigFraction.ZERO) ?: return null
        if (!cc.addEqualityLiteral(literal, termA, termB, reified = true)) return null
        sharedEqLiterals.put(key, literal)
        return literal
    }

    private sealed interface CollisionOutcome {
        data object Propagated : CollisionOutcome
        data object NeedsSplit : CollisionOutcome
        data object NoAction : CollisionOutcome
        class Terminal(val check: ComponentCheck) : CollisionOutcome
    }

    private data class SharedTerm(val term: Int, val liraVar: Int)

    private companion object {
        const val INT_TERMS = 0
        const val REAL_TERMS = 1
    }
}

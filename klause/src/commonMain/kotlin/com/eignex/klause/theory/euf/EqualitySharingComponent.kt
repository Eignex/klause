package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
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
    SearchBrancher,
    SearchBranchProposal {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic

    private val sharedInts = ArrayList<SharedTerm>()
    private val sharedReals = ArrayList<SharedTerm>()
    private val intTermToLiraVar = MutableIntIntMap()
    private val realTermToLiraVar = MutableIntIntMap()

    // One representative shared term per equivalence class for O(1) spanning-tree merge propagation.
    private val repIntTerm = MutableIntIntMap()
    private val repRealTerm = MutableIntIntMap()
    private val repUndoStack = ArrayList<RepUndo>()
    private val lateSharedTerms = ArrayList<LateSharedTerm>()

    private val sharedEqLiterals = MutableLongIntMap()
    private val pendingMerges = ArrayList<PendingSharedMerge>()
    private var pendingSplit: List<SearchDecision>? = null
    private var context: SearchContext? = null

    init {
        cc.addMergeListener { absorbedRep, survivingRep ->
            val level = context?.decisionLevel ?: 0
            onClassMerge(absorbedRep, survivingRep, level, isInt = true)
            onClassMerge(absorbedRep, survivingRep, level, isInt = false)
        }
        cc.addRetractListener { decisionLevel ->
            onCcRetract(decisionLevel)
        }
    }

    /** Register [term] in [cc] as sharing its interpretation with integer variable [liraIntVar] in [lira]. */
    fun shareIntTerm(term: Int, liraIntVar: Int) {
        require(term in 0 until cc.termCount) { "CC term $term out of range" }
        require(liraIntVar in 0 until lira.intVarCount) { "LIRA int variable $liraIntVar out of range" }
        val existing = intTermToLiraVar.getOrDefault(term, -1)
        if (existing >= 0) {
            require(existing == liraIntVar) { "term $term already shared with another integer variable" }
            return
        }
        intTermToLiraVar.put(term, liraIntVar)
        sharedInts.add(SharedTerm(term, liraIntVar))
        val level = context?.decisionLevel ?: 0
        registerTermInClass(term, isInt = true, level = level)
        if (level > 0) lateSharedTerms.add(LateSharedTerm(term, isInt = true, minSeenLevel = level))
        context?.requestPropagation()
    }

    /** Register [term] in [cc] as sharing its interpretation with real variable [liraRealVar] in [lira]. */
    fun shareRealTerm(term: Int, liraRealVar: Int) {
        require(term in 0 until cc.termCount) { "CC term $term out of range" }
        require(liraRealVar in 0 until lira.realVarCount) { "LIRA real variable $liraRealVar out of range" }
        val existing = realTermToLiraVar.getOrDefault(term, -1)
        if (existing >= 0) {
            require(existing == liraRealVar) { "term $term already shared with another real variable" }
            return
        }
        realTermToLiraVar.put(term, liraRealVar)
        sharedReals.add(SharedTerm(term, liraRealVar))
        val level = context?.decisionLevel ?: 0
        registerTermInClass(term, isInt = false, level = level)
        if (level > 0) lateSharedTerms.add(LateSharedTerm(term, isInt = false, minSeenLevel = level))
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
        pendingMerges.clear()
        pendingSplit = null
    }

    private fun onCcRetract(decisionLevel: Int) {
        pendingMerges.clear()
        pendingSplit = null
        while (repUndoStack.isNotEmpty() && repUndoStack.last().level > decisionLevel) {
            when (val undo = repUndoStack.removeAt(repUndoStack.lastIndex)) {
                is RepUndo.Index -> {
                    val map = if (undo.isInt) repIntTerm else repRealTerm
                    map.remove(undo.rep)
                }

                is RepUndo.Merge -> {
                    val map = if (undo.isInt) repIntTerm else repRealTerm
                    if (undo.previousB < 0) {
                        map.remove(undo.repB)
                    } else {
                        map.put(undo.repB, undo.previousB)
                    }
                    map.put(undo.repA, undo.movedTerm)
                }
            }
        }
        if (lateSharedTerms.isNotEmpty()) {
            var write = 0
            for (index in lateSharedTerms.indices) {
                val late = lateSharedTerms[index]
                if (late.minSeenLevel > decisionLevel) {
                    late.minSeenLevel = decisionLevel
                    registerTermInClass(late.term, late.isInt, decisionLevel)
                }
                if (late.minSeenLevel > 0) lateSharedTerms[write++] = late
            }
            while (lateSharedTerms.size > write) lateSharedTerms.removeAt(lateSharedTerms.lastIndex)
        }
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (context.cancelled()) return ComponentResult.Indeterminate
        return drainPendingMerges(context)
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        val split = pendingSplit ?: return null
        pendingSplit = null
        val lit = (split[0] as? SearchDecision.Bool)?.literal ?: return null
        if (context.boolValue(lit ushr 1) != null) return null
        return split
    }

    override fun check(context: SearchContext): ComponentCheck {
        this.context = context
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val ccCheck = cc.check(context)
        if (ccCheck !is ComponentCheck.Feasible) return ccCheck
        when (val propagated = drainPendingMerges(context)) {
            ComponentResult.Consistent -> Unit
            is ComponentResult.Conflict -> return ComponentCheck.Infeasible(propagated.explanation)
            ComponentResult.Indeterminate -> return ComponentCheck.Indeterminate
        }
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
        pendingMerges.clear()
        pendingSplit = null
    }

    private fun registerTermInClass(term: Int, isInt: Boolean, level: Int) {
        val rep = cc.representative(term)
        val map = if (isInt) repIntTerm else repRealTerm
        val existing = map.getOrDefault(rep, -1)
        if (existing < 0) {
            map.put(rep, term)
            if (level > 0) repUndoStack.add(RepUndo.Index(level, isInt, rep))
        } else if (existing != term) {
            pendingMerges.add(PendingSharedMerge(existing, term, isInt))
        }
    }

    private fun onClassMerge(absorbedRep: Int, survivingRep: Int, level: Int, isInt: Boolean) {
        val map = if (isInt) repIntTerm else repRealTerm
        val termA = map.getOrDefault(absorbedRep, -1)
        if (termA < 0) return
        val termB = map.getOrDefault(survivingRep, -1)
        if (termB >= 0) {
            if (termA != termB) pendingMerges.add(PendingSharedMerge(termA, termB, isInt))
            map.remove(absorbedRep)
            repUndoStack.add(RepUndo.Merge(level, isInt, absorbedRep, survivingRep, termA, termB))
        } else {
            map.remove(absorbedRep)
            map.put(survivingRep, termA)
            repUndoStack.add(RepUndo.Merge(level, isInt, absorbedRep, survivingRep, termA, -1))
        }
    }

    private fun drainPendingMerges(context: SearchContext): ComponentResult {
        var idx = 0
        while (idx < pendingMerges.size) {
            if (context.cancelled()) {
                pendingMerges.clear()
                return ComponentResult.Indeterminate
            }
            val merge = pendingMerges[idx++]
            if (!cc.areEqual(merge.termA, merge.termB)) continue
            val eqLit = sharedEqualityLiteral(context, merge.termA, merge.termB, merge.isInt)
                ?: run {
                    pendingMerges.clear()
                    return ComponentResult.Indeterminate
                }
            val assigned = context.boolValue(eqLit ushr 1)
            val positive = (eqLit and 1) == 0
            if (assigned == positive) continue
            val proof = cc.explainEquality(merge.termA, merge.termB) ?: continue
            if (assigned != null) {
                val negLit = eqLit xor 1
                val conflict = if (negLit in proof) proof else IntArray(proof.size + 1).also {
                    proof.copyInto(it)
                    it[proof.size] = negLit
                }
                pendingMerges.clear()
                return ComponentResult.Conflict(SearchExplanation(conflict))
            }
            val clause = IntArray(proof.size + 1)
            proof.copyInto(clause)
            clause[proof.size] = eqLit
            val res = context.imply(eqLit, SearchExplanation(clause))
            if (res !is ComponentResult.Consistent) {
                pendingMerges.clear()
                return res
            }
        }
        pendingMerges.clear()
        return ComponentResult.Consistent
    }

    private fun <V : Any> checkSortArrangement(
        context: SearchContext,
        shared: List<SharedTerm>,
        isInt: Boolean,
        valueOf: (Int) -> V?,
    ): ComponentCheck? {
        if (shared.size < 2) return null
        val byRep = HashMap<Int, SharedTerm>(shared.size * 2)
        val byValue = HashMap<V, SharedTerm>(shared.size * 2)
        for (entry in shared) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val value = valueOf(entry.liraVar) ?: return ComponentCheck.Indeterminate
            val rep = cc.representative(entry.term)
            val existingRep = byRep.put(rep, entry)
            if (existingRep != null && valueOf(existingRep.liraVar) != value) {
                // CC equates these two terms but LIRA's model gave them distinct values: propagate equality.
                val eqLit = sharedEqualityLiteral(context, existingRep.term, entry.term, isInt)
                    ?: return ComponentCheck.Indeterminate
                val assigned = context.boolValue(eqLit ushr 1)
                val positive = (eqLit and 1) == 0
                if (assigned == positive) {
                    context.requestPropagation()
                    return ComponentCheck.Feasible
                }
                val proof = cc.explainEquality(existingRep.term, entry.term) ?: return ComponentCheck.Indeterminate
                if (assigned != null) {
                    val negLit = eqLit xor 1
                    val conflict = if (negLit in proof) proof else IntArray(proof.size + 1).also {
                        proof.copyInto(it)
                        it[proof.size] = negLit
                    }
                    return ComponentCheck.Infeasible(SearchExplanation(conflict))
                }
                val clause = IntArray(proof.size + 1)
                proof.copyInto(clause)
                clause[proof.size] = eqLit
                return when (val res = context.imply(eqLit, SearchExplanation(clause))) {
                    ComponentResult.Consistent -> ComponentCheck.Feasible
                    is ComponentResult.Conflict -> ComponentCheck.Infeasible(res.explanation)
                    ComponentResult.Indeterminate -> ComponentCheck.Indeterminate
                }
            }
            val sameVal = byValue[value]
            if (sameVal == null) {
                byValue[value] = entry
            } else if (!cc.areEqual(sameVal.term, entry.term)) {
                // LIRA's model equates these two terms, but CC does not yet equate them.
                val eqLit = sharedEqualityLiteral(context, sameVal.term, entry.term, isInt)
                    ?: return ComponentCheck.Indeterminate
                val boolVal = context.boolValue(eqLit ushr 1)
                val positive = (eqLit and 1) == 0
                if (boolVal == null) {
                    if (cc.areDisequal(sameVal.term, entry.term)) {
                        val proof = cc.explainDisequality(sameVal.term, entry.term)
                            ?: return ComponentCheck.Indeterminate
                        val clause = IntArray(proof.size + 1)
                        proof.copyInto(clause)
                        clause[proof.size] = eqLit xor 1
                        return when (val res = context.imply(eqLit xor 1, SearchExplanation(clause))) {
                            ComponentResult.Consistent -> ComponentCheck.Feasible
                            is ComponentResult.Conflict -> ComponentCheck.Infeasible(res.explanation)
                            ComponentResult.Indeterminate -> ComponentCheck.Indeterminate
                        }
                    }
                    pendingSplit = listOf(SearchDecision.Bool(eqLit), SearchDecision.Bool(eqLit xor 1))
                    context.requestPropagation()
                    return ComponentCheck.Feasible
                } else if (boolVal == positive) {
                    // Equality is true on the trail but CC has not merged them yet; let propagation catch up.
                    context.requestPropagation()
                    return ComponentCheck.Feasible
                }
                // If boolVal == !positive (disequality is already asserted), LIRA's check will split/refute it.
            }
        }
        return null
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

    private data class SharedTerm(val term: Int, val liraVar: Int)
    private data class PendingSharedMerge(val termA: Int, val termB: Int, val isInt: Boolean)
    private class LateSharedTerm(val term: Int, val isInt: Boolean, var minSeenLevel: Int)
    private sealed interface RepUndo {
        val level: Int
        val isInt: Boolean

        class Index(override val level: Int, override val isInt: Boolean, val rep: Int) : RepUndo
        class Merge(
            override val level: Int,
            override val isInt: Boolean,
            val repA: Int,
            val repB: Int,
            val movedTerm: Int,
            val previousB: Int,
        ) : RepUndo
    }
}

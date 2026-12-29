package com.eignex.klause.theory.smt

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.LiteralSplitComponent
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.theory.euf.ClassTerms
import com.eignex.klause.theory.euf.CongruenceClosure
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.theory.euf.cancelledAfterStep
import com.eignex.klause.theory.euf.implyProven
import com.eignex.klause.theory.euf.publishAll
import com.eignex.klause.util.pollStop
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

// Coordinates fixed-width bitvector congruence nodes with their bit-blasted Boolean literals.
internal class BitVectorDomainComponent(
    private val cc: CongruenceClosureComponent,
    private val onBoolAllocated: (Int) -> Unit,
    private val completedTruth: CompletedTruth,
) : LiteralSplitComponent(SearchBranchKind.Finite) {
    private var trueLit = -1
    private val entries = ArrayList<BvEntry>()
    private val nodeToEntry = MutableIntObjectMap<BvEntry>()
    private val classNodes = ClassTerms(cc, kinds = 1, owner = this)
    private val sharedEqLiterals = MutableLongIntMap()
    private val pendingClauses = PendingLemmaQueue()
    private val checkByRep = MutableIntObjectMap<Pair<BvEntry, BvKey>>()
    private val checkByValue = HashMap<BvKey, BvEntry>()

    // The clauses that stated the bits of an equality so far.
    var statedClauseCount = 0L
        private set

    fun configure(trueLiteral: Int) {
        trueLit = trueLiteral
    }

    fun register(ccNode: Int, sortId: Int, bits: IntArray) {
        if (nodeToEntry[ccNode] != null) return
        val entry = BvEntry(ccNode, sortId, bits)
        entries.add(entry)
        nodeToEntry.put(ccNode, entry)
        classNodes.register(ccNode, kind = 0)
        context?.requestPropagation()
    }

    fun bitsOf(ccNode: Int): IntArray? = nodeToEntry[ccNode]?.bits

    fun hasPendingClauses(): Boolean = pendingClauses.isNotEmpty()

    private val nothingPending: Boolean get() = pendingClauses.isEmpty() && classNodes.pendingLinks.isEmpty()

    fun flushPendingClauses(ctx: SearchContext): ComponentResult = pendingClauses.flush(ctx)

    // The equality of two words, tied to their bits if one clause or [clauseBudget] of them do that. Otherwise a
    // merge of their classes ties the words that link them, and a leaf ties those whose values and classes disagree.
    fun equalityAtom(ctx: SearchContext, termA: Int, termB: Int, clauseBudget: Long): Int? {
        val stated = termA == termB || definitionClauses(ctx, termA, termB) <= maxOf(clauseBudget, 1L)
        if (stated) return equalityLiteral(ctx, termA, termB)
        return cc.equalityLiteral(ctx, termA, termB)?.also(onBoolAllocated)
    }

    private fun definitionClauses(ctx: SearchContext, termA: Int, termB: Int): Long {
        val bitsA = nodeToEntry[termA]?.bits ?: return 0L
        val bitsB = nodeToEntry[termB]?.bits ?: return 0L
        ctx.executionControls.cancellation.charge(bitsA.size.toLong())
        var clauses = 1L
        for (i in bitsA.indices) {
            val a = bitsA[i]
            val b = bitsB[i]
            if (a == b) continue
            if (a == (b xor 1)) return 1L
            clauses += if (equalityWithConstant(trueLit, a, b) == Lit.NONE) SmtTuning.BV_XOR_CLAUSES + 1L else 1L
        }
        return clauses
    }

    fun equalityLiteral(ctx: SearchContext, termA: Int, termB: Int): Int? {
        if (termA == termB) return trueLit
        val entryA = nodeToEntry[termA] ?: return null
        val entryB = nodeToEntry[termB] ?: return null
        require(entryA.sortId == entryB.sortId) { "bitvector equality sort mismatch" }
        val key = CongruenceClosure.unorderedPair(termA, termB)
        val cached = sharedEqLiterals.getOrDefault(key, -1)
        if (cached >= 0) return cached
        val eqLit = cc.equalityLiteral(ctx, termA, termB) ?: return null
        onBoolAllocated(eqLit)
        val bitsA = entryA.bits
        val bitsB = entryB.bits
        val diffLits = IntArrayList(bitsA.size)
        val newClauses = ArrayList<IntArray>()
        var alwaysFalse = false
        for (i in bitsA.indices) {
            if (ctx.cancelledAfterStep()) return null
            val a = bitsA[i]
            val b = bitsB[i]
            if (a == b) continue
            if (a == (b xor 1)) {
                alwaysFalse = true
                break
            }
            var equal = equalityWithConstant(trueLit, a, b)
            if (equal == Lit.NONE) {
                equal = (ctx.allocateBoolean() ?: return null) shl 1
                onBoolAllocated(equal)
                newClauses.add(intArrayOf(equal xor 1, a xor 1, b))
                newClauses.add(intArrayOf(equal xor 1, a, b xor 1))
                newClauses.add(intArrayOf(equal, a, b))
                newClauses.add(intArrayOf(equal, a xor 1, b xor 1))
            }
            diffLits.add(equal)
        }
        enqueueEqualityClauses(eqLit, alwaysFalse, diffLits, newClauses)
        sharedEqLiterals.put(key, eqLit)
        ctx.requestPropagation()
        return eqLit
    }

    private fun enqueueEqualityClauses(
        eqLit: Int,
        alwaysFalse: Boolean,
        diffLits: IntArrayList,
        newClauses: List<IntArray>,
    ) {
        if (alwaysFalse) {
            state(intArrayOf(eqLit xor 1))
            return
        }
        if (diffLits.size == 0) {
            state(intArrayOf(eqLit))
            return
        }
        for (clause in newClauses) state(clause)
        val conj = IntArray(diffLits.size + 1)
        for (i in 0 until diffLits.size) {
            val d = diffLits[i]
            state(intArrayOf(eqLit xor 1, d))
            conj[i] = d xor 1
        }
        conj[diffLits.size] = eqLit
        state(conj)
    }

    private fun state(clause: IntArray) {
        statedClauseCount++
        pendingClauses.add(clause)
    }

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        return propagate(context)
    }

    override fun retract(decisionLevel: Int) {
        classNodes.pendingLinks.clear()
        clearSplit()
    }

    override fun onRestart(context: SearchContext) {
        classNodes.pendingLinks.clear()
        clearSplit()
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (nothingPending) return ComponentResult.Consistent
        if (context.cancelled()) return ComponentResult.Indeterminate
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed
        val merged = assertClassEqualities(context)
        if (merged !is ComponentResult.Consistent) return merged
        return flushPendingClauses(context)
    }

    override fun check(context: SearchContext): ComponentCheck {
        this.context = context
        if (entries.isEmpty() && nothingPending) return ComponentCheck.Feasible
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
        val ccCheck = cc.check(context)
        if (ccCheck !is ComponentCheck.Feasible) return ccCheck
        val merged = assertClassEqualities(context)
        if (merged !is ComponentResult.Consistent) return merged.toCheck()
        val linked = flushPendingClauses(context)
        if (linked !is ComponentResult.Consistent) return linked.toCheck()
        if (entries.size < 2) return ComponentCheck.Feasible
        return checkArrangement(context)
    }

    // Links every pair the completed words and the classes disagree on, then lets the search propagate once. A split
    // waits until nothing else is left to publish.
    private fun checkArrangement(context: SearchContext): ComponentCheck {
        checkByRep.clear()
        checkByValue.clear()
        clearSplit()
        val published = try {
            publishAll({ entries.size }) { i ->
                val work = entries[i].bits.size
                context.executionControls.cancellation.charge(work.toLong())
                if (context.executionControls.cancellation.pollStop(work)) return ComponentCheck.Indeterminate
                arrange(context, entries[i])
            }
        } finally {
            checkByRep.clear()
            checkByValue.clear()
        }
        if (published != null) {
            clearSplit()
            if (published !is ComponentCheck.Feasible) return published
            val flushed = flushPendingClauses(context)
            if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
        }
        if (published != null || splitPending) context.requestPropagation()
        return ComponentCheck.Feasible
    }

    // Compares a word with the first one of its class, and the first word of a class with the first one of its value.
    // Those links reach every pair without naming each. Answers null when nothing was published.
    private fun arrange(context: SearchContext, entry: BvEntry): ComponentCheck? {
        val value = evalBvKey(entry)
        val rep = cc.representative(entry.ccNode)
        val ofClass = checkByRep[rep]
        if (ofClass != null) {
            return if (ofClass.second == value) null else linkClassMismatch(context, ofClass.first, entry)
        }
        checkByRep.put(rep, entry to value)
        val ofValue = checkByValue[value]
        if (ofValue != null) return linkSameValue(context, ofValue, entry)
        checkByValue[value] = entry
        return null
    }

    private fun linkClassMismatch(context: SearchContext, first: BvEntry, second: BvEntry): ComponentCheck {
        val eqLit = equalityLiteral(context, first.ccNode, second.ccNode)
            ?: return ComponentCheck.Indeterminate
        return classNodes.assertEquality(context, eqLit, first.ccNode, second.ccNode)?.toCheck()
            ?: ComponentCheck.Indeterminate
    }

    private fun linkSameValue(context: SearchContext, first: BvEntry, second: BvEntry): ComponentCheck? {
        val pairKey = CongruenceClosure.unorderedPair(first.ccNode, second.ccNode)
        val alreadyLinked = sharedEqLiterals.getOrDefault(pairKey, -1) >= 0
        val eqLit = equalityLiteral(context, first.ccNode, second.ccNode)
            ?: return ComponentCheck.Indeterminate
        if (!alreadyLinked) return ComponentCheck.Feasible
        val equal = context.litTruth(eqLit)
        if (equal != null) return if (equal) ComponentCheck.Feasible else null
        if (cc.areDisequal(first.ccNode, second.ccNode)) {
            val proof = cc.explainDisequality(first.ccNode, second.ccNode)
                ?: return ComponentCheck.Indeterminate
            return context.implyProven(eqLit xor 1, proof, falsified = false).toCheck()
        }
        if (!splitPending) splitOn(eqLit)
        return null
    }

    private fun assertClassEqualities(ctx: SearchContext): ComponentResult {
        return classNodes.assertLinks(ctx) { link ->
            val eqLit = equalityLiteral(ctx, link.termA, link.termB) ?: return ComponentResult.Indeterminate
            val flushed = flushPendingClauses(ctx)
            if (flushed !is ComponentResult.Consistent) return flushed
            eqLit
        }
    }

    private fun evalBvKey(entry: BvEntry): BvKey {
        val bits = entry.bits
        if (bits.size <= Long.SIZE_BITS) {
            var word = 0L
            for (i in bits.indices) {
                if (completedTruth(bits[i])) word = word or (1L shl i)
            }
            return SmallBvKey(entry.sortId, word)
        }
        val words = LongArray((bits.size + WORD_BITS_MASK) ushr WORD_BITS_SHIFT)
        for (i in bits.indices) {
            if (!completedTruth(bits[i])) continue
            words[i ushr WORD_BITS_SHIFT] = words[i ushr WORD_BITS_SHIFT] or (1L shl (i and WORD_BITS_MASK))
        }
        return LargeBvKey(entry.sortId, words)
    }

    private companion object {
        const val WORD_BITS_SHIFT = 6
        const val WORD_BITS_MASK = Long.SIZE_BITS - 1
    }

    // Reads the completed value of a literal without boxing it.
    fun interface CompletedTruth {
        operator fun invoke(literal: Int): Boolean
    }

    private class BvEntry(val ccNode: Int, val sortId: Int, val bits: IntArray)

    private sealed interface BvKey
    private data class SmallBvKey(val sortId: Int, val word: Long) : BvKey
    private class LargeBvKey(val sortId: Int, val words: LongArray) : BvKey {
        override fun equals(other: Any?): Boolean =
            other is LargeBvKey && sortId == other.sortId && words.contentEquals(other.words)

        override fun hashCode(): Int = 31 * sortId + words.contentHashCode()
    }
}

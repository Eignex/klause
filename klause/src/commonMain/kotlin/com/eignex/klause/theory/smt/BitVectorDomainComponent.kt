package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.theory.LateEntry
import com.eignex.klause.theory.euf.CongruenceClosure
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.theory.euf.implyProven
import com.eignex.klause.theory.retractLate
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

// Coordinates fixed-width bitvector congruence nodes with their bit-blasted Boolean literals.
internal class BitVectorDomainComponent(
    private val cc: CongruenceClosureComponent,
    private val onBoolAllocated: (Int) -> Unit,
) : SearchComponent,
    SearchBrancher,
    SearchBranchProposal {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Finite

    private var trueLit = -1
    private val entries = ArrayList<BvEntry>()
    private val nodeToEntry = MutableIntObjectMap<BvEntry>()
    private val repBvNode = MutableIntIntMap()
    private val repUndoStack = ArrayList<RepUndo>()
    private val lateNodes = ArrayList<LateBvNode>()
    private val sharedEqLiterals = MutableLongIntMap()
    private val pendingClauses = ArrayDeque<IntArray>()
    private val pendingMerges = ArrayList<PendingBvMerge>()
    private val checkByRep = MutableIntObjectMap<Pair<BvEntry, BvKey>>()
    private val checkByValue = HashMap<BvKey, BvEntry>()
    private var pendingSplit: List<SearchDecision.Bool>? = null
    private var context: SearchContext? = null

    private var ccListenersAttached = false

    private fun ensureCcListenersAttached() {
        if (ccListenersAttached) return
        ccListenersAttached = true
        cc.addMergeListener { absorbedRep, survivingRep ->
            if (repBvNode.size == 0) return@addMergeListener
            onClassMerge(absorbedRep, survivingRep, context?.decisionLevel ?: 0)
        }
        cc.addRetractListener { decisionLevel ->
            onCcRetract(decisionLevel)
        }
    }

    fun configure(trueLiteral: Int) {
        trueLit = trueLiteral
    }

    fun register(ccNode: Int, sortId: Int, bits: IntArray) {
        ensureCcListenersAttached()
        if (nodeToEntry[ccNode] != null) return
        val entry = BvEntry(ccNode, sortId, bits)
        entries.add(entry)
        nodeToEntry.put(ccNode, entry)
        val level = context?.decisionLevel ?: 0
        registerNodeInClass(ccNode, level)
        if (level > 0) lateNodes.add(LateBvNode(ccNode, minSeenLevel = level))
        context?.requestPropagation()
    }

    fun bitsOf(ccNode: Int): IntArray? = nodeToEntry[ccNode]?.bits

    fun hasPendingClauses(): Boolean = pendingClauses.isNotEmpty()

    fun flushPendingClauses(ctx: SearchContext): ComponentResult {
        while (pendingClauses.isNotEmpty()) {
            val clause = pendingClauses.first()
            when (val res = ctx.addLemma(SearchExplanation(clause))) {
                ComponentResult.Consistent -> pendingClauses.removeFirst()
                is ComponentResult.Conflict -> {
                    pendingClauses.removeFirst()
                    return res
                }
                ComponentResult.Indeterminate -> return ComponentResult.Indeterminate
            }
        }
        return ComponentResult.Consistent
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
        val falseLit = trueLit xor 1
        val diffLits = IntArrayList(bitsA.size)
        val newClauses = ArrayList<IntArray>()
        var alwaysFalse = false
        for (i in bitsA.indices) {
            ctx.executionControls.cancellation.charge(1L)
            if (ctx.cancelled()) return null
            val a = bitsA[i]
            val b = bitsB[i]
            if (a == b) continue
            if (a == (b xor 1)) {
                alwaysFalse = true
                break
            }
            val d = when {
                a == trueLit -> b
                a == falseLit -> b xor 1
                b == trueLit -> a
                b == falseLit -> a xor 1
                else -> {
                    val v = ctx.allocateBoolean() ?: return null
                    val lit = v shl 1
                    onBoolAllocated(lit)
                    newClauses.add(intArrayOf(lit xor 1, a xor 1, b))
                    newClauses.add(intArrayOf(lit xor 1, a, b xor 1))
                    newClauses.add(intArrayOf(lit, a, b))
                    newClauses.add(intArrayOf(lit, a xor 1, b xor 1))
                    lit
                }
            }
            diffLits.add(d)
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
            pendingClauses.addLast(intArrayOf(eqLit xor 1))
            return
        }
        if (diffLits.size == 0) {
            pendingClauses.addLast(intArrayOf(eqLit))
            return
        }
        for (clause in newClauses) pendingClauses.addLast(clause)
        val conj = IntArray(diffLits.size + 1)
        for (i in 0 until diffLits.size) {
            val d = diffLits[i]
            pendingClauses.addLast(intArrayOf(eqLit xor 1, d))
            conj[i] = d xor 1
        }
        conj[diffLits.size] = eqLit
        pendingClauses.addLast(conj)
    }

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        return propagate(context)
    }

    override fun retract(decisionLevel: Int) {
        pendingMerges.clear()
        pendingSplit = null
    }

    override fun onRestart(context: SearchContext) {
        pendingMerges.clear()
        pendingSplit = null
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (pendingClauses.isEmpty() && pendingMerges.isEmpty()) return ComponentResult.Consistent
        if (context.cancelled()) return ComponentResult.Indeterminate
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed
        val merged = drainPendingMerges(context)
        if (merged !is ComponentResult.Consistent) return merged
        return flushPendingClauses(context)
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        val split = pendingSplit ?: return null
        pendingSplit = null
        return split.takeIf { context.boolValue(it[0].literal ushr 1) == null }
    }

    override fun check(context: SearchContext): ComponentCheck {
        this.context = context
        if (entries.isEmpty() && pendingClauses.isEmpty() && pendingMerges.isEmpty()) return ComponentCheck.Feasible
        if (context.cancelled()) return ComponentCheck.Indeterminate
        when (val flushed = flushPendingClauses(context)) {
            ComponentResult.Consistent -> Unit
            is ComponentResult.Conflict -> return ComponentCheck.Infeasible(flushed.explanation)
            ComponentResult.Indeterminate -> return ComponentCheck.Indeterminate
        }
        val ccCheck = cc.check(context)
        if (ccCheck !is ComponentCheck.Feasible) return ccCheck
        when (val merged = drainPendingMerges(context)) {
            ComponentResult.Consistent -> Unit
            is ComponentResult.Conflict -> return ComponentCheck.Infeasible(merged.explanation)
            ComponentResult.Indeterminate -> return ComponentCheck.Indeterminate
        }
        when (val flushed = flushPendingClauses(context)) {
            ComponentResult.Consistent -> Unit
            is ComponentResult.Conflict -> return ComponentCheck.Infeasible(flushed.explanation)
            ComponentResult.Indeterminate -> return ComponentCheck.Indeterminate
        }
        if (entries.isEmpty()) return ComponentCheck.Feasible
        if (findUnassignedBit(context)) return ComponentCheck.Feasible
        if (entries.size < 2) return ComponentCheck.Feasible
        return checkArrangement(context)
    }

    private fun findUnassignedBit(context: SearchContext): Boolean {
        for (i in entries.indices) {
            val bits = entries[i].bits
            for (k in bits.indices) {
                val lit = bits[k]
                if (context.boolValue(lit ushr 1) == null) {
                    pendingSplit = listOf(SearchDecision.Bool(lit), SearchDecision.Bool(lit xor 1))
                    context.requestPropagation()
                    return true
                }
            }
        }
        return false
    }

    private fun checkArrangement(context: SearchContext): ComponentCheck {
        checkByRep.clear()
        checkByValue.clear()
        try {
            for (i in entries.indices) {
                context.executionControls.cancellation.charge(1L)
                if (context.cancelled()) return ComponentCheck.Indeterminate
                val entry = entries[i]
                val value = evalBvKey(context, entry)
                val rep = cc.representative(entry.ccNode)
                val existingRep = checkByRep[rep]
                if (existingRep == null) {
                    checkByRep.put(rep, entry to value)
                } else if (existingRep.second != value) {
                    return reconcileSameClassMismatch(context, existingRep.first, entry)
                }
                val sameVal = checkByValue[value]
                if (sameVal == null) {
                    checkByValue[value] = entry
                } else if (!cc.areEqual(sameVal.ccNode, entry.ccNode)) {
                    return reconcileSameValueSplit(context, sameVal, entry)
                }
            }
            return ComponentCheck.Feasible
        } finally {
            checkByRep.clear()
            checkByValue.clear()
        }
    }

    private fun reconcileSameClassMismatch(
        context: SearchContext,
        first: BvEntry,
        second: BvEntry,
    ): ComponentCheck {
        val eqLit = equalityLiteral(context, first.ccNode, second.ccNode)
            ?: return ComponentCheck.Indeterminate
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
        val assigned = context.boolValue(eqLit ushr 1)
        val positive = (eqLit and 1) == 0
        if (assigned == positive) {
            context.requestPropagation()
            return ComponentCheck.Feasible
        }
        val proof = cc.explainEquality(first.ccNode, second.ccNode) ?: return ComponentCheck.Indeterminate
        return context.implyProven(eqLit, proof, falsified = assigned != null).toCheck()
    }

    private fun reconcileSameValueSplit(
        context: SearchContext,
        first: BvEntry,
        second: BvEntry,
    ): ComponentCheck {
        val pairKey = CongruenceClosure.unorderedPair(first.ccNode, second.ccNode)
        val alreadyLinked = sharedEqLiterals.getOrDefault(pairKey, -1) >= 0
        val eqLit = equalityLiteral(context, first.ccNode, second.ccNode)
            ?: return ComponentCheck.Indeterminate
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
        if (!alreadyLinked) {
            context.requestPropagation()
            return ComponentCheck.Feasible
        }
        val boolVal = context.boolValue(eqLit ushr 1)
        val positive = (eqLit and 1) == 0
        if (boolVal == null) {
            if (cc.areDisequal(first.ccNode, second.ccNode)) {
                val proof = cc.explainDisequality(first.ccNode, second.ccNode)
                    ?: return ComponentCheck.Indeterminate
                val diseqLit = eqLit xor 1
                return context.imply(diseqLit, SearchExplanation(proof + diseqLit)).toCheck()
            }
            pendingSplit = listOf(SearchDecision.Bool(eqLit), SearchDecision.Bool(eqLit xor 1))
            context.requestPropagation()
            return ComponentCheck.Feasible
        }
        if (boolVal == positive) context.requestPropagation()
        return ComponentCheck.Feasible
    }

    private fun drainPendingMerges(ctx: SearchContext): ComponentResult {
        var idx = 0
        while (idx < pendingMerges.size) {
            if (ctx.cancelled()) {
                pendingMerges.clear()
                return ComponentResult.Indeterminate
            }
            val merge = pendingMerges[idx++]
            if (!cc.areEqual(merge.nodeA, merge.nodeB)) continue
            val eqLit = equalityLiteral(ctx, merge.nodeA, merge.nodeB) ?: run {
                pendingMerges.clear()
                return ComponentResult.Indeterminate
            }
            val flushed = flushPendingClauses(ctx)
            if (flushed !is ComponentResult.Consistent) {
                pendingMerges.clear()
                return flushed
            }
            val assigned = ctx.boolValue(eqLit ushr 1)
            val positive = (eqLit and 1) == 0
            if (assigned == positive) continue
            val proof = cc.explainEquality(merge.nodeA, merge.nodeB) ?: continue
            val res = ctx.implyProven(eqLit, proof, falsified = assigned != null)
            if (res !is ComponentResult.Consistent) {
                pendingMerges.clear()
                return res
            }
        }
        pendingMerges.clear()
        return ComponentResult.Consistent
    }

    private fun registerNodeInClass(node: Int, level: Int) {
        val rep = cc.representative(node)
        val existing = repBvNode.getOrDefault(rep, -1)
        if (existing < 0) {
            repBvNode.put(rep, node)
            if (level > 0) repUndoStack.add(RepUndo.Index(level, rep))
        } else if (existing != node) {
            pendingMerges.add(PendingBvMerge(existing, node))
        }
    }

    private fun onClassMerge(absorbedRep: Int, survivingRep: Int, level: Int) {
        val nodeA = repBvNode.getOrDefault(absorbedRep, -1)
        if (nodeA < 0) return
        val nodeB = repBvNode.getOrDefault(survivingRep, -1)
        if (nodeB >= 0) {
            if (nodeA != nodeB) pendingMerges.add(PendingBvMerge(nodeA, nodeB))
            repBvNode.remove(absorbedRep)
            repUndoStack.add(RepUndo.Merge(level, absorbedRep, survivingRep, nodeA, nodeB))
        } else {
            repBvNode.remove(absorbedRep)
            repBvNode.put(survivingRep, nodeA)
            repUndoStack.add(RepUndo.Merge(level, absorbedRep, survivingRep, nodeA, -1))
        }
    }

    private fun onCcRetract(decisionLevel: Int) {
        pendingMerges.clear()
        pendingSplit = null
        while (repUndoStack.isNotEmpty() && repUndoStack.last().level > decisionLevel) {
            when (val undo = repUndoStack.removeAt(repUndoStack.lastIndex)) {
                is RepUndo.Index -> repBvNode.remove(undo.rep)
                is RepUndo.Merge -> {
                    if (undo.previousB < 0) {
                        repBvNode.remove(undo.repB)
                    } else {
                        repBvNode.put(undo.repB, undo.previousB)
                    }
                    repBvNode.put(undo.repA, undo.movedNode)
                }
            }
        }
        lateNodes.retractLate(decisionLevel) { registerNodeInClass(it.node, decisionLevel) }
    }

    private fun evalBvKey(ctx: SearchContext, entry: BvEntry): BvKey {
        val bits = entry.bits
        if (bits.size <= Long.SIZE_BITS) {
            var word = 0L
            for (i in bits.indices) {
                val lit = bits[i]
                val assigned = ctx.boolValue(lit ushr 1) ?: false
                val truth = if ((lit and 1) == 0) assigned else !assigned
                if (truth) word = word or (1L shl i)
            }
            return SmallBvKey(entry.sortId, word)
        }
        val words = LongArray((bits.size + WORD_BITS_MASK) ushr WORD_BITS_SHIFT)
        for (i in bits.indices) {
            val lit = bits[i]
            val assigned = ctx.boolValue(lit ushr 1) ?: false
            val truth = if ((lit and 1) == 0) assigned else !assigned
            if (truth) words[i ushr WORD_BITS_SHIFT] = words[i ushr WORD_BITS_SHIFT] or (1L shl (i and WORD_BITS_MASK))
        }
        return LargeBvKey(entry.sortId, words)
    }

    private companion object {
        const val WORD_BITS_SHIFT = 6
        const val WORD_BITS_MASK = Long.SIZE_BITS - 1
    }

    private class BvEntry(val ccNode: Int, val sortId: Int, val bits: IntArray)
    private data class PendingBvMerge(val nodeA: Int, val nodeB: Int)
    private class LateBvNode(val node: Int, override var minSeenLevel: Int) : LateEntry
    private sealed interface RepUndo {
        val level: Int
        class Index(override val level: Int, val rep: Int) : RepUndo
        class Merge(
            override val level: Int,
            val repA: Int,
            val repB: Int,
            val movedNode: Int,
            val previousB: Int,
        ) : RepUndo
    }

    private sealed interface BvKey
    private data class SmallBvKey(val sortId: Int, val word: Long) : BvKey
    private class LargeBvKey(val sortId: Int, val words: LongArray) : BvKey {
        override fun equals(other: Any?): Boolean =
            other is LargeBvKey && sortId == other.sortId && words.contentEquals(other.words)

        override fun hashCode(): Int = 31 * sortId + words.contentHashCode()
    }
}

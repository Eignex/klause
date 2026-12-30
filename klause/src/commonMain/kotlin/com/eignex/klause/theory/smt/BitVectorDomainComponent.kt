package com.eignex.klause.theory.smt

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.LiteralSplitComponent
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.theory.euf.ClassTerms
import com.eignex.klause.theory.euf.CongruenceClosure
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.theory.euf.cancelledAfterStep
import com.eignex.klause.theory.euf.implyProven
import com.eignex.klause.util.pollStop
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

// Coordinates fixed-width bitvector congruence nodes with their bit-blasted Boolean literals.
internal class BitVectorDomainComponent(
    private val cc: CongruenceClosureComponent,
    private val onBoolAllocated: (Int) -> Unit,
    private val remainingEagerClauses: () -> Long,
    private val completedTruth: CompletedTruth,
) : LiteralSplitComponent(SearchBranchKind.Finite) {
    private var trueLit = -1
    private val entries = ArrayList<BvEntry>()
    private val nodeToEntry = MutableIntObjectMap<BvEntry>()
    private val classNodes = ClassTerms(cc, kinds = 1, owner = this)
    private val sharedEqLiterals = MutableLongIntMap()
    private val pairViolations = MutableLongIntMap()
    private val pendingClauses = PendingLemmaQueue()
    private val checkByRep = MutableIntObjectMap<Pair<BvEntry, BvKey>>()
    private val checkByValue = HashMap<BvKey, BvEntry>()

    // The clauses and literals that stated the bits of an equality so far.
    var statedClauseCount = 0L
        private set
    private var statedLiteralCount = 0L
    private var arrangementViolations = 0L
    private var arrangementBlastedClauses = 0L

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

    // The equality of two words, tied to their bits if already linked or within the eager clause budget.
    // Otherwise congruence closure tracks the equality and bit clauses are emitted on demand when classes
    // or values disagree.
    fun equalityAtom(ctx: SearchContext, termA: Int, termB: Int): Int? {
        if (termA == termB) return trueLit
        val key = CongruenceClosure.unorderedPair(termA, termB)
        val cached = sharedEqLiterals.getOrDefault(key, -1)
        if (cached >= 0) return cached
        if (definitionClauses(ctx, termA, termB) <= maxOf(remainingEagerClauses(), 1L)) {
            return equalityLiteral(ctx, termA, termB)
        }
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
        statedLiteralCount += clause.size.toLong()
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

    // Reconciles completed bitvector values against congruence classes within a per-check literal budget,
    // prioritizing assigned conflicts and class/disequality violations before requesting a single split.
    private fun checkArrangement(context: SearchContext): ComponentCheck {
        checkByRep.clear()
        checkByValue.clear()
        clearSplit()
        val pass = ArrangementPass(statedLiteralCount)
        try {
            var i = 0
            while (i < entries.size) {
                val entry = entries[i++]
                val work = entry.bits.size
                context.executionControls.cancellation.charge(work.toLong())
                if (context.executionControls.cancellation.pollStop(work)) return ComponentCheck.Indeterminate
                val terminal = pass.visit(context, entry)
                if (terminal != null) return terminal
                if (pass.budgetExhausted()) break
            }
        } finally {
            checkByRep.clear()
            checkByValue.clear()
        }
        if (pass.published) {
            clearSplit()
            val flushed = flushPendingClauses(context)
            if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
            context.requestPropagation()
            return ComponentCheck.Feasible
        }
        val first = pass.splitFirst ?: return ComponentCheck.Feasible
        return enqueueArrangementSplit(context, first, checkNotNull(pass.splitSecond))
    }

    private inner class ArrangementPass(private val literalsBefore: Long) {
        var published = false
        var splitFirst: BvEntry? = null
        var splitSecond: BvEntry? = null
        private var splitScore = -1
        private var violatedArrangement = false
        private var blastedThisCheck = false

        fun budgetExhausted(): Boolean =
            published && statedLiteralCount - literalsBefore >= SmtTuning.BV_ARRANGEMENT_CHECK_LITERAL_BUDGET

        // Returns a non-Feasible terminal result to abort the pass, or null to keep scanning.
        fun visit(context: SearchContext, entry: BvEntry): ComponentCheck? {
            val value = evalBvKey(entry)
            val rep = cc.representative(entry.ccNode)
            val ofClass = checkByRep[rep]
            if (ofClass != null) {
                if (ofClass.second == value) return null
                val res = handleClassMismatch(context, ofClass.first, entry, published, literalsBefore) ?: return null
                if (res !is ComponentCheck.Feasible) return res
                published = true
                return null
            }
            checkByRep.put(rep, entry to value)
            val ofValue = checkByValue[value]
            if (ofValue == null) {
                checkByValue[value] = entry
                return null
            }
            return visitSameValue(context, ofValue, entry)
        }

        private fun visitSameValue(context: SearchContext, first: BvEntry, second: BvEntry): ComponentCheck? {
            val pairKey = CongruenceClosure.unorderedPair(first.ccNode, second.ccNode)
            val cachedEq = sharedEqLiterals.getOrDefault(pairKey, -1)
            val disequal = cc.areDisequalOrNull(first.ccNode, second.ccNode)
                ?: return ComponentCheck.Indeterminate
            if (cachedEq >= 0) return visitLinkedSameValue(context, first, second, cachedEq, disequal)
            if (!disequal) {
                recordSplitCandidate(context, first, second)
                return null
            }
            if (budgetExhausted() && !allBitsAssigned(context, first, second)) return null
            if (!violatedArrangement) {
                violatedArrangement = true
                arrangementViolations++
            }
            val outcome = handleDisequalSameValue(context, first, second, pairKey, blastedThisCheck)
            if (outcome.blasted) blastedThisCheck = true
            if (outcome.check !is ComponentCheck.Feasible) return outcome.check
            published = true
            return null
        }

        private fun visitLinkedSameValue(
            context: SearchContext,
            first: BvEntry,
            second: BvEntry,
            eqLit: Int,
            disequal: Boolean,
        ): ComponentCheck? {
            val equal = context.litTruth(eqLit)
            if (equal == true) {
                published = true
                return null
            }
            if (equal == false) return null
            if (disequal) {
                val proof = cc.explainDisequality(first.ccNode, second.ccNode)
                    ?: return ComponentCheck.Indeterminate
                val implied = context.implyProven(eqLit xor 1, proof, falsified = false).toCheck()
                if (implied !is ComponentCheck.Feasible) return implied
                published = true
                return null
            }
            if (splitScore < SPLIT_LINKED) {
                splitFirst = first
                splitSecond = second
                splitScore = SPLIT_LINKED
            }
            return null
        }

        private fun recordSplitCandidate(context: SearchContext, first: BvEntry, second: BvEntry) {
            if (splitScore >= SPLIT_BOTH_ASSIGNED) return
            var score = 0
            if (hasAssignedBit(context, first)) score++
            if (hasAssignedBit(context, second)) score++
            if (score > splitScore) {
                splitFirst = first
                splitSecond = second
                splitScore = score
            }
        }
    }

    private fun handleClassMismatch(
        context: SearchContext,
        first: BvEntry,
        second: BvEntry,
        alreadyPublished: Boolean,
        literalsBefore: Long,
    ): ComponentCheck? {
        val pairKey = CongruenceClosure.unorderedPair(first.ccNode, second.ccNode)
        val cached = sharedEqLiterals.getOrDefault(pairKey, -1)
        if (cached >= 0) {
            return classNodes.assertEquality(context, cached, first.ccNode, second.ccNode)?.toCheck()
                ?: ComponentCheck.Indeterminate
        }
        val conflictBit = findAssignedMismatchBit(context, first.bits, second.bits)
        val withinPerCheckBudget = !alreadyPublished ||
            statedLiteralCount - literalsBefore < SmtTuning.BV_ARRANGEMENT_CHECK_LITERAL_BUDGET
        if (conflictBit < 0 && withinPerCheckBudget &&
            definitionClauses(context, first.ccNode, second.ccNode) <= maxOf(remainingEagerClauses(), 1L)
        ) {
            val eqLit = equalityLiteral(context, first.ccNode, second.ccNode) ?: return ComponentCheck.Indeterminate
            return classNodes.assertEquality(context, eqLit, first.ccNode, second.ccNode)?.toCheck()
                ?: ComponentCheck.Indeterminate
        }
        if (conflictBit < 0 && !withinPerCheckBudget) return null
        val eqLit = cc.equalityLiteral(context, first.ccNode, second.ccNode)?.also(onBoolAllocated)
            ?: return ComponentCheck.Indeterminate
        val asserted = classNodes.assertEquality(context, eqLit, first.ccNode, second.ccNode)
            ?: return ComponentCheck.Indeterminate
        if (asserted !is ComponentResult.Consistent) return asserted.toCheck()
        if (conflictBit >= 0) {
            val a = first.bits[conflictBit]
            val b = second.bits[conflictBit]
            return ComponentCheck.Infeasible(SearchExplanation(bitImplicationClause(eqLit, a, b, completedTruth(a))))
        }
        var emitted = false
        for (i in first.bits.indices) {
            val a = first.bits[i]
            val b = second.bits[i]
            val aVal = completedTruth(a)
            if (aVal == completedTruth(b)) continue
            state(bitImplicationClause(eqLit, a, b, aVal))
            emitted = true
            if (statedLiteralCount - literalsBefore >= SmtTuning.BV_ARRANGEMENT_CHECK_LITERAL_BUDGET) break
        }
        return if (emitted) ComponentCheck.Feasible else null
    }

    private fun handleDisequalSameValue(
        context: SearchContext,
        first: BvEntry,
        second: BvEntry,
        pairKey: Long,
        blastedThisCheck: Boolean,
    ): DisequalOutcome {
        val eqLit = cc.equalityLiteral(context, first.ccNode, second.ccNode)?.also(onBoolAllocated)
            ?: return DisequalOutcome(ComponentCheck.Indeterminate, blasted = false)
        val truth = context.litTruth(eqLit)
        if (truth != false) {
            val proof = cc.explainDisequality(first.ccNode, second.ccNode)
                ?: return DisequalOutcome(ComponentCheck.Indeterminate, blasted = false)
            val implied = context.implyProven(eqLit xor 1, proof, falsified = truth == true)
            if (implied !is ComponentResult.Consistent) {
                return DisequalOutcome(implied.toCheck(), blasted = false)
            }
        }
        val defClauses = definitionClauses(context, first.ccNode, second.ccNode)
        if (defClauses <= maxOf(remainingEagerClauses(), 1L)) {
            if (equalityLiteral(context, first.ccNode, second.ccNode) == null) {
                return DisequalOutcome(ComponentCheck.Indeterminate, blasted = false)
            }
            return DisequalOutcome(ComponentCheck.Feasible, blasted = false)
        }
        val count = pairViolations.getOrDefault(pairKey, 0) + 1
        pairViolations.put(pairKey, count)
        if (!blastedThisCheck && count >= SmtTuning.LAZY_BV_BLAST_THRESHOLD) {
            val available = (earnedArrangementBlastBudget() - arrangementBlastedClauses).coerceAtLeast(0L)
            if (defClauses <= available) {
                val before = statedClauseCount
                if (equalityLiteral(context, first.ccNode, second.ccNode) == null) {
                    return DisequalOutcome(ComponentCheck.Indeterminate, blasted = false)
                }
                arrangementBlastedClauses += statedClauseCount - before
                return DisequalOutcome(ComponentCheck.Feasible, blasted = true)
            }
        }
        val clause = pointRefutationClause(eqLit, first.bits, second.bits)
        if (clause.all { context.litTruth(it) == false }) {
            return DisequalOutcome(ComponentCheck.Infeasible(SearchExplanation(clause)), blasted = false)
        }
        state(clause)
        return DisequalOutcome(ComponentCheck.Feasible, blasted = false)
    }

    private fun enqueueArrangementSplit(
        context: SearchContext,
        first: BvEntry,
        second: BvEntry,
    ): ComponentCheck {
        val pairKey = CongruenceClosure.unorderedPair(first.ccNode, second.ccNode)
        val cached = sharedEqLiterals.getOrDefault(pairKey, -1)
        val eqLit = if (cached >= 0) {
            cached
        } else {
            cc.equalityLiteral(context, first.ccNode, second.ccNode)?.also(onBoolAllocated)
                ?: return ComponentCheck.Indeterminate
        }
        val equal = context.litTruth(eqLit)
        if (equal == true) {
            context.requestPropagation()
            return ComponentCheck.Feasible
        }
        if (equal == false) {
            if (cached >= 0) return ComponentCheck.Feasible
            arrangementViolations++
            val outcome = handleDisequalSameValue(context, first, second, pairKey, blastedThisCheck = false)
            if (outcome.check !is ComponentCheck.Feasible) return outcome.check
            val flushed = flushPendingClauses(context)
            if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
            context.requestPropagation()
            return ComponentCheck.Feasible
        }
        splitOn(eqLit)
        context.requestPropagation()
        return ComponentCheck.Feasible
    }

    private fun assertClassEqualities(ctx: SearchContext): ComponentResult {
        return classNodes.assertLinks(ctx) { link ->
            val key = CongruenceClosure.unorderedPair(link.termA, link.termB)
            val cached = sharedEqLiterals.getOrDefault(key, -1)
            val eqLit = when {
                cached >= 0 -> cached
                definitionClauses(ctx, link.termA, link.termB) <= maxOf(remainingEagerClauses(), 1L) ->
                    equalityLiteral(ctx, link.termA, link.termB) ?: return ComponentResult.Indeterminate
                else -> {
                    val lit = cc.equalityLiteral(ctx, link.termA, link.termB)
                        ?: return ComponentResult.Indeterminate
                    onBoolAllocated(lit)
                    val bitsA = nodeToEntry[link.termA]?.bits
                    val bitsB = nodeToEntry[link.termB]?.bits
                    if (bitsA != null && bitsB != null) {
                        val bit = findAssignedMismatchBit(ctx, bitsA, bitsB)
                        if (bit >= 0) {
                            val aVal = checkNotNull(assignedTruth(ctx, bitsA[bit]))
                            state(bitImplicationClause(lit, bitsA[bit], bitsB[bit], aVal))
                        }
                    }
                    lit
                }
            }
            val flushed = flushPendingClauses(ctx)
            if (flushed !is ComponentResult.Consistent) return flushed
            eqLit
        }
    }

    private fun findAssignedMismatchBit(context: SearchContext, bitsA: IntArray, bitsB: IntArray): Int {
        for (i in bitsA.indices) {
            val aVal = assignedTruth(context, bitsA[i]) ?: continue
            val bVal = assignedTruth(context, bitsB[i]) ?: continue
            if (aVal != bVal) return i
        }
        return -1
    }

    // Sound clause for `eqLit => (a == b)` falsified when `a` has truth [aVal] and `b` has truth `!aVal`.
    private fun bitImplicationClause(eqLit: Int, a: Int, b: Int, aVal: Boolean): IntArray {
        if (a == (b xor 1)) return intArrayOf(eqLit xor 1)
        val falseLit = trueLit xor 1
        val litA = if (aVal) (a xor 1) else a
        val litB = if (aVal) b else (b xor 1)
        return when {
            litA == falseLit && litB == falseLit -> intArrayOf(eqLit xor 1)
            litA == falseLit -> intArrayOf(eqLit xor 1, litB)
            litB == falseLit -> intArrayOf(eqLit xor 1, litA)
            else -> intArrayOf(eqLit xor 1, litA, litB)
        }
    }

    // Sound point-refutation clause `(A == v && B == v) => (A == B)` at the current completed assignment.
    private fun pointRefutationClause(eqLit: Int, bitsA: IntArray, bitsB: IntArray): IntArray {
        val falseLit = trueLit xor 1
        val seen = IntHashSet()
        val clause = IntArrayList()
        seen.add(eqLit)
        clause.add(eqLit)
        for (i in bitsA.indices) {
            val a = bitsA[i]
            val b = bitsB[i]
            if (a == b) continue
            val value = completedTruth(a)
            val negA = if (value) (a xor 1) else a
            val negB = if (value) (b xor 1) else b
            if (negA != falseLit && seen.add(negA)) clause.add(negA)
            if (negB != falseLit && seen.add(negB)) clause.add(negB)
        }
        return clause.toIntArray()
    }

    private fun assignedTruth(context: SearchContext, lit: Int): Boolean? = when (lit) {
        trueLit -> true
        trueLit xor 1 -> false
        else -> context.litTruth(lit)
    }

    private fun hasAssignedBit(context: SearchContext, entry: BvEntry): Boolean {
        val falseLit = trueLit xor 1
        for (lit in entry.bits) {
            if (lit == trueLit || lit == falseLit || context.boolValue(lit ushr 1) != null) return true
        }
        return false
    }

    private fun allBitsAssigned(context: SearchContext, first: BvEntry, second: BvEntry): Boolean {
        val falseLit = trueLit xor 1
        for (i in first.bits.indices) {
            val a = first.bits[i]
            val b = second.bits[i]
            if (a == b) continue
            if (a != trueLit && a != falseLit && context.boolValue(a ushr 1) == null) return false
            if (b != trueLit && b != falseLit && context.boolValue(b ushr 1) == null) return false
        }
        return true
    }

    private fun earnedArrangementBlastBudget(): Long {
        val perConflict = SmtTuning.LAZY_BV_BLAST_CLAUSES_PER_CONFLICT
        return if (arrangementViolations >= Long.MAX_VALUE / perConflict) {
            Long.MAX_VALUE
        } else {
            arrangementViolations * perConflict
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
        const val SPLIT_BOTH_ASSIGNED = 2
        const val SPLIT_LINKED = 3
    }

    private class DisequalOutcome(val check: ComponentCheck, val blasted: Boolean)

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

package com.eignex.klause.theory.smt

import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.BitVectorGates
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
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal enum class LazyBvOpKind(
    val commutative: Boolean,
    val predicate: Boolean = false,
    val unary: Boolean = false,
    val ternary: Boolean = false,
) {
    MUL(commutative = true),
    UDIV(commutative = false),
    UREM(commutative = false),
    SDIV(commutative = false),
    SREM(commutative = false),
    SMOD(commutative = false),
    UMULO(commutative = true, predicate = true),
    SMULO(commutative = true, predicate = true),
    SHL(commutative = false),
    LSHR(commutative = false),
    ASHR(commutative = false),
    ADD(commutative = true),
    SUB(commutative = false),
    NEG(commutative = false, unary = true),
    AND(commutative = true),
    OR(commutative = true),
    XOR(commutative = true),
    ITE(commutative = false, ternary = true),
    COMP(commutative = true, predicate = true),
    REDOR(commutative = false, predicate = true, unary = true),
    REDAND(commutative = false, predicate = true, unary = true),
    ULT(commutative = false, predicate = true),
    SLT(commutative = false, predicate = true),
    NEGO(commutative = false, predicate = true, unary = true),
    UADDO(commutative = true, predicate = true),
    SADDO(commutative = true, predicate = true),
    SSUBO(commutative = false, predicate = true),
    SDIVO(commutative = false, predicate = true),
}

/**
 * On-demand lazy bit-blasting component for deferred bitvector word operations (wide nonlinear
 * arithmetic, wide variable shifts, and general word operations past
 * [SmtTuning.EAGER_BV_CLAUSE_BUDGET]) in [SmtTermSession].
 *
 * Avoids emitting unbounded permanent clause blowups during lowering by keeping heavy or
 * over-budget operations abstract until a leaf candidate model is checked with exact bitvector
 * arithmetic. Spurious leaf models are refuted via sound CDCL conflict clauses, and entries that
 * repeatedly conflict are bit-blasted on demand once accumulated conflict work funds their circuit
 * size ([SmtTuning.LAZY_BV_BLAST_CLAUSES_PER_CONFLICT]).
 */
internal class IncrementalBitVectorOpComponent(
    private val onBoolAllocated: (Int) -> Unit,
) : SearchComponent,
    SearchBrancher,
    SearchBranchProposal {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Finite

    private var trueLit = -1
    private val entries = ArrayList<LazyOpEntry>()
    private val entryByKey = HashMap<OpKey, LazyOpEntry>()
    private val pendingClauses = ArrayDeque<IntArray>()
    private var pendingBlast: PendingBlast? = null
    private var pendingSplit: List<SearchDecision.Bool>? = null
    private var totalBlastedClauses = 0L
    private var totalViolations = 0L
    private var context: SearchContext? = null

    val blastedClauseCount: Long get() = totalBlastedClauses

    fun configure(trueLiteral: Int) {
        trueLit = trueLiteral
    }

    fun hasPendingClauses(): Boolean = pendingBlast != null || pendingClauses.isNotEmpty()

    fun registerOp(
        kind: LazyBvOpKind,
        lhs: IntArray,
        rhs: IntArray = EMPTY_INT_ARRAY,
        condLit: Int = -1,
        allocateLit: () -> Int,
    ): IntArray {
        val (canonLhs, canonRhs) = if (kind.commutative && !kind.unary && compareBits(lhs, rhs) > 0) {
            rhs to lhs
        } else {
            lhs to rhs
        }
        val key = OpKey(kind, condLit, canonLhs.toList(), canonRhs.toList())
        entryByKey[key]?.let { return it.result }
        val resultWidth = if (kind.predicate) 1 else canonLhs.size
        val result = IntArray(resultWidth) { allocateLit() }
        val entry = LazyOpEntry(
            kind = kind,
            lhs = canonLhs.copyOf(),
            rhs = if (canonRhs.isEmpty()) EMPTY_INT_ARRAY else canonRhs.copyOf(),
            condLit = condLit,
            result = result,
        )
        entries.add(entry)
        entryByKey[key] = entry
        if (kind == LazyBvOpKind.MUL && canonLhs.isNotEmpty()) {
            // Bit 0 of a product is simply `lhs[0] & rhs[0]`; emitting 3 clauses propagates parity immediately.
            emitAndEquivalence(result[0], canonLhs[0], canonRhs[0], pendingClauses::addLast)
        }
        context?.requestPropagation()
        return result
    }

    fun flushPendingClauses(ctx: SearchContext): ComponentResult {
        if (pendingBlast != null) {
            when (commitPendingBlast(ctx)) {
                BlastOutcome.BLASTED, BlastOutcome.SKIPPED -> Unit
                BlastOutcome.CANCELLED -> return ComponentResult.Indeterminate
            }
        }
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

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        return flushPendingClauses(context)
    }

    override fun retract(decisionLevel: Int) {
        pendingSplit = null
    }

    override fun onRestart(context: SearchContext) {
        pendingSplit = null
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (pendingBlast == null && pendingClauses.isEmpty()) return ComponentResult.Consistent
        if (context.cancelled()) return ComponentResult.Indeterminate
        return flushPendingClauses(context)
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        val split = pendingSplit ?: return null
        pendingSplit = null
        return split.takeIf { context.boolValue(it[0].literal ushr 1) == null }
    }

    override fun check(context: SearchContext): ComponentCheck {
        this.context = context
        if (entries.isEmpty() && pendingBlast == null && pendingClauses.isEmpty()) return ComponentCheck.Feasible
        if (context.cancelled()) return ComponentCheck.Indeterminate
        when (val flushed = flushPendingClauses(context)) {
            ComponentResult.Consistent -> Unit
            is ComponentResult.Conflict -> return ComponentCheck.Infeasible(flushed.explanation)
            ComponentResult.Indeterminate -> return ComponentCheck.Indeterminate
        }
        if (entries.isEmpty()) return ComponentCheck.Feasible

        for (i in entries.indices) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val entry = entries[i]
            if (entry.blasted) continue
            checkEntry(context, entry)?.let { return it }
        }
        return ComponentCheck.Feasible
    }

    private fun checkEntry(context: SearchContext, entry: LazyOpEntry): ComponentCheck? = when (entry.kind) {
        LazyBvOpKind.AND, LazyBvOpKind.OR, LazyBvOpKind.XOR -> checkBitwiseEntry(context, entry)
        LazyBvOpKind.ITE -> checkIteEntry(context, entry)
        LazyBvOpKind.COMP -> checkCompEntry(context, entry)
        LazyBvOpKind.REDOR, LazyBvOpKind.REDAND -> checkReductionEntry(context, entry)
        else -> checkArithmeticEntry(context, entry)
    }

    private fun checkBitwiseEntry(context: SearchContext, entry: LazyOpEntry): ComponentCheck? {
        val lhs = entry.lhs
        val rhs = entry.rhs
        val result = entry.result
        for (i in lhs.indices) {
            val aLit = lhs[i]
            val bLit = rhs[i]
            val rLit = result[i]
            val aVal = assignedTruth(context, aLit)
            val bVal = assignedTruth(context, bLit)
            val rVal = assignedTruth(context, rLit)
            val aEff = aVal ?: false
            val bEff = bVal ?: false
            val rEff = rVal ?: false
            val exp = when (entry.kind) {
                LazyBvOpKind.AND -> aEff && bEff
                LazyBvOpKind.OR -> aEff || bEff
                LazyBvOpKind.XOR -> aEff != bEff
                else -> error("unexpected bitwise kind ${entry.kind}")
            }
            if (rEff == exp) continue

            if (entry.kind == LazyBvOpKind.AND && rVal == true) {
                if (aVal == false) return reportBitwiseConflict(context, entry, aLit, false, -1, false, rLit, false)
                if (bVal == false) return reportBitwiseConflict(context, entry, -1, false, bLit, false, rLit, false)
            } else if (entry.kind == LazyBvOpKind.OR && rVal == false) {
                if (aVal == true) return reportBitwiseConflict(context, entry, aLit, true, -1, false, rLit, true)
                if (bVal == true) return reportBitwiseConflict(context, entry, -1, false, bLit, true, rLit, true)
            }

            if (aVal == null) return requestSplit(context, aLit, preferTrue = false)
            if (bVal == null) return requestSplit(context, bLit, preferTrue = false)
            if (rVal == null) return requestSplit(context, rLit, preferTrue = exp)
            return reportBitwiseConflict(context, entry, aLit, aEff, bLit, bEff, rLit, exp)
        }
        return null
    }

    private fun reportBitwiseConflict(
        context: SearchContext,
        entry: LazyOpEntry,
        aLit: Int,
        aTruth: Boolean,
        bLit: Int,
        bTruth: Boolean,
        rLit: Int,
        expBit: Boolean,
    ): ComponentCheck {
        recordViolationAndMaybeBlast(context, entry)?.let { return it }
        val clause = buildSmallConflictClause { add ->
            if (aLit >= 0) addFalsifiedLit(aLit, aTruth, add)
            if (bLit >= 0) addFalsifiedLit(bLit, bTruth, add)
            add(if (expBit) rLit else (rLit xor 1))
        }
        return ComponentCheck.Infeasible(SearchExplanation(clause))
    }

    private fun checkIteEntry(context: SearchContext, entry: LazyOpEntry): ComponentCheck? {
        val cLit = entry.condLit
        val cVal = assignedTruth(context, cLit)
        val cEff = cVal ?: false
        val selected = if (cEff) entry.lhs else entry.rhs
        val result = entry.result
        for (i in selected.indices) {
            val sLit = selected[i]
            val rLit = result[i]
            val sVal = assignedTruth(context, sLit)
            val rVal = assignedTruth(context, rLit)
            val sEff = sVal ?: false
            val rEff = rVal ?: false
            if (rEff == sEff) continue
            if (cVal == null) return requestSplit(context, cLit, preferTrue = false)
            if (sVal == null) return requestSplit(context, sLit, preferTrue = false)
            if (rVal == null) return requestSplit(context, rLit, preferTrue = sEff)
            recordViolationAndMaybeBlast(context, entry)?.let { return it }
            val clause = buildSmallConflictClause { add ->
                addFalsifiedLit(cLit, cEff, add)
                addFalsifiedLit(sLit, sEff, add)
                add(if (sEff) rLit else (rLit xor 1))
            }
            return ComponentCheck.Infeasible(SearchExplanation(clause))
        }
        return null
    }

    private fun checkCompEntry(context: SearchContext, entry: LazyOpEntry): ComponentCheck? {
        val lhs = entry.lhs
        val rhs = entry.rhs
        val rLit = entry.result[0]
        val rVal = assignedTruth(context, rLit)
        val rEff = rVal ?: false
        var firstDiff = -1
        var assignedDiff = -1
        for (i in lhs.indices) {
            val aVal = assignedTruth(context, lhs[i])
            val bVal = assignedTruth(context, rhs[i])
            val aEff = aVal ?: false
            val bEff = bVal ?: false
            if (aEff != bEff) {
                if (firstDiff < 0) firstDiff = i
                if (aVal != null && bVal != null && assignedDiff < 0) {
                    assignedDiff = i
                    break
                }
            }
        }
        val expectedEq = firstDiff < 0
        if (rEff == expectedEq) return null
        if (!expectedEq) {
            val idx = if (assignedDiff >= 0) assignedDiff else firstDiff
            val aVal = assignedTruth(context, lhs[idx])
            val bVal = assignedTruth(context, rhs[idx])
            if (aVal == null) return requestSplit(context, lhs[idx], preferTrue = false)
            if (bVal == null) return requestSplit(context, rhs[idx], preferTrue = false)
            if (rVal == null) return requestSplit(context, rLit, preferTrue = false)
            recordViolationAndMaybeBlast(context, entry)?.let { return it }
            val clause = buildSmallConflictClause { add ->
                addFalsifiedLit(lhs[idx], aVal, add)
                addFalsifiedLit(rhs[idx], bVal, add)
                add(rLit xor 1)
            }
            return ComponentCheck.Infeasible(SearchExplanation(clause))
        }
        val unassignedInput = findFirstUnassigned(context, lhs, lhs.size).let {
            if (it >= 0) it else findFirstUnassigned(context, rhs, rhs.size)
        }
        if (unassignedInput >= 0) return requestSplit(context, unassignedInput, preferTrue = false)
        if (rVal == null) return requestSplit(context, rLit, preferTrue = true)
        recordViolationAndMaybeBlast(context, entry)?.let { return it }
        val clause = buildSmallConflictClause { add ->
            for (lit in lhs) addFalsifiedLit(lit, literalTruth(context, lit), add)
            for (lit in rhs) addFalsifiedLit(lit, literalTruth(context, lit), add)
            add(rLit)
        }
        return ComponentCheck.Infeasible(SearchExplanation(clause))
    }

    private fun checkReductionEntry(context: SearchContext, entry: LazyOpEntry): ComponentCheck? {
        val isOr = entry.kind == LazyBvOpKind.REDOR
        val targetBit = isOr
        val lhs = entry.lhs
        val rLit = entry.result[0]
        val rVal = assignedTruth(context, rLit)
        val rEff = rVal ?: false
        var firstWitness = -1
        var assignedWitness = -1
        for (i in lhs.indices) {
            val v = assignedTruth(context, lhs[i])
            val eff = v ?: false
            if (eff == targetBit) {
                if (firstWitness < 0) firstWitness = i
                if (v != null && assignedWitness < 0) {
                    assignedWitness = i
                    break
                }
            }
        }
        val expected = if (isOr) firstWitness >= 0 else firstWitness < 0
        if (rEff == expected) return null
        if (firstWitness >= 0) {
            val idx = if (assignedWitness >= 0) assignedWitness else firstWitness
            val wVal = assignedTruth(context, lhs[idx])
            if (wVal == null) return requestSplit(context, lhs[idx], preferTrue = false)
            if (rVal == null) return requestSplit(context, rLit, preferTrue = expected)
            recordViolationAndMaybeBlast(context, entry)?.let { return it }
            val clause = buildSmallConflictClause { add ->
                addFalsifiedLit(lhs[idx], wVal, add)
                add(if (expected) rLit else (rLit xor 1))
            }
            return ComponentCheck.Infeasible(SearchExplanation(clause))
        }
        val unassignedInput = findFirstUnassigned(context, lhs, lhs.size)
        if (unassignedInput >= 0) return requestSplit(context, unassignedInput, preferTrue = false)
        if (rVal == null) return requestSplit(context, rLit, preferTrue = expected)
        recordViolationAndMaybeBlast(context, entry)?.let { return it }
        val clause = buildSmallConflictClause { add ->
            for (lit in lhs) addFalsifiedLit(lit, literalTruth(context, lit), add)
            add(if (expected) rLit else (rLit xor 1))
        }
        return ComponentCheck.Infeasible(SearchExplanation(clause))
    }

    private fun checkArithmeticEntry(context: SearchContext, entry: LazyOpEntry): ComponentCheck? {
        val ua = evalUnsignedDefaultFalse(context, entry.lhs)
        val ub = if (entry.kind.unary) BIG_ZERO else evalUnsignedDefaultFalse(context, entry.rhs)
        val ur = evalUnsignedDefaultFalse(context, entry.result)
        val expected = evaluateExact(entry.kind, ua, ub, entry.lhs.size)
        if (ur == expected) return null

        val resultWidth = entry.result.size
        var mismatchBit = 0
        while (mismatchBit < resultWidth && testBit(ur, mismatchBit) == testBit(expected, mismatchBit)) {
            mismatchBit++
        }

        val unassignedInput = findRequiredUnassignedInput(context, entry, ub, mismatchBit)
        if (unassignedInput >= 0) return requestSplit(context, unassignedInput, preferTrue = false)

        val resLit = entry.result[mismatchBit]
        if (assignedTruth(context, resLit) == null) {
            return requestSplit(context, resLit, preferTrue = testBit(expected, mismatchBit))
        }

        recordViolationAndMaybeBlast(context, entry)?.let { return it }
        val conflict = buildConflictClause(context, entry, ua, ub, mismatchBit, expected)
        return ComponentCheck.Infeasible(SearchExplanation(conflict))
    }

    private fun findRequiredUnassignedInput(
        context: SearchContext,
        entry: LazyOpEntry,
        ub: BigInt,
        mismatchBit: Int,
    ): Int {
        val width = entry.lhs.size
        return when (entry.kind) {
            LazyBvOpKind.ADD, LazyBvOpKind.SUB, LazyBvOpKind.MUL -> {
                val prefix = mismatchBit + 1
                findFirstUnassigned(context, entry.lhs, prefix).let {
                    if (it >= 0) it else findFirstUnassigned(context, entry.rhs, prefix)
                }
            }
            LazyBvOpKind.NEG -> findFirstUnassigned(context, entry.lhs, mismatchBit + 1)
            LazyBvOpKind.SHL, LazyBvOpKind.LSHR, LazyBvOpKind.ASHR -> {
                val unassignedShift = findFirstUnassigned(context, entry.rhs, entry.rhs.size)
                if (unassignedShift >= 0) return unassignedShift
                val srcBit = shiftSourceBitIndex(entry.kind, ub, width, mismatchBit)
                if (srcBit >= 0 && assignedTruth(context, entry.lhs[srcBit]) == null) entry.lhs[srcBit] else -1
            }
            else -> {
                val lhsUnassigned = findFirstUnassigned(context, entry.lhs, entry.lhs.size)
                if (lhsUnassigned >= 0 || entry.kind.unary) {
                    lhsUnassigned
                } else {
                    findFirstUnassigned(context, entry.rhs, entry.rhs.size)
                }
            }
        }
    }

    private fun shiftSourceBitIndex(kind: LazyBvOpKind, ub: BigInt, width: Int, targetBit: Int): Int {
        if (ub >= bigIntOf(width.toLong())) {
            return if (kind == LazyBvOpKind.ASHR) width - 1 else -1
        }
        val s = ub.toLongExact().toInt()
        return when (kind) {
            LazyBvOpKind.SHL -> if (targetBit >= s) targetBit - s else -1
            LazyBvOpKind.LSHR -> if (targetBit + s < width) targetBit + s else -1
            LazyBvOpKind.ASHR -> minOf(targetBit + s, width - 1)
            else -> -1
        }
    }

    private fun requestSplit(context: SearchContext, lit: Int, preferTrue: Boolean): ComponentCheck {
        val preferred = if (preferTrue) lit else (lit xor 1)
        pendingSplit = listOf(SearchDecision.Bool(preferred), SearchDecision.Bool(preferred xor 1))
        context.requestPropagation()
        return ComponentCheck.Feasible
    }

    private fun recordViolationAndMaybeBlast(context: SearchContext, entry: LazyOpEntry): ComponentCheck? {
        if (!context.consumeCheck()) return ComponentCheck.Indeterminate
        entry.violationCount++
        totalViolations++
        if (entry.violationCount >= SmtTuning.LAZY_BV_BLAST_THRESHOLD) {
            when (blastEntry(context, entry)) {
                BlastOutcome.BLASTED -> {
                    val flushed = flushPendingClauses(context)
                    if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
                    context.requestPropagation()
                    return ComponentCheck.Feasible
                }
                BlastOutcome.CANCELLED -> return ComponentCheck.Indeterminate
                BlastOutcome.SKIPPED -> Unit
            }
        }
        return null
    }

    private fun buildSmallConflictClause(populate: ((Int) -> Unit) -> Unit): IntArray {
        val falseLit = trueLit xor 1
        val seen = IntHashSet()
        val clause = IntArrayList()
        val add: (Int) -> Unit = { lit ->
            if (lit != falseLit && seen.add(lit)) clause.add(lit)
        }
        populate(add)
        return clause.toIntArray()
    }

    private fun addFalsifiedLit(lit: Int, truth: Boolean, add: (Int) -> Unit) {
        if (lit == trueLit || lit == (trueLit xor 1)) return
        add(if (truth) (lit xor 1) else lit)
    }

    private fun buildConflictClause(
        context: SearchContext,
        entry: LazyOpEntry,
        ua: BigInt,
        ub: BigInt,
        mismatchBit: Int,
        expected: BigInt,
    ): IntArray = buildSmallConflictClause { add ->
        fun addFalsifiedInputs(bits: IntArray, limit: Int) {
            for (i in 0 until limit) {
                val lit = bits[i]
                addFalsifiedLit(lit, literalTruth(context, lit), add)
            }
        }

        val width = entry.lhs.size
        when {
            entry.kind == LazyBvOpKind.MUL && ua == BIG_ZERO -> addFalsifiedInputs(entry.lhs, mismatchBit + 1)
            entry.kind == LazyBvOpKind.MUL && ub == BIG_ZERO -> addFalsifiedInputs(entry.rhs, mismatchBit + 1)
            entry.kind == LazyBvOpKind.MUL || entry.kind == LazyBvOpKind.ADD || entry.kind == LazyBvOpKind.SUB -> {
                val prefix = mismatchBit + 1
                addFalsifiedInputs(entry.lhs, prefix)
                addFalsifiedInputs(entry.rhs, prefix)
            }
            entry.kind == LazyBvOpKind.NEG -> addFalsifiedInputs(entry.lhs, mismatchBit + 1)
            entry.kind == LazyBvOpKind.SHL || entry.kind == LazyBvOpKind.LSHR || entry.kind == LazyBvOpKind.ASHR -> {
                addFalsifiedInputs(entry.rhs, entry.rhs.size)
                val srcBit = shiftSourceBitIndex(entry.kind, ub, width, mismatchBit)
                if (srcBit >= 0) {
                    val lit = entry.lhs[srcBit]
                    addFalsifiedLit(lit, literalTruth(context, lit), add)
                }
            }
            entry.kind == LazyBvOpKind.UDIV && ub == BIG_ZERO -> addFalsifiedInputs(entry.rhs, entry.rhs.size)
            (entry.kind == LazyBvOpKind.UREM || entry.kind == LazyBvOpKind.SREM || entry.kind == LazyBvOpKind.SMOD) &&
                ub == BIG_ZERO -> {
                addFalsifiedInputs(entry.rhs, entry.rhs.size)
                val lhsBit = entry.lhs[mismatchBit]
                addFalsifiedLit(lhsBit, literalTruth(context, lhsBit), add)
            }
            entry.kind.unary -> addFalsifiedInputs(entry.lhs, entry.lhs.size)
            else -> {
                addFalsifiedInputs(entry.lhs, entry.lhs.size)
                addFalsifiedInputs(entry.rhs, entry.rhs.size)
            }
        }

        val expBit = testBit(expected, mismatchBit)
        val resLit = entry.result[mismatchBit]
        add(if (expBit) resLit else (resLit xor 1))
    }

    private fun blastEntry(context: SearchContext, entry: LazyOpEntry): BlastOutcome {
        val lhsList = List(entry.lhs.size) { resolveRootLevel(context, entry.lhs[it]) }
        val rhsList = if (entry.rhs.isEmpty()) {
            emptyList()
        } else {
            List(entry.rhs.size) { resolveRootLevel(context, entry.rhs[it]) }
        }
        val estimated = estimateBlastClauses(entry.kind, lhsList, rhsList)
        val available = (earnedBlastClauseBudget() - totalBlastedClauses).coerceAtLeast(0L)
        if (estimated > available) return BlastOutcome.SKIPPED

        val state = BlastState(context)
        val gates = buildBlastGates(state)
        val circuit = BitVectorCircuit(gates)
        var pairedEntry: LazyOpEntry? = null
        try {
            val outBits = blastOperationBits(context, entry, lhsList, rhsList, gates, circuit, state) {
                pairedEntry = it
            }
            bindBitEquality(entry.result, outBits, state::emit)
        } catch (_: BlastAbort) {
            // Stage 1 allocates only virtual gate ids, so aborting leaves zero orphan session Booleans.
            return BlastOutcome.CANCELLED
        }

        pendingBlast = PendingBlast(
            entry = entry,
            pairedEntry = pairedEntry,
            tempGateCount = state.tempGateCount,
            rawClauses = state.newClauses,
            mappedLits = IntArray(state.tempGateCount),
        )
        return commitPendingBlast(context)
    }

    private fun blastOperationBits(
        context: SearchContext,
        entry: LazyOpEntry,
        lhsList: List<Int>,
        rhsList: List<Int>,
        gates: BitVectorGates<Int>,
        circuit: BitVectorCircuit<Int>,
        state: BlastState,
        onPaired: (LazyOpEntry) -> Unit,
    ): List<Int> = when (entry.kind) {
        LazyBvOpKind.MUL -> circuit.multiply(lhsList, rhsList)
        LazyBvOpKind.UDIV, LazyBvOpKind.UREM -> {
            val (qBits, rBits) = circuit.unsignedDivRem(lhsList, rhsList)
            val siblingKind = if (entry.kind == LazyBvOpKind.UDIV) LazyBvOpKind.UREM else LazyBvOpKind.UDIV
            val sibling = entryByKey[OpKey(siblingKind, -1, entry.lhs.toList(), entry.rhs.toList())]
            if (sibling != null && !sibling.blasted) {
                val siblingOut = if (siblingKind == LazyBvOpKind.UDIV) qBits else rBits
                bindBitEquality(sibling.result, siblingOut, state::emit)
                onPaired(sibling)
            }
            if (entry.kind == LazyBvOpKind.UDIV) qBits else rBits
        }
        LazyBvOpKind.SDIV -> circuit.signedDivide(lhsList, rhsList)
        LazyBvOpKind.SREM -> circuit.signedRemainder(lhsList, rhsList)
        LazyBvOpKind.SMOD -> circuit.signedModulo(lhsList, rhsList)
        LazyBvOpKind.UMULO -> listOf(circuit.unsignedMultiplyOverflow(lhsList, rhsList))
        LazyBvOpKind.SMULO -> listOf(circuit.signedMultiplyOverflow(lhsList, rhsList))
        LazyBvOpKind.SHL -> circuit.shiftLeft(lhsList, rhsList)
        LazyBvOpKind.LSHR -> circuit.logicalShiftRight(lhsList, rhsList)
        LazyBvOpKind.ASHR -> circuit.arithmeticShiftRight(lhsList, rhsList)
        LazyBvOpKind.ADD -> circuit.add(lhsList, rhsList)
        LazyBvOpKind.SUB -> circuit.subtract(lhsList, rhsList)
        LazyBvOpKind.NEG -> circuit.negate(lhsList)
        LazyBvOpKind.AND -> circuit.and(lhsList, rhsList)
        LazyBvOpKind.OR -> circuit.or(lhsList, rhsList)
        LazyBvOpKind.XOR -> circuit.xor(lhsList, rhsList)
        LazyBvOpKind.ITE -> circuit.ite(resolveRootLevel(context, entry.condLit), lhsList, rhsList)
        LazyBvOpKind.COMP -> listOf(circuit.equal(lhsList, rhsList))
        LazyBvOpKind.REDOR -> listOf(lhsList.fold(gates.zero, gates::or))
        LazyBvOpKind.REDAND -> listOf(lhsList.fold(gates.one, gates::and))
        LazyBvOpKind.ULT -> listOf(circuit.unsignedLess(lhsList, rhsList))
        LazyBvOpKind.SLT -> listOf(circuit.signedLess(lhsList, rhsList))
        LazyBvOpKind.NEGO -> listOf(circuit.negateOverflow(lhsList))
        LazyBvOpKind.UADDO -> listOf(circuit.unsignedAddOverflow(lhsList, rhsList))
        LazyBvOpKind.SADDO -> listOf(circuit.signedAddOverflow(lhsList, rhsList))
        LazyBvOpKind.SSUBO -> listOf(circuit.signedSubtractOverflow(lhsList, rhsList))
        LazyBvOpKind.SDIVO -> listOf(circuit.signedDivideOverflow(lhsList, rhsList))
    }

    private fun commitPendingBlast(context: SearchContext): BlastOutcome {
        val pending = pendingBlast ?: return BlastOutcome.BLASTED
        while (pending.allocatedCount < pending.tempGateCount) {
            val variable = context.allocateBoolean()
            if (variable == null) {
                if (context.cancelled()) return BlastOutcome.CANCELLED
                // Atom registry exhausted without cancellation: fix already-allocated gates to false
                // so they cannot become unconstrained decision variables.
                for (i in 0 until pending.allocatedCount) {
                    pendingClauses.addLast(intArrayOf(pending.mappedLits[i] xor 1))
                }
                pendingBlast = null
                return BlastOutcome.SKIPPED
            }
            val realLit = variable shl 1
            onBoolAllocated(realLit)
            pending.mappedLits[pending.allocatedCount++] = realLit
        }
        val mapped = pending.mappedLits
        for (clause in pending.rawClauses) {
            for (i in clause.indices) {
                val lit = clause[i]
                if (lit < 0) {
                    val idx = (lit xor Int.MIN_VALUE) ushr 1
                    clause[i] = mapped[idx] or (lit and 1)
                }
            }
            pendingClauses.addLast(clause)
        }
        pending.entry.blasted = true
        pending.pairedEntry?.blasted = true
        totalBlastedClauses += pending.rawClauses.size.toLong()
        pendingBlast = null
        return BlastOutcome.BLASTED
    }

    private fun earnedBlastClauseBudget(): Long {
        val perConflict = SmtTuning.LAZY_BV_BLAST_CLAUSES_PER_CONFLICT
        return if (totalViolations >= Long.MAX_VALUE / perConflict) {
            Long.MAX_VALUE
        } else {
            totalViolations * perConflict
        }
    }

    private fun estimateBlastClauses(kind: LazyBvOpKind, lhs: List<Int>, rhs: List<Int>): Long {
        val falseLit = trueLit xor 1
        var lhsNonZero = 0L
        for (lit in lhs) if (lit != falseLit) lhsNonZero++
        var rhsNonZero = 0L
        for (lit in rhs) if (lit != falseLit) rhsNonZero++
        val width = lhs.size.toLong()
        return when (kind) {
            LazyBvOpKind.MUL -> lhsNonZero * rhsNonZero * FULL_ADDER_CLAUSES_ESTIMATE
            LazyBvOpKind.UMULO, LazyBvOpKind.SMULO ->
                lhsNonZero * rhsNonZero * OVERFLOW_BLAST_FACTOR * FULL_ADDER_CLAUSES_ESTIMATE
            LazyBvOpKind.UDIV, LazyBvOpKind.UREM,
            LazyBvOpKind.SDIV, LazyBvOpKind.SREM, LazyBvOpKind.SMOD,
            -> width * width * FULL_ADDER_CLAUSES_ESTIMATE
            LazyBvOpKind.SHL, LazyBvOpKind.LSHR, LazyBvOpKind.ASHR -> {
                val stages = shiftStageCount(lhs.size).toLong()
                width * stages * ITE_CLAUSES_ESTIMATE
            }
            LazyBvOpKind.ADD, LazyBvOpKind.SUB, LazyBvOpKind.UADDO, LazyBvOpKind.SADDO, LazyBvOpKind.SSUBO ->
                width * FULL_ADDER_CLAUSES_ESTIMATE
            LazyBvOpKind.NEG -> width * NEG_CLAUSES_ESTIMATE
            LazyBvOpKind.AND, LazyBvOpKind.OR, LazyBvOpKind.REDOR, LazyBvOpKind.REDAND, LazyBvOpKind.NEGO ->
                width * AND_OR_CLAUSES_ESTIMATE
            LazyBvOpKind.XOR, LazyBvOpKind.ITE -> width * ITE_CLAUSES_ESTIMATE
            LazyBvOpKind.COMP, LazyBvOpKind.SDIVO -> width * COMP_CLAUSES_ESTIMATE
            LazyBvOpKind.ULT, LazyBvOpKind.SLT -> width * LESS_CLAUSES_ESTIMATE
        }
    }

    private fun buildBlastGates(state: BlastState): BitVectorGates<Int> = object : BitVectorGates<Int> {
        override val zero: Int get() = trueLit xor 1
        override val one: Int get() = trueLit

        override fun step() {
            state.context.executionControls.cancellation.charge(1L)
            if (state.context.cancelled()) throw BlastAbort()
        }

        override fun not(value: Int): Int {
            step()
            return value xor 1
        }

        override fun and(left: Int, right: Int): Int {
            step()
            return when {
                left == zero || right == zero || left == (right xor 1) -> zero
                left == one -> right
                right == one || left == right -> left
                else -> cachedGate(state.andCache, left, right) { a, b ->
                    val g = state.allocTempGate()
                    emitAndEquivalence(g, a, b, state::emit)
                    g
                }
            }
        }

        override fun or(left: Int, right: Int): Int {
            step()
            return when {
                left == one || right == one || left == (right xor 1) -> one
                left == zero -> right
                right == zero || left == right -> left
                else -> cachedGate(state.orCache, left, right) { a, b ->
                    val g = state.allocTempGate()
                    state.emit(intArrayOf(g, a xor 1))
                    state.emit(intArrayOf(g, b xor 1))
                    state.emit(intArrayOf(g xor 1, a, b))
                    g
                }
            }
        }

        override fun xor(left: Int, right: Int): Int {
            step()
            return when {
                left == right -> zero
                left == (right xor 1) -> one
                left == zero -> right
                right == zero -> left
                left == one -> right xor 1
                right == one -> left xor 1
                else -> {
                    val posA = left and 1.inv()
                    val posB = right and 1.inv()
                    val flip = (left xor right) and 1
                    cachedGate(state.xorCache, posA, posB) { a, b ->
                        val g = state.allocTempGate()
                        state.emit(intArrayOf(g xor 1, a, b))
                        state.emit(intArrayOf(g xor 1, a xor 1, b xor 1))
                        state.emit(intArrayOf(g, a xor 1, b))
                        state.emit(intArrayOf(g, a, b xor 1))
                        g
                    } xor flip
                }
            }
        }

        override fun ite(condition: Int, yes: Int, no: Int): Int {
            step()
            return when {
                condition == one -> yes
                condition == zero -> no
                yes == no -> yes
                yes == one && no == zero -> condition
                yes == zero && no == one -> condition xor 1
                yes == one -> or(condition, no)
                yes == zero -> and(condition xor 1, no)
                no == one -> or(condition xor 1, yes)
                no == zero -> and(condition, yes)
                else -> {
                    val g = state.allocTempGate()
                    state.emit(intArrayOf(condition xor 1, yes xor 1, g))
                    state.emit(intArrayOf(condition xor 1, yes, g xor 1))
                    state.emit(intArrayOf(condition, no xor 1, g))
                    state.emit(intArrayOf(condition, no, g xor 1))
                    g
                }
            }
        }
    }

    private fun bindBitEquality(target: IntArray, source: List<Int>, emit: (IntArray) -> Unit) {
        val falseLit = trueLit xor 1
        for (i in target.indices) {
            val a = target[i]
            val b = source[i]
            if (a == b) continue
            when {
                a == (b xor 1) -> emit(IntArray(0))
                b == trueLit -> emit(intArrayOf(a))
                b == falseLit -> emit(intArrayOf(a xor 1))
                a == trueLit -> emit(intArrayOf(b))
                a == falseLit -> emit(intArrayOf(b xor 1))
                else -> {
                    emit(intArrayOf(a xor 1, b))
                    emit(intArrayOf(a, b xor 1))
                }
            }
        }
    }

    private fun emitAndEquivalence(g: Int, a: Int, b: Int, emit: (IntArray) -> Unit) {
        val falseLit = trueLit xor 1
        when {
            a == falseLit || b == falseLit || a == (b xor 1) -> emit(intArrayOf(g xor 1))
            a == trueLit && b == trueLit -> emit(intArrayOf(g))
            a == trueLit -> {
                emit(intArrayOf(g xor 1, b))
                emit(intArrayOf(g, b xor 1))
            }
            b == trueLit || a == b -> {
                emit(intArrayOf(g xor 1, a))
                emit(intArrayOf(g, a xor 1))
            }
            else -> {
                emit(intArrayOf(g xor 1, a))
                emit(intArrayOf(g xor 1, b))
                emit(intArrayOf(g, a xor 1, b xor 1))
            }
        }
    }

    private fun cachedGate(
        cache: MutableLongIntMap,
        left: Int,
        right: Int,
        build: (Int, Int) -> Int,
    ): Int {
        val lo = minOf(left, right)
        val hi = maxOf(left, right)
        val key = (lo.toLong() shl Int.SIZE_BITS) or (hi.toLong() and LOW_INT_MASK)
        val existing = cache.getOrDefault(key, MISSING_GATE)
        if (existing != MISSING_GATE) return existing
        val gate = build(lo, hi)
        cache.put(key, gate)
        return gate
    }

    private fun resolveRootLevel(context: SearchContext, lit: Int): Int {
        if (lit == trueLit || lit == (trueLit xor 1)) return lit
        val assigned = context.boolValue(lit ushr 1) ?: return lit
        if (context.decisionLevel != 0) return lit
        val truth = if ((lit and 1) == 0) assigned else !assigned
        return if (truth) trueLit else (trueLit xor 1)
    }

    private fun assignedTruth(context: SearchContext, lit: Int): Boolean? {
        if (lit == trueLit) return true
        if (lit == (trueLit xor 1)) return false
        val assigned = context.boolValue(lit ushr 1) ?: return null
        return if ((lit and 1) == 0) assigned else !assigned
    }

    private fun findFirstUnassigned(context: SearchContext, bits: IntArray, limit: Int): Int {
        for (i in 0 until limit) {
            val lit = bits[i]
            if (assignedTruth(context, lit) == null) return lit
        }
        return -1
    }

    private fun literalTruth(context: SearchContext, lit: Int): Boolean {
        if (lit == trueLit) return true
        if (lit == (trueLit xor 1)) return false
        val assigned = context.boolValue(lit ushr 1) ?: false
        return if ((lit and 1) == 0) assigned else !assigned
    }

    private fun evalUnsignedDefaultFalse(context: SearchContext, bits: IntArray): BigInt {
        var acc = BIG_ZERO
        for (i in bits.lastIndex downTo 0) {
            acc = (acc shl 1) + if (literalTruth(context, bits[i])) BIG_ONE else BIG_ZERO
        }
        return acc
    }

    private fun compareBits(left: IntArray, right: IntArray): Int {
        val sizeCmp = left.size.compareTo(right.size)
        if (sizeCmp != 0) return sizeCmp
        for (i in left.indices) {
            val cmp = left[i].compareTo(right[i])
            if (cmp != 0) return cmp
        }
        return 0
    }

    private class BlastState(
        val context: SearchContext,
    ) {
        val newClauses = ArrayList<IntArray>()
        val andCache = MutableLongIntMap()
        val orCache = MutableLongIntMap()
        val xorCache = MutableLongIntMap()
        var tempGateCount = 0
            private set

        fun emit(clause: IntArray) {
            newClauses.add(clause)
        }

        fun allocTempGate(): Int {
            val index = tempGateCount++
            return Int.MIN_VALUE or (index shl 1)
        }
    }

    private class PendingBlast(
        val entry: LazyOpEntry,
        val pairedEntry: LazyOpEntry?,
        val tempGateCount: Int,
        val rawClauses: ArrayList<IntArray>,
        val mappedLits: IntArray,
        var allocatedCount: Int = 0,
    )

    private class BlastAbort : RuntimeException()

    private enum class BlastOutcome { BLASTED, SKIPPED, CANCELLED }

    private data class OpKey(
        val kind: LazyBvOpKind,
        val condLit: Int,
        val lhs: List<Int>,
        val rhs: List<Int>,
    )

    private class LazyOpEntry(
        val kind: LazyBvOpKind,
        val lhs: IntArray,
        val rhs: IntArray,
        val condLit: Int,
        val result: IntArray,
        var blasted: Boolean = false,
        var violationCount: Int = 0,
    )

    companion object {
        internal val EMPTY_INT_ARRAY = IntArray(0)
        private const val LOW_INT_MASK = 0xFFFF_FFFFL
        private const val MISSING_GATE = -1
        private const val OVERFLOW_BLAST_FACTOR = 4L
        private const val FULL_ADDER_CLAUSES_ESTIMATE = 17L
        private const val NEG_CLAUSES_ESTIMATE = 10L
        private const val AND_OR_CLAUSES_ESTIMATE = 3L
        private const val ITE_CLAUSES_ESTIMATE = 4L
        private const val COMP_CLAUSES_ESTIMATE = 7L
        private const val LESS_CLAUSES_ESTIMATE = 8L
        private val BIG_TWO = bigIntOf(2L)

        fun shiftStageCount(width: Int): Int {
            var stages = 0
            var distance = 1
            while (distance < width) {
                stages++
                distance = minOf(width.toLong(), distance.toLong() * 2L).toInt()
            }
            return stages + 1
        }

        fun evaluateExact(kind: LazyBvOpKind, ua: BigInt, ub: BigInt, width: Int): BigInt {
            val modulus = BIG_ONE shl width
            val half = modulus shr 1
            val mask = modulus - BIG_ONE
            fun signed(u: BigInt): BigInt = if (u >= half) u - modulus else u
            fun normalize(v: BigInt): BigInt {
                val r = v % modulus
                return if (r < BIG_ZERO) r + modulus else r
            }
            return when (kind) {
                LazyBvOpKind.MUL -> normalize(ua * ub)
                LazyBvOpKind.UDIV, LazyBvOpKind.UREM,
                LazyBvOpKind.SDIV, LazyBvOpKind.SREM, LazyBvOpKind.SMOD,
                -> evaluateDivModExact(kind, ua, ub, modulus, half, mask)
                LazyBvOpKind.SHL, LazyBvOpKind.LSHR, LazyBvOpKind.ASHR ->
                    evaluateShiftExact(kind, ua, ub, width, modulus, half, mask)
                LazyBvOpKind.UMULO -> if (ua * ub >= modulus) BIG_ONE else BIG_ZERO
                LazyBvOpKind.SMULO -> {
                    val prod = signed(ua) * signed(ub)
                    if (prod < -half || prod >= half) BIG_ONE else BIG_ZERO
                }
                LazyBvOpKind.ADD -> {
                    val sum = ua + ub
                    if (sum >= modulus) sum - modulus else sum
                }
                LazyBvOpKind.SUB -> if (ua >= ub) ua - ub else ua - ub + modulus
                LazyBvOpKind.NEG -> if (ua == BIG_ZERO) BIG_ZERO else modulus - ua
                LazyBvOpKind.AND -> evalBitwise(ua, ub, width) { a, b -> a && b }
                LazyBvOpKind.OR -> evalBitwise(ua, ub, width) { a, b -> a || b }
                LazyBvOpKind.XOR -> evalBitwise(ua, ub, width) { a, b -> a != b }
                LazyBvOpKind.ITE -> error("evaluateExact is not defined for ternary ITE")
                LazyBvOpKind.COMP -> if (ua == ub) BIG_ONE else BIG_ZERO
                LazyBvOpKind.REDOR -> if (ua != BIG_ZERO) BIG_ONE else BIG_ZERO
                LazyBvOpKind.REDAND -> if (ua == mask) BIG_ONE else BIG_ZERO
                LazyBvOpKind.ULT -> if (ua < ub) BIG_ONE else BIG_ZERO
                LazyBvOpKind.SLT -> if (signed(ua) < signed(ub)) BIG_ONE else BIG_ZERO
                LazyBvOpKind.NEGO -> if (ua == half) BIG_ONE else BIG_ZERO
                LazyBvOpKind.UADDO -> if (ua + ub >= modulus) BIG_ONE else BIG_ZERO
                LazyBvOpKind.SADDO -> {
                    val sum = signed(ua) + signed(ub)
                    if (sum < -half || sum >= half) BIG_ONE else BIG_ZERO
                }
                LazyBvOpKind.SSUBO -> {
                    val diff = signed(ua) - signed(ub)
                    if (diff < -half || diff >= half) BIG_ONE else BIG_ZERO
                }
                LazyBvOpKind.SDIVO -> if (ua == half && ub == mask) BIG_ONE else BIG_ZERO
            }
        }

        private fun evaluateDivModExact(
            kind: LazyBvOpKind,
            ua: BigInt,
            ub: BigInt,
            modulus: BigInt,
            half: BigInt,
            mask: BigInt,
        ): BigInt {
            fun signed(u: BigInt): BigInt = if (u >= half) u - modulus else u
            fun normalize(v: BigInt): BigInt {
                val r = v % modulus
                return if (r < BIG_ZERO) r + modulus else r
            }
            return when (kind) {
                LazyBvOpKind.UDIV -> if (ub == BIG_ZERO) mask else ua / ub
                LazyBvOpKind.UREM -> if (ub == BIG_ZERO) ua else ua % ub
                LazyBvOpKind.SDIV -> {
                    val sa = signed(ua)
                    val sb = signed(ub)
                    val q = if (sb == BIG_ZERO) {
                        if (sa < BIG_ZERO) BIG_ONE else -BIG_ONE
                    } else {
                        sa / sb
                    }
                    normalize(q)
                }
                LazyBvOpKind.SREM -> {
                    val sa = signed(ua)
                    val sb = signed(ub)
                    normalize(if (sb == BIG_ZERO) sa else sa % sb)
                }
                LazyBvOpKind.SMOD -> {
                    val sa = signed(ua)
                    val sb = signed(ub)
                    val rem = if (sb == BIG_ZERO) sa else sa % sb
                    val mod = if (sb != BIG_ZERO && rem != BIG_ZERO && (sa < BIG_ZERO) != (sb < BIG_ZERO)) {
                        rem + sb
                    } else {
                        rem
                    }
                    normalize(mod)
                }
                else -> error("unexpected div/mod kind $kind")
            }
        }

        private fun evaluateShiftExact(
            kind: LazyBvOpKind,
            ua: BigInt,
            ub: BigInt,
            width: Int,
            modulus: BigInt,
            half: BigInt,
            mask: BigInt,
        ): BigInt {
            val oversized = ub >= bigIntOf(width.toLong())
            return when (kind) {
                LazyBvOpKind.SHL -> if (oversized) BIG_ZERO else (ua shl ub.toLongExact().toInt()) % modulus
                LazyBvOpKind.LSHR -> if (oversized) BIG_ZERO else ua shr ub.toLongExact().toInt()
                LazyBvOpKind.ASHR -> {
                    val neg = ua >= half
                    if (oversized) {
                        if (neg) mask else BIG_ZERO
                    } else {
                        val s = ub.toLongExact().toInt()
                        val shifted = ua shr s
                        if (neg && s > 0) shifted + (((BIG_ONE shl s) - BIG_ONE) shl (width - s)) else shifted
                    }
                }
                else -> error("unexpected shift kind $kind")
            }
        }

        private inline fun evalBitwise(
            ua: BigInt,
            ub: BigInt,
            width: Int,
            combine: (Boolean, Boolean) -> Boolean,
        ): BigInt {
            var acc = BIG_ZERO
            for (i in width - 1 downTo 0) {
                acc = (acc shl 1) + if (combine(testBit(ua, i), testBit(ub, i))) BIG_ONE else BIG_ZERO
            }
            return acc
        }

        fun testBit(value: BigInt, index: Int): Boolean = ((value shr index) % BIG_TWO) != BIG_ZERO
    }
}

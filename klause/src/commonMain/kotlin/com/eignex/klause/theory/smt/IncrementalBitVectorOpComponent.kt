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
import com.eignex.util.numbers.unaryMinus

internal enum class LazyBvOpKind(val commutative: Boolean, val predicate: Boolean = false) {
    MUL(commutative = true),
    UDIV(commutative = false),
    UREM(commutative = false),
    SDIV(commutative = false),
    SREM(commutative = false),
    SMOD(commutative = false),
    UMULO(commutative = true, predicate = true),
    SMULO(commutative = true, predicate = true),
}

/**
 * On-demand lazy bit-blasting component for wide nonlinear bitvector operations (`bvmul`,
 * `bvudiv`, `bvurem`, `bvsdiv`, `bvsrem`, `bvsmod`, `bvumulo`, `bvsmulo`) in [SmtTermSession].
 *
 * Avoids emitting quadratic permanent clause blowups during parsing for wide words by keeping
 * heavy operations abstract until a leaf candidate model is checked with exact [BigInt] bitvector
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

    fun configure(trueLiteral: Int) {
        trueLit = trueLiteral
    }

    fun hasPendingClauses(): Boolean = pendingBlast != null || pendingClauses.isNotEmpty()

    fun registerOp(
        kind: LazyBvOpKind,
        lhs: IntArray,
        rhs: IntArray,
        allocateLit: () -> Int,
    ): IntArray {
        val (canonLhs, canonRhs) = if (kind.commutative && compareBits(lhs, rhs) > 0) rhs to lhs else lhs to rhs
        val key = OpKey(kind, canonLhs.toList(), canonRhs.toList())
        entryByKey[key]?.let { return it.result }
        val resultWidth = if (kind.predicate) 1 else canonLhs.size
        val result = IntArray(resultWidth) { allocateLit() }
        val entry = LazyOpEntry(
            kind = kind,
            lhs = canonLhs.copyOf(),
            rhs = canonRhs.copyOf(),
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

    private fun checkEntry(context: SearchContext, entry: LazyOpEntry): ComponentCheck? {
        val ua = evalUnsignedDefaultFalse(context, entry.lhs)
        val ub = evalUnsignedDefaultFalse(context, entry.rhs)
        val ur = evalUnsignedDefaultFalse(context, entry.result)
        val expected = evaluateExact(entry.kind, ua, ub, entry.lhs.size)
        if (ur == expected) return null

        val unassignedInput = findFirstUnassigned(context, entry.lhs).let {
            if (it >= 0) it else findFirstUnassigned(context, entry.rhs)
        }
        if (unassignedInput >= 0) {
            // Prefer assigning 0 to unassigned operand bits so trivial zero/small models succeed first.
            val zeroLit = unassignedInput xor 1
            pendingSplit = listOf(SearchDecision.Bool(zeroLit), SearchDecision.Bool(unassignedInput))
            context.requestPropagation()
            return ComponentCheck.Feasible
        }

        val unassignedResultIdx = findFirstUnassignedIndex(context, entry.result)
        if (unassignedResultIdx >= 0) {
            val expBit = testBit(expected, unassignedResultIdx)
            val lit = entry.result[unassignedResultIdx]
            val preferred = if (expBit) lit else (lit xor 1)
            pendingSplit = listOf(SearchDecision.Bool(preferred), SearchDecision.Bool(preferred xor 1))
            context.requestPropagation()
            return ComponentCheck.Feasible
        }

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
        val conflict = buildConflictClause(context, entry, ua, ub, ur, expected)
        return ComponentCheck.Infeasible(SearchExplanation(conflict))
    }

    private fun buildConflictClause(
        context: SearchContext,
        entry: LazyOpEntry,
        ua: BigInt,
        ub: BigInt,
        ur: BigInt,
        expected: BigInt,
    ): IntArray {
        val resultWidth = entry.result.size
        var mismatchBit = 0
        while (mismatchBit < resultWidth && testBit(ur, mismatchBit) == testBit(expected, mismatchBit)) {
            mismatchBit++
        }
        val falseLit = trueLit xor 1
        val seen = IntHashSet()
        val clause = IntArrayList()

        fun addClauseLit(lit: Int) {
            if (lit == falseLit) return
            if (seen.add(lit)) clause.add(lit)
        }

        fun addFalsifiedInputs(bits: IntArray, limit: Int) {
            for (i in 0 until limit) {
                val lit = bits[i]
                if (lit == trueLit || lit == falseLit) continue
                val truth = literalTruth(context, lit)
                // Negate the current assignment so the literal is false on the trail.
                addClauseLit(if (truth) (lit xor 1) else lit)
            }
        }

        when {
            entry.kind == LazyBvOpKind.MUL && ua == BIG_ZERO -> addFalsifiedInputs(entry.lhs, mismatchBit + 1)
            entry.kind == LazyBvOpKind.MUL && ub == BIG_ZERO -> addFalsifiedInputs(entry.rhs, mismatchBit + 1)
            entry.kind == LazyBvOpKind.MUL -> {
                val prefix = mismatchBit + 1
                addFalsifiedInputs(entry.lhs, prefix)
                addFalsifiedInputs(entry.rhs, prefix)
            }
            entry.kind == LazyBvOpKind.UDIV && ub == BIG_ZERO -> addFalsifiedInputs(entry.rhs, entry.rhs.size)
            (entry.kind == LazyBvOpKind.UREM || entry.kind == LazyBvOpKind.SREM || entry.kind == LazyBvOpKind.SMOD) &&
                ub == BIG_ZERO -> {
                addFalsifiedInputs(entry.rhs, entry.rhs.size)
                val lhsBit = entry.lhs[mismatchBit]
                if (lhsBit != trueLit && lhsBit != falseLit) {
                    val lhsTruth = literalTruth(context, lhsBit)
                    addClauseLit(if (lhsTruth) (lhsBit xor 1) else lhsBit)
                }
            }
            else -> {
                addFalsifiedInputs(entry.lhs, entry.lhs.size)
                addFalsifiedInputs(entry.rhs, entry.rhs.size)
            }
        }

        val expBit = testBit(expected, mismatchBit)
        val resLit = entry.result[mismatchBit]
        addClauseLit(if (expBit) resLit else (resLit xor 1))
        return clause.toIntArray()
    }

    private fun blastEntry(context: SearchContext, entry: LazyOpEntry): BlastOutcome {
        val lhsList = List(entry.lhs.size) { resolveRootLevel(context, entry.lhs[it]) }
        val rhsList = List(entry.rhs.size) { resolveRootLevel(context, entry.rhs[it]) }
        val estimated = estimateBlastClauses(entry.kind, lhsList, rhsList)
        val available = (earnedBlastClauseBudget() - totalBlastedClauses).coerceAtLeast(0L)
        if (estimated > available) return BlastOutcome.SKIPPED

        val state = BlastState(context)
        val circuit = BitVectorCircuit(buildBlastGates(state))
        var pairedEntry: LazyOpEntry? = null
        try {
            val outBits: List<Int> = when (entry.kind) {
                LazyBvOpKind.MUL -> circuit.multiply(lhsList, rhsList)
                LazyBvOpKind.UDIV, LazyBvOpKind.UREM -> {
                    val (qBits, rBits) = circuit.unsignedDivRem(lhsList, rhsList)
                    val siblingKind = if (entry.kind == LazyBvOpKind.UDIV) LazyBvOpKind.UREM else LazyBvOpKind.UDIV
                    val sibling = entryByKey[OpKey(siblingKind, entry.lhs.toList(), entry.rhs.toList())]
                    if (sibling != null && !sibling.blasted) {
                        val siblingOut = if (siblingKind == LazyBvOpKind.UDIV) qBits else rBits
                        bindBitEquality(sibling.result, siblingOut, state::emit)
                        pairedEntry = sibling
                    }
                    if (entry.kind == LazyBvOpKind.UDIV) qBits else rBits
                }
                LazyBvOpKind.SDIV -> circuit.signedDivide(lhsList, rhsList)
                LazyBvOpKind.SREM -> circuit.signedRemainder(lhsList, rhsList)
                LazyBvOpKind.SMOD -> circuit.signedModulo(lhsList, rhsList)
                LazyBvOpKind.UMULO -> listOf(circuit.unsignedMultiplyOverflow(lhsList, rhsList))
                LazyBvOpKind.SMULO -> listOf(circuit.signedMultiplyOverflow(lhsList, rhsList))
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
        val bitProducts = when (kind) {
            LazyBvOpKind.MUL -> lhsNonZero * rhsNonZero
            LazyBvOpKind.UMULO, LazyBvOpKind.SMULO -> lhsNonZero * rhsNonZero * OVERFLOW_BLAST_FACTOR
            LazyBvOpKind.UDIV, LazyBvOpKind.UREM,
            LazyBvOpKind.SDIV, LazyBvOpKind.SREM, LazyBvOpKind.SMOD,
            -> width * width
        }
        return bitProducts * FULL_ADDER_CLAUSES_ESTIMATE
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

    private fun findFirstUnassigned(context: SearchContext, bits: IntArray): Int {
        for (i in bits.indices) {
            val lit = bits[i]
            if (context.boolValue(lit ushr 1) == null) return lit
        }
        return -1
    }

    private fun findFirstUnassignedIndex(context: SearchContext, bits: IntArray): Int {
        for (i in bits.indices) {
            if (context.boolValue(bits[i] ushr 1) == null) return i
        }
        return -1
    }

    private fun literalTruth(context: SearchContext, lit: Int): Boolean {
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

    private data class OpKey(val kind: LazyBvOpKind, val lhs: List<Int>, val rhs: List<Int>)

    private class LazyOpEntry(
        val kind: LazyBvOpKind,
        val lhs: IntArray,
        val rhs: IntArray,
        val result: IntArray,
        var blasted: Boolean = false,
        var violationCount: Int = 0,
    )

    companion object {
        private const val LOW_INT_MASK = 0xFFFF_FFFFL
        private const val MISSING_GATE = -1
        private const val OVERFLOW_BLAST_FACTOR = 4L
        private const val FULL_ADDER_CLAUSES_ESTIMATE = 17L
        private val BIG_TWO = bigIntOf(2L)

        fun evaluateExact(kind: LazyBvOpKind, ua: BigInt, ub: BigInt, width: Int): BigInt {
            val modulus = BIG_ONE shl width
            val half = modulus shr 1
            fun signed(u: BigInt): BigInt = if (u >= half) u - modulus else u
            fun normalize(v: BigInt): BigInt {
                val r = v % modulus
                return if (r < BIG_ZERO) r + modulus else r
            }
            return when (kind) {
                LazyBvOpKind.MUL -> normalize(ua * ub)
                LazyBvOpKind.UDIV -> if (ub == BIG_ZERO) modulus - BIG_ONE else ua / ub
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
                LazyBvOpKind.UMULO -> if (ua * ub >= modulus) BIG_ONE else BIG_ZERO
                LazyBvOpKind.SMULO -> {
                    val prod = signed(ua) * signed(ub)
                    if (prod < -half || prod >= half) BIG_ONE else BIG_ZERO
                }
            }
        }

        fun testBit(value: BigInt, index: Int): Boolean = ((value shr index) % BIG_TWO) != BIG_ZERO
    }
}

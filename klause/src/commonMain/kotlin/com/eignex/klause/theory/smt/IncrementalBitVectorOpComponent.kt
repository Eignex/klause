package com.eignex.klause.theory.smt

import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.GateClauses
import com.eignex.klause.lowering.LiteralGates
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.NonAssertingComponent
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.denseBoolValue
import com.eignex.klause.solver.search.denseIsAssigned
import com.eignex.klause.solver.search.denseLiteralTruth
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.solver.search.rawBoolValue
import com.eignex.klause.solver.search.rawLiteralTruth
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.util.PollStride
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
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
import com.eignex.util.numbers.toLong
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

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
    private val onBoolAllocated: BoolAllocationListener,
    private val unassignedBoolValue: UnassignedBoolValue? = null,
) : SearchComponent, NonAssertingComponent {

    // Notifies the session of a newly allocated dynamic Boolean literal without boxing.
    fun interface BoolAllocationListener {
        operator fun invoke(literal: Int)
    }

    // Allocates one output bit literal without boxing across the callback boundary.
    fun interface LiteralAllocator {
        operator fun invoke(): Int
    }

    // Completed value of an unassigned Boolean variable not filled by this component.
    fun interface UnassignedBoolValue {
        operator fun invoke(variable: Int): Boolean
    }

    private var trueLit = -1
    private val entries = ArrayList<LazyOpEntry>()
    private var entryHashTable = EMPTY_INT_ARRAY
    private val constantsByWidth = MutableIntObjectMap<WordConstants>()
    private val pendingClauses = PendingLemmaQueue()
    private var pendingBlast: PendingBlast? = null
    private var rootCheckPending = false
    private var unblastedCount = 0

    // Maps each lazy result Boolean variable to its owning entry index (-1 when none) and bit position.
    private val producerIndex = DeferredBvProducerIndex()
    private var checkGeneration = 0
    private var leafActive = false
    private val evalStack = IntArrayList()
    private var totalBlastedClauses = 0L
    private var totalViolations = 0L
    private var context: SearchContext? = null

    val blastedClauseCount: Long get() = totalBlastedClauses
    internal var wholeProducerHits: Long = 0L
        private set

    fun configure(trueLiteral: Int) {
        trueLit = trueLiteral
    }

    fun hasPendingClauses(): Boolean = pendingBlast != null || pendingClauses.isNotEmpty()

    fun registerOp(
        kind: LazyBvOpKind,
        lhs: IntArray,
        rhs: IntArray = EMPTY_INT_ARRAY,
        condLit: Int = -1,
        allocateLit: LiteralAllocator,
    ): IntArray {
        val swap = kind.commutative && !kind.unary && compareBits(lhs, rhs) > 0
        val canonLhs = if (swap) rhs else lhs
        val canonRhs = if (swap) lhs else rhs
        val keyHash = opKeyHash(kind, condLit, canonLhs, canonRhs)
        findEntry(kind, condLit, canonLhs, canonRhs, keyHash)?.let { return it.result }
        val resultWidth = if (kind.predicate) 1 else canonLhs.size
        val result = IntArray(resultWidth) { allocateLit() }
        // Retain immutable snapshots of the caller's operand bit arrays after cache miss and allocation.
        val lhsCopy = canonLhs.copyOf()
        val rhsCopy = if (canonRhs.isEmpty()) EMPTY_INT_ARRAY else canonRhs.copyOf()
        val entryIndex = entries.size
        val lhsMatch = matchWholeProducer(lhsCopy)
        val rhsMatch = if (rhsCopy.isEmpty()) -1 else matchWholeProducer(rhsCopy)
        val entry = LazyOpEntry(
            index = entryIndex,
            kind = kind,
            lhs = lhsCopy,
            rhs = rhsCopy,
            condLit = condLit,
            keyHash = keyHash,
            result = result,
            lhsProducer = if (lhsMatch >= 0) entries[lhsMatch ushr 1] else null,
            lhsProducerInverted = lhsMatch >= 0 && (lhsMatch and 1) != 0,
            rhsProducer = if (rhsMatch >= 0) entries[rhsMatch ushr 1] else null,
            rhsProducerInverted = rhsMatch >= 0 && (rhsMatch and 1) != 0,
        )
        entries.add(entry)
        unblastedCount++
        insertEntry(entryIndex, keyHash)
        producerIndex.record(entryIndex, result, entry.resultBaseVar)
        if (kind == LazyBvOpKind.MUL && lhsCopy.isNotEmpty()) {
            // Bit 0 of a product is simply `lhs[0] & rhs[0]`; emitting 3 clauses propagates parity immediately.
            emitAndEquivalence(result[0], lhsCopy[0], rhsCopy[0], pendingClauses::add)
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
        return pendingClauses.flush(ctx)
    }

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        return flushPendingClauses(context)
    }

    override fun retract(decisionLevel: Int) {
        leafActive = false
    }

    fun beginQuery() {
        leafActive = false
        rootCheckPending = true
    }

    // Completed value of unassigned [variable] at the latest accepted leaf: 0 for false, 1 for true, or -1.
    fun completedBoolValue(context: SearchContext, variable: Int): Int {
        if (!leafActive) return -1
        val pIdx = producerIndex.entryOf(variable)
        if (pIdx < 0) return -1
        val producer = entries[pIdx]
        if (producer.evalStamp != checkGeneration) {
            if (producer.blasted) return -1
            val dense = (context as? SearchSession)?.denseBoolLevelAndValueOrNull()
            ensureEvaluated(context, dense, producer, allowCancel = false)
        }
        return if (producer.cachedBit(producerIndex.bitOf(pIdx, producer.resultBaseVar, variable))) 1 else 0
    }

    // Overlays all unblasted lazy-op unassigned result bits onto an independent accepted-leaf snapshot.
    fun applyCompletedValues(context: SearchContext, values: BooleanArray) {
        if (!leafActive || unblastedCount == 0) return
        val gen = checkGeneration
        val dense = (context as? SearchSession)?.denseBoolLevelAndValueOrNull()
        for (entry in entries) {
            if (entry.blasted && entry.evalStamp != gen) continue
            if (entry.evalStamp != gen) {
                ensureEvaluated(context, dense, entry, allowCancel = false)
            }
            val result = entry.result
            for (i in result.indices) {
                val variable = result[i] ushr 1
                if (variable < values.size && trailBoolValue(context, dense, variable) < 0) {
                    values[variable] = entry.cachedBit(i)
                }
            }
        }
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (pendingBlast != null || pendingClauses.isNotEmpty()) {
            val result = flushPendingClauses(context)
            if (result !is ComponentResult.Consistent) return result
        }
        if (!rootCheckPending || context.decisionLevel != 0) return ComponentResult.Consistent
        rootCheckPending = false
        val dense = (context as? SearchSession)?.denseBoolLevelAndValueOrNull()
        // At root only a clause whose entire support is fixed can refute the partial assignment.
        for (entry in entries) {
            if (entry.blasted) continue
            context.executionControls.cancellation.charge(entry.lhs.size.toLong())
            if (context.cancelled()) return ComponentResult.Indeterminate
            if (!hasAssignedBit(context, dense, entry.result)) continue
            val clause = mismatchRoot(context, dense, entry) ?: continue
            if (allAssigned(context, dense, clause)) {
                return ComponentResult.Conflict(SearchExplanation(clause))
            }
        }
        return ComponentResult.Consistent
    }

    override fun check(context: SearchContext): ComponentCheck {
        leafActive = false
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
        if (unblastedCount == 0) return ComponentCheck.Feasible
        // Registration order is topological. Unassigned results are evaluated on demand when a later assigned
        // operation or an accepted model reads them, avoiding full Boolean completion on rejected leaves.
        nextGeneration()
        val dense = (context as? SearchSession)?.denseBoolLevelAndValueOrNull()
        val cancellation = context.executionControls.cancellation
        val scanStride = PollStride()
        var pendingScanWork = 0L
        var violated = false
        var blastedThisCheck = false
        // The lemmas wait in the queue, so every operation is judged on the same assignment. The assigned bits of a
        // violated result stay facts for the operations that read them.
        for (entry in entries) {
            if (entry.blasted) continue
            if (!hasAssignedBit(context, dense, entry.result)) {
                val work = entry.result.size.toLong()
                pendingScanWork += work
                if (scanStride.due(work)) {
                    cancellation.charge(pendingScanWork)
                    pendingScanWork = 0L
                    if (context.cancelled()) return ComponentCheck.Indeterminate
                }
                continue
            }
            if (pendingScanWork > 0L) {
                cancellation.charge(pendingScanWork)
                pendingScanWork = 0L
            }
            if (!ensureDependencies(context, dense, entry)) return ComponentCheck.Indeterminate
            cancellation.charge(entry.lhs.size.toLong())
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val clause = mismatchLeaf(context, dense, entry) ?: continue
            if (!violated) {
                if (!context.consumeCheck()) return ComponentCheck.Indeterminate
                violated = true
                totalViolations++
            }
            when (recordViolationAndMaybeBlast(context, entry, allowBlast = !blastedThisCheck)) {
                BlastOutcome.BLASTED -> blastedThisCheck = true
                BlastOutcome.CANCELLED -> return ComponentCheck.Indeterminate
                // A guessed input is a premise of the lemma, never a fact on the trail.
                BlastOutcome.SKIPPED -> if (isFalsifiedClause(context, dense, clause)) {
                    return ComponentCheck.Infeasible(SearchExplanation(clause))
                } else {
                    pendingClauses.add(clause)
                }
            }
        }
        if (pendingScanWork > 0L) cancellation.charge(pendingScanWork)
        if (!violated) {
            leafActive = true
            return ComponentCheck.Feasible
        }
        context.requestPropagation()
        return flushPendingClauses(context).toCheck()
    }

    private fun mismatchRoot(context: SearchContext, dense: IntArray?, entry: LazyOpEntry): IntArray? {
        val lhs = entry.lhs
        val rhs = entry.rhs
        val kind = entry.kind
        val bitwise = kind == LazyBvOpKind.AND || kind == LazyBvOpKind.OR || kind == LazyBvOpKind.XOR
        val selected = if (kind == LazyBvOpKind.ITE && rootTruth(context, dense, entry.condLit)) lhs else rhs
        val word = !bitwise && kind != LazyBvOpKind.ITE
        val a = if (word) rootUnsigned(context, dense, lhs) else BIG_ZERO
        val b = if (word && !kind.unary) rootUnsigned(context, dense, rhs) else BIG_ZERO
        val expected = if (word) evaluateWord(entry, a, b) else BIG_ZERO
        var chunkIndex = -1
        var chunk = 0L
        for (i in entry.result.indices) {
            val assigned = trailBoolValue(context, dense, entry.result[i] ushr 1)
            if (assigned < 0) continue
            val bit = when (kind) {
                LazyBvOpKind.AND -> rootTruth(context, dense, lhs[i]) && rootTruth(context, dense, rhs[i])
                LazyBvOpKind.OR -> rootTruth(context, dense, lhs[i]) || rootTruth(context, dense, rhs[i])
                LazyBvOpKind.XOR -> rootTruth(context, dense, lhs[i]) != rootTruth(context, dense, rhs[i])
                LazyBvOpKind.ITE -> rootTruth(context, dense, selected[i])
                else -> {
                    // Root checks can skip unassigned bits, including the first bit of a word.
                    val index = i / Long.SIZE_BITS
                    if (index != chunkIndex) {
                        chunkIndex = index
                        chunk = if (index == 0) expected.toLong() else (expected shr (index * Long.SIZE_BITS)).toLong()
                    }
                    (chunk ushr (i % Long.SIZE_BITS)) and 1L != 0L
                }
            }
            if ((assigned == 1) != bit) {
                return buildConflictClause(context, entry, a, b, i, bit, root = true)
            }
        }
        return null
    }

    // Evaluates [entry] at the current leaf generation (assuming dependencies are evaluated) and returns the lowest
    // wrong bit's conflict clause, or null. All computed bits are retained on [entry] for downstream consumers.
    private fun mismatchLeaf(context: SearchContext, dense: IntArray?, entry: LazyOpEntry): IntArray? {
        val kind = entry.kind
        val a: BigInt
        val b: BigInt
        if (kind.isBitwiseOrIte()) {
            evaluateBitwiseLeaf(context, dense, entry, allUnassigned = false)
            a = BIG_ZERO
            b = BIG_ZERO
        } else {
            a = leafUnsigned(context, dense, entry.lhs, entry.lhsProducer, entry.lhsProducerInverted)
            b = if (!kind.unary) {
                leafUnsigned(context, dense, entry.rhs, entry.rhsProducer, entry.rhsProducerInverted)
            } else {
                BIG_ZERO
            }
            storeWordResult(entry, evaluateWord(entry, a, b), allUnassigned = false)
        }
        val result = entry.result
        if (result.size <= Long.SIZE_BITS) {
            val expectedWord = entry.cachedSmallValue
            for (i in result.indices) {
                val assigned = trailBoolValue(context, dense, result[i] ushr 1)
                if (assigned < 0) continue
                val bit = ((expectedWord ushr i) and 1L) != 0L
                if ((assigned == 1) != bit) {
                    return buildConflictClause(context, entry, a, b, i, bit, root = false)
                }
            }
            return null
        }
        val words = checkNotNull(entry.cachedLargeWords)
        for (i in result.indices) {
            val assigned = trailBoolValue(context, dense, result[i] ushr 1)
            if (assigned < 0) continue
            val bit = ((words[i ushr WORD_SHIFT] ushr (i and WORD_MASK)) and 1L) != 0L
            if ((assigned == 1) != bit) {
                return buildConflictClause(context, entry, a, b, i, bit, root = false)
            }
        }
        return null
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

    private fun recordViolationAndMaybeBlast(
        context: SearchContext,
        entry: LazyOpEntry,
        allowBlast: Boolean,
    ): BlastOutcome {
        entry.violationCount++
        if (!allowBlast || entry.violationCount < SmtTuning.LAZY_BV_BLAST_THRESHOLD) return BlastOutcome.SKIPPED
        return blastEntry(context, entry)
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
        expBit: Boolean,
        root: Boolean,
    ): IntArray = buildSmallConflictClause { add ->
        val dense = (context as? SearchSession)?.denseBoolLevelAndValueOrNull()
        fun litValue(lit: Int): Boolean =
            if (root) rootTruth(context, dense, lit) else leafTruth(context, dense, lit)

        fun addFalsifiedInputs(bits: IntArray, limit: Int) {
            for (i in 0 until limit) {
                val lit = bits[i]
                addFalsifiedLit(lit, litValue(lit), add)
            }
        }

        val width = entry.lhs.size
        when {
            entry.kind == LazyBvOpKind.ITE -> {
                val condition = litValue(entry.condLit)
                addFalsifiedLit(entry.condLit, condition, add)
                val selected = if (condition) entry.lhs else entry.rhs
                addFalsifiedLit(selected[mismatchBit], expBit, add)
            }
            entry.kind == LazyBvOpKind.AND || entry.kind == LazyBvOpKind.OR || entry.kind == LazyBvOpKind.XOR -> {
                val left = entry.lhs[mismatchBit]
                val right = entry.rhs[mismatchBit]
                val a = litValue(left)
                val b = litValue(right)
                val controlling = when (entry.kind) {
                    LazyBvOpKind.AND -> false
                    LazyBvOpKind.OR -> true
                    else -> null
                }
                if (a == controlling || b != controlling) addFalsifiedLit(left, a, add)
                if (a != controlling) addFalsifiedLit(right, b, add)
            }
            entry.kind == LazyBvOpKind.COMP && !expBit -> {
                val i = entry.lhs.indices.first {
                    litValue(entry.lhs[it]) != litValue(entry.rhs[it])
                }
                addFalsifiedLit(entry.lhs[i], litValue(entry.lhs[i]), add)
                addFalsifiedLit(entry.rhs[i], litValue(entry.rhs[i]), add)
            }
            (entry.kind == LazyBvOpKind.REDOR && expBit) || (entry.kind == LazyBvOpKind.REDAND && !expBit) -> {
                val lit = entry.lhs.first { litValue(it) == expBit }
                addFalsifiedLit(lit, expBit, add)
            }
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
                    addFalsifiedLit(lit, litValue(lit), add)
                }
            }
            entry.kind == LazyBvOpKind.UDIV && ub == BIG_ZERO -> addFalsifiedInputs(entry.rhs, entry.rhs.size)
            (entry.kind == LazyBvOpKind.UREM || entry.kind == LazyBvOpKind.SREM || entry.kind == LazyBvOpKind.SMOD) &&
                ub == BIG_ZERO -> {
                addFalsifiedInputs(entry.rhs, entry.rhs.size)
                val lhsBit = entry.lhs[mismatchBit]
                addFalsifiedLit(lhsBit, litValue(lhsBit), add)
            }
            entry.kind.unary -> addFalsifiedInputs(entry.lhs, entry.lhs.size)
            else -> {
                addFalsifiedInputs(entry.lhs, entry.lhs.size)
                addFalsifiedInputs(entry.rhs, entry.rhs.size)
            }
        }

        val resLit = entry.result[mismatchBit]
        add(if (expBit) resLit else (resLit xor 1))
    }

    private fun blastEntry(context: SearchContext, entry: LazyOpEntry): BlastOutcome {
        val lhsList = List(entry.lhs.size) { context.rootLiteral(entry.lhs[it], trueLit) }
        val rhsList = if (entry.rhs.isEmpty()) {
            emptyList()
        } else {
            List(entry.rhs.size) { context.rootLiteral(entry.rhs[it], trueLit) }
        }
        val estimated = estimateBlastClauses(entry.kind, lhsList, rhsList)
        val available = (earnedBlastClauseBudget() - totalBlastedClauses).coerceAtLeast(0L)
        if (estimated > available) return BlastOutcome.SKIPPED

        val state = BlastState(context)
        val circuit = BitVectorCircuit(buildBlastGates(state))
        var pairedEntry: LazyOpEntry? = null
        try {
            val outBits = when (entry.kind) {
                LazyBvOpKind.UDIV, LazyBvOpKind.UREM -> {
                    val (quotient, remainder) = circuit.unsignedDivRem(lhsList, rhsList)
                    val divides = entry.kind == LazyBvOpKind.UDIV
                    val siblingKind = if (divides) LazyBvOpKind.UREM else LazyBvOpKind.UDIV
                    val siblingHash = opKeyHash(siblingKind, -1, entry.lhs, entry.rhs)
                    val sibling = findEntry(siblingKind, -1, entry.lhs, entry.rhs, siblingHash)
                    if (sibling != null && !sibling.blasted) {
                        bindBitEquality(sibling.result, if (divides) remainder else quotient, state::emit)
                        pairedEntry = sibling
                    }
                    if (divides) quotient else remainder
                }
                LazyBvOpKind.ITE -> circuit.ite(context.rootLiteral(entry.condLit, trueLit), lhsList, rhsList)
                else -> circuit.bitsOf(entry.kind, lhsList, rhsList)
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
        if (pending.rollingBack) return rollbackPendingBlast(context, pending)
        val session = context as? SearchSession
        while (pending.allocatedCount < pending.tempGateCount) {
            val variable = session?.allocateBooleanRaw() ?: (context.allocateBoolean() ?: -1)
            if (variable < 0) {
                if (context.cancelled()) return BlastOutcome.CANCELLED
                // Atom registry exhausted without cancellation: fix already-allocated gates to false
                // so they cannot become unconstrained decision variables.
                pending.rollingBack = true
                return rollbackPendingBlast(context, pending)
            }
            val realLit = variable shl 1
            onBoolAllocated(realLit)
            pending.mappedLits[pending.allocatedCount++] = realLit
        }
        return remapPendingClauses(context, pending)
    }

    private fun remapPendingClauses(context: SearchContext, pending: PendingBlast): BlastOutcome {
        val mapped = pending.mappedLits
        val clauses = pending.rawClauses
        val cancellation = context.executionControls.cancellation
        val stride = PollStride()
        while (pending.nextClauseIndex < clauses.size) {
            val clause = clauses[pending.nextClauseIndex]
            val work = clause.size.toLong() + 1L
            if (stride.due(work) && context.cancelled()) return BlastOutcome.CANCELLED
            for (i in clause.indices) {
                val lit = clause[i]
                if (lit < 0) {
                    val idx = (lit xor Int.MIN_VALUE) ushr 1
                    clause[i] = mapped[idx] or (lit and 1)
                }
            }
            cancellation.charge(work)
            pendingClauses.add(clause)
            pending.nextClauseIndex++
            totalBlastedClauses++
        }
        markBlasted(pending.entry)
        pending.pairedEntry?.let(::markBlasted)
        pendingBlast = null
        return BlastOutcome.BLASTED
    }

    private fun markBlasted(entry: LazyOpEntry) {
        if (!entry.blasted) {
            entry.blasted = true
            unblastedCount--
        }
    }

    private fun rollbackPendingBlast(context: SearchContext, pending: PendingBlast): BlastOutcome {
        val cancellation = context.executionControls.cancellation
        val stride = PollStride()
        while (pending.rollbackIndex < pending.allocatedCount) {
            if (stride.due(1L) && context.cancelled()) return BlastOutcome.CANCELLED
            pendingClauses.add(intArrayOf(pending.mappedLits[pending.rollbackIndex++] xor 1))
            cancellation.charge(1L)
        }
        pendingBlast = null
        return BlastOutcome.SKIPPED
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
        val cells = when (kind) {
            LazyBvOpKind.MUL, LazyBvOpKind.UMULO, LazyBvOpKind.SMULO -> lhsNonZero * rhsNonZero
            LazyBvOpKind.UDIV, LazyBvOpKind.UREM,
            LazyBvOpKind.SDIV, LazyBvOpKind.SREM, LazyBvOpKind.SMOD,
            -> width * width
            LazyBvOpKind.SHL, LazyBvOpKind.LSHR, LazyBvOpKind.ASHR -> width * shiftStageCount(lhs.size)
            else -> width
        }
        return cells * kind.clausesPerCell
    }

    private fun buildBlastGates(state: BlastState): LiteralGates = object : LiteralGates(
        GateClauses(state::allocTempGate, state::emit),
    ) {
        override val one: Int get() = trueLit

        override fun step() {
            state.context.executionControls.cancellation.charge(1L)
            if (state.context.cancelled()) throw BlastAbort()
        }
    }

    private fun bindBitEquality(target: IntArray, source: List<Int>, emit: (IntArray) -> Unit) {
        for (i in target.indices) {
            val a = target[i]
            val b = source[i]
            if (a == b) continue
            val equal = equalityWithConstant(trueLit, a, b)
            when {
                a == (b xor 1) -> emit(IntArray(0))
                equal != Lit.NONE -> emit(intArrayOf(equal))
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

    private fun LazyBvOpKind.isBitwiseOrIte(): Boolean =
        this == LazyBvOpKind.AND || this == LazyBvOpKind.OR || this == LazyBvOpKind.XOR || this == LazyBvOpKind.ITE

    private fun nextGeneration() {
        if (++checkGeneration == 0) {
            for (entry in entries) entry.evalStamp = 0
            checkGeneration = 1
        }
    }

    private fun opKeyHash(kind: LazyBvOpKind, condLit: Int, lhs: IntArray, rhs: IntArray): Int {
        var h = ((kind.ordinal * 31 + condLit) * 31 + lhs.contentHashCode()) * 31 + rhs.contentHashCode()
        h = h xor (h ushr 16)
        return h
    }

    private fun findEntry(
        kind: LazyBvOpKind,
        condLit: Int,
        lhs: IntArray,
        rhs: IntArray,
        keyHash: Int,
    ): LazyOpEntry? {
        val table = entryHashTable
        if (table.isEmpty()) return null
        val mask = table.size - 1
        var slot = keyHash and mask
        while (true) {
            val stored = table[slot]
            if (stored == 0) return null
            val entry = entries[stored - 1]
            if (entry.keyHash == keyHash && entry.kind == kind && entry.condLit == condLit &&
                entry.lhs.contentEquals(lhs) && entry.rhs.contentEquals(rhs)
            ) {
                return entry
            }
            slot = (slot + 1) and mask
        }
    }

    private fun insertEntry(entryIndex: Int, keyHash: Int) {
        var table = entryHashTable
        if (table.isEmpty()) {
            table = IntArray(SmtTuning.LAZY_BV_KEY_TABLE_INITIAL_CAPACITY)
            entryHashTable = table
        } else if (entries.size.toLong() * 2L > table.size.toLong() && table.size < MAX_KEY_TABLE_CAPACITY) {
            table = growEntryTable(table)
        }
        val mask = table.size - 1
        var slot = keyHash and mask
        while (table[slot] != 0) {
            slot = (slot + 1) and mask
        }
        table[slot] = entryIndex + 1
    }

    private fun growEntryTable(oldTable: IntArray): IntArray {
        val newCapacity = oldTable.size shl 1
        val newTable = IntArray(newCapacity)
        val mask = newCapacity - 1
        for (stored in oldTable) {
            if (stored == 0) continue
            var slot = entries[stored - 1].keyHash and mask
            while (newTable[slot] != 0) {
                slot = (slot + 1) and mask
            }
            newTable[slot] = stored
        }
        entryHashTable = newTable
        return newTable
    }

    // Encodes a whole-word match as `(entryIndex shl 1) or invertedBit`, or -1 when unmatched.
    private fun matchWholeProducer(bits: IntArray): Int {
        if (bits.isEmpty() || bits.size > Long.SIZE_BITS) return -1
        val firstLit = bits[0]
        val firstVar = firstLit ushr 1
        val idx = producerIndex.entryOf(firstVar)
        if (idx < 0) return -1
        val producer = entries[idx]
        if (producer.result.size != bits.size || producerIndex.bitOf(idx, producer.resultBaseVar, firstVar) != 0) {
            return -1
        }
        val expectedXor = firstLit xor producer.result[0]
        if (expectedXor != 0 && expectedXor != 1) return -1
        for (i in 1 until bits.size) {
            if (bits[i] != (producer.result[i] xor expectedXor)) return -1
        }
        return (idx shl 1) or expectedXor
    }

    private fun ensureDependencies(
        context: SearchContext,
        dense: IntArray?,
        entry: LazyOpEntry,
    ): Boolean {
        evalStack.clear()
        pushInputDependencies(context, dense, entry)
        if (evalStack.isEmpty()) return true
        return drainEvalStack(context, dense, allowCancel = true)
    }

    private fun ensureEvaluated(
        context: SearchContext,
        dense: IntArray?,
        target: LazyOpEntry,
        allowCancel: Boolean,
    ): Boolean {
        if (target.evalStamp == checkGeneration) return true
        evalStack.clear()
        evalStack.add(target.index)
        return drainEvalStack(context, dense, allowCancel)
    }

    private fun drainEvalStack(
        context: SearchContext,
        dense: IntArray?,
        allowCancel: Boolean,
    ): Boolean {
        val gen = checkGeneration
        val cancellation = context.executionControls.cancellation
        while (!evalStack.isEmpty()) {
            val token = evalStack.last()
            evalStack.truncateTo(evalStack.size - 1)
            val expanded = token < 0
            val idx = if (expanded) token xor Int.MIN_VALUE else token
            val entry = entries[idx]
            if (entry.evalStamp == gen) continue
            if (expanded) {
                cancellation.charge(entry.lhs.size.toLong())
                if (allowCancel && context.cancelled()) {
                    evalStack.clear()
                    return false
                }
                computeLeafValue(context, dense, entry)
                continue
            }
            evalStack.add(idx or Int.MIN_VALUE)
            pushInputDependencies(context, dense, entry)
        }
        return true
    }

    private fun pushInputDependencies(
        context: SearchContext,
        dense: IntArray?,
        entry: LazyOpEntry,
    ) {
        val gen = checkGeneration
        val lp = entry.lhsProducer
        if (lp != null) {
            if (!lp.blasted && lp.evalStamp != gen) evalStack.add(lp.index)
        } else {
            pushBitDependencies(context, dense, entry.lhs)
        }
        val rp = entry.rhsProducer
        if (rp != null) {
            if (!rp.blasted && rp.evalStamp != gen) evalStack.add(rp.index)
        } else if (entry.rhs.isNotEmpty()) {
            pushBitDependencies(context, dense, entry.rhs)
        }
        if (entry.condLit >= 0 && trailLiteralTruth(context, dense, entry.condLit) < 0) {
            val pIdx = producerIndex.entryOf(entry.condLit ushr 1)
            if (pIdx >= 0) {
                val p = entries[pIdx]
                if (!p.blasted && p.evalStamp != gen) evalStack.add(pIdx)
            }
        }
    }

    private fun pushBitDependencies(
        context: SearchContext,
        dense: IntArray?,
        bits: IntArray,
    ) {
        val gen = checkGeneration
        val canCacheRun = !producerIndex.hasOverwrites
        var lastBase = 0
        var lastLast = -1
        for (lit in bits) {
            if (trailLiteralTruth(context, dense, lit) >= 0) continue
            val v = lit ushr 1
            if (v in lastBase..lastLast) continue
            val pIdx = producerIndex.entryOf(v)
            if (pIdx < 0) continue
            val p = entries[pIdx]
            if (canCacheRun && p.resultBaseVar >= 0) {
                lastBase = p.resultBaseVar
                lastLast = lastBase + p.result.size - 1
            }
            if (!p.blasted && p.evalStamp != gen) evalStack.add(pIdx)
        }
    }

    private fun computeLeafValue(context: SearchContext, dense: IntArray?, entry: LazyOpEntry) {
        val kind = entry.kind
        if (kind.isBitwiseOrIte()) {
            evaluateBitwiseLeaf(context, dense, entry, allUnassigned = true)
            return
        }
        val a = leafUnsigned(context, dense, entry.lhs, entry.lhsProducer, entry.lhsProducerInverted)
        val b = if (!kind.unary) {
            leafUnsigned(context, dense, entry.rhs, entry.rhsProducer, entry.rhsProducerInverted)
        } else {
            BIG_ZERO
        }
        storeWordResult(entry, evaluateWord(entry, a, b), allUnassigned = true)
    }

    private fun evaluateWord(entry: LazyOpEntry, a: BigInt, b: BigInt): BigInt {
        val width = entry.lhs.size
        val constants = constantsByWidth.getOrPut(width) { WordConstants(width) }
        return evaluateExact(entry.kind, a, b, constants)
    }

    private fun evaluateBitwiseLeaf(
        context: SearchContext,
        dense: IntArray?,
        entry: LazyOpEntry,
        allUnassigned: Boolean,
    ) {
        val lhs = entry.lhs
        val rhs = entry.rhs
        val kind = entry.kind
        val width = lhs.size
        if (width <= Long.SIZE_BITS) {
            entry.cachedSmallValue = when (kind) {
                LazyBvOpKind.ITE -> if (leafTruth(context, dense, entry.condLit)) {
                    leafOperandSmall(context, dense, lhs, entry.lhsProducer, entry.lhsProducerInverted)
                } else {
                    leafOperandSmall(context, dense, rhs, entry.rhsProducer, entry.rhsProducerInverted)
                }
                else -> {
                    val a = leafOperandSmall(context, dense, lhs, entry.lhsProducer, entry.lhsProducerInverted)
                    val b = leafOperandSmall(context, dense, rhs, entry.rhsProducer, entry.rhsProducerInverted)
                    when (kind) {
                        LazyBvOpKind.AND -> a and b
                        LazyBvOpKind.OR -> a or b
                        else -> a xor b
                    }
                }
            }
            entry.allResultUnassigned = allUnassigned
            entry.evalStamp = checkGeneration
            return
        }
        val wordCount = (width + WORD_MASK) ushr WORD_SHIFT
        val words = entry.cachedLargeWords ?: LongArray(wordCount).also { entry.cachedLargeWords = it }
        val selected = if (kind == LazyBvOpKind.ITE) {
            if (leafTruth(context, dense, entry.condLit)) lhs else rhs
        } else {
            EMPTY_INT_ARRAY
        }
        for (w in 0 until wordCount) {
            val start = w shl WORD_SHIFT
            val chunkWidth = minOf(Long.SIZE_BITS, width - start)
            words[w] = when (kind) {
                LazyBvOpKind.ITE -> packWordLeaf(context, dense, selected, start, chunkWidth)
                LazyBvOpKind.AND -> packWordLeaf(context, dense, lhs, start, chunkWidth) and
                    packWordLeaf(context, dense, rhs, start, chunkWidth)
                LazyBvOpKind.OR -> packWordLeaf(context, dense, lhs, start, chunkWidth) or
                    packWordLeaf(context, dense, rhs, start, chunkWidth)
                else -> packWordLeaf(context, dense, lhs, start, chunkWidth) xor
                    packWordLeaf(context, dense, rhs, start, chunkWidth)
            }
        }
        entry.allResultUnassigned = allUnassigned
        entry.evalStamp = checkGeneration
    }

    private fun storeWordResult(entry: LazyOpEntry, expected: BigInt, allUnassigned: Boolean) {
        val resultWidth = entry.result.size
        if (resultWidth <= Long.SIZE_BITS) {
            entry.cachedSmallValue = expected.toLong()
        } else {
            val wordCount = (resultWidth + WORD_MASK) ushr WORD_SHIFT
            val words = entry.cachedLargeWords ?: LongArray(wordCount).also { entry.cachedLargeWords = it }
            words[0] = expected.toLong()
            for (w in 1 until wordCount) {
                words[w] = (expected shr (w shl WORD_SHIFT)).toLong()
            }
        }
        entry.allResultUnassigned = allUnassigned
        entry.evalStamp = checkGeneration
    }

    private fun trailBoolValue(context: SearchContext, dense: IntArray?, variable: Int): Int = if (dense != null) {
        denseBoolValue(dense, variable)
    } else {
        context.rawBoolValue(variable)
    }

    private fun trailLiteralTruth(context: SearchContext, dense: IntArray?, lit: Int): Int = if (dense != null) {
        denseLiteralTruth(dense, lit)
    } else {
        context.rawLiteralTruth(lit)
    }

    private fun hasAssignedBit(context: SearchContext, dense: IntArray?, bits: IntArray): Boolean {
        if (dense != null) {
            for (lit in bits) {
                if (denseIsAssigned(dense, lit ushr 1)) return true
            }
            return false
        }
        for (lit in bits) {
            if (context.rawBoolValue(lit ushr 1) >= 0) return true
        }
        return false
    }

    private fun allAssigned(context: SearchContext, dense: IntArray?, literals: IntArray): Boolean {
        for (lit in literals) {
            if (trailBoolValue(context, dense, lit ushr 1) < 0) return false
        }
        return true
    }

    private fun isFalsifiedClause(context: SearchContext, dense: IntArray?, clause: IntArray): Boolean {
        for (lit in clause) {
            if (trailLiteralTruth(context, dense, lit) != 0) return false
        }
        return true
    }

    private fun rootTruth(context: SearchContext, dense: IntArray?, lit: Int): Boolean {
        if (lit == trueLit) return true
        if (lit == (trueLit xor 1)) return false
        val assigned = trailLiteralTruth(context, dense, lit)
        return if (assigned >= 0) assigned == 1 else !Lit.isPositive(lit)
    }

    private fun leafTruth(context: SearchContext, dense: IntArray?, lit: Int): Boolean {
        val assigned = trailLiteralTruth(context, dense, lit)
        if (assigned >= 0) return assigned == 1
        return unassignedLeafTruth(lit)
    }

    private fun unassignedLeafTruth(lit: Int): Boolean {
        val variable = lit ushr 1
        return unassignedBitTruth(lit, variable, evaluatedProducerOf(variable, checkGeneration))
    }

    private fun evaluatedProducerOf(variable: Int, gen: Int): LazyOpEntry? {
        val pIdx = producerIndex.entryOf(variable)
        if (pIdx < 0) return null
        val producer = entries[pIdx]
        return if (producer.evalStamp == gen) producer else null
    }

    private fun unassignedBitTruth(lit: Int, variable: Int, producer: LazyOpEntry?): Boolean {
        if (producer != null) {
            val bit = producerIndex.bitOf(producer.index, producer.resultBaseVar, variable)
            return producer.cachedBit(bit) == Lit.isPositive(lit)
        }
        val value = unassignedBoolValue?.invoke(variable) ?: false
        return value == Lit.isPositive(lit)
    }

    private fun leafOperandSmall(
        context: SearchContext,
        dense: IntArray?,
        bits: IntArray,
        producer: LazyOpEntry?,
        inverted: Boolean,
    ): Long {
        if (producer != null && producer.evalStamp == checkGeneration && producer.allResultUnassigned) {
            wholeProducerHits++
            val raw = producer.cachedSmallValue
            return if (inverted) raw.inv() and widthMask(bits.size) else raw
        }
        return packWordLeaf(context, dense, bits, 0, bits.size)
    }

    private fun packWordLeaf(
        context: SearchContext,
        dense: IntArray?,
        bits: IntArray,
        start: Int,
        width: Int,
    ): Long {
        if (dense == null) return packWordLeafSlow(context, bits, start, width)
        var word = 0L
        val gen = checkGeneration
        val canCacheRun = !producerIndex.hasOverwrites
        var lastProducer: LazyOpEntry? = null
        var lastBase = 0
        var lastLast = -1
        for (i in 0 until width) {
            val lit = bits[start + i]
            val truth = denseLiteralTruth(dense, lit)
            val v = lit ushr 1
            val cached = lastProducer
            val bit = when {
                truth >= 0 -> truth != 0
                cached != null && v in lastBase..lastLast -> cached.cachedBit(v - lastBase) == Lit.isPositive(lit)
                else -> {
                    val producer = evaluatedProducerOf(v, gen)
                    if (producer != null && canCacheRun && producer.resultBaseVar >= 0) {
                        lastProducer = producer
                        lastBase = producer.resultBaseVar
                        lastLast = lastBase + producer.result.size - 1
                    }
                    unassignedBitTruth(lit, v, producer)
                }
            }
            if (bit) word = word or (1L shl i)
        }
        return word
    }

    private fun packWordLeafSlow(
        context: SearchContext,
        bits: IntArray,
        start: Int,
        width: Int,
    ): Long {
        var word = 0L
        for (i in 0 until width) {
            if (leafTruth(context, null, bits[start + i])) word = word or (1L shl i)
        }
        return word
    }

    private fun leafUnsigned(
        context: SearchContext,
        dense: IntArray?,
        bits: IntArray,
        producer: LazyOpEntry?,
        inverted: Boolean,
    ): BigInt {
        if (bits.size <= Long.SIZE_BITS) {
            return bigIntOf(leafOperandSmall(context, dense, bits, producer, inverted).toULong())
        }
        fun pack(start: Int, width: Int): BigInt {
            if (width <= Long.SIZE_BITS) {
                return bigIntOf(packWordLeaf(context, dense, bits, start, width).toULong())
            }
            // A balanced merge avoids copying a growing prefix for each word.
            val lowWidth = (width - 1).takeHighestOneBit()
            val low = pack(start, lowWidth)
            val high = pack(start + lowWidth, width - lowWidth)
            return if (high == BIG_ZERO) low else (high shl lowWidth) + low
        }
        return pack(0, bits.size)
    }

    private fun packWordRoot(context: SearchContext, dense: IntArray?, bits: IntArray, start: Int, width: Int): Long {
        var word = 0L
        for (i in 0 until width) {
            if (rootTruth(context, dense, bits[start + i])) word = word or (1L shl i)
        }
        return word
    }

    private fun rootUnsigned(context: SearchContext, dense: IntArray?, bits: IntArray): BigInt {
        if (bits.size <= Long.SIZE_BITS) return bigIntOf(packWordRoot(context, dense, bits, 0, bits.size).toULong())
        fun pack(start: Int, width: Int): BigInt {
            if (width <= Long.SIZE_BITS) return bigIntOf(packWordRoot(context, dense, bits, start, width).toULong())
            // A balanced merge avoids copying a growing prefix for each word.
            val lowWidth = (width - 1).takeHighestOneBit()
            val low = pack(start, lowWidth)
            val high = pack(start + lowWidth, width - lowWidth)
            return if (high == BIG_ZERO) low else (high shl lowWidth) + low
        }
        return pack(0, bits.size)
    }

    private fun widthMask(width: Int): Long =
        if (width >= Long.SIZE_BITS) -1L else (1L shl width) - 1L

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
        var nextClauseIndex: Int = 0,
        var rollingBack: Boolean = false,
        var rollbackIndex: Int = 0,
    )

    private class BlastAbort : RuntimeException()

    private enum class BlastOutcome { BLASTED, SKIPPED, CANCELLED }

    private class WordConstants(val width: Int) {
        val modulus = BIG_ONE shl width
        val half = modulus shr 1
        val mask = modulus - BIG_ONE
    }

    private class LazyOpEntry(
        val index: Int,
        val kind: LazyBvOpKind,
        val lhs: IntArray,
        val rhs: IntArray,
        val condLit: Int,
        val keyHash: Int,
        val result: IntArray,
        val lhsProducer: LazyOpEntry?,
        val lhsProducerInverted: Boolean,
        val rhsProducer: LazyOpEntry?,
        val rhsProducerInverted: Boolean,
    ) {
        val resultBaseVar: Int = DeferredBvProducerIndex.contiguousBaseVar(result)
        var blasted: Boolean = false
        var violationCount: Int = 0
        var evalStamp: Int = 0
        var allResultUnassigned: Boolean = false
        var cachedSmallValue: Long = 0L
        var cachedLargeWords: LongArray? = null

        fun cachedBit(bitIndex: Int): Boolean = if (result.size <= Long.SIZE_BITS) {
            ((cachedSmallValue ushr bitIndex) and 1L) != 0L
        } else {
            val words = checkNotNull(cachedLargeWords)
            ((words[bitIndex ushr WORD_SHIFT] ushr (bitIndex and WORD_MASK)) and 1L) != 0L
        }
    }

    companion object {
        internal val EMPTY_INT_ARRAY = IntArray(0)
        private const val WORD_SHIFT = 6
        private const val WORD_MASK = Long.SIZE_BITS - 1
        private const val MAX_KEY_TABLE_CAPACITY = 1 shl 30

        fun shiftStageCount(width: Int): Int {
            var stages = 0
            var distance = 1
            while (distance < width) {
                stages++
                distance = minOf(width.toLong(), distance.toLong() * 2L).toInt()
            }
            return stages + 1
        }

        fun evaluateExact(kind: LazyBvOpKind, ua: BigInt, ub: BigInt, width: Int): BigInt =
            evaluateExact(kind, ua, ub, WordConstants(width))

        private fun evaluateExact(kind: LazyBvOpKind, ua: BigInt, ub: BigInt, constants: WordConstants): BigInt {
            val width = constants.width
            val modulus = constants.modulus
            val half = constants.half
            val mask = constants.mask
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
                LazyBvOpKind.AND, LazyBvOpKind.OR, LazyBvOpKind.XOR, LazyBvOpKind.ITE ->
                    error("$kind is evaluated bit by bit")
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
    }
}

// The literal of `a = b` when one of the two is constant, [one] being the true literal, or [Lit.NONE].
internal fun equalityWithConstant(one: Int, a: Int, b: Int): Int = when {
    a == one -> b
    a == (one xor 1) -> b xor 1
    b == one -> a
    b == (one xor 1) -> a xor 1
    else -> Lit.NONE
}

// The constant that [literal] has become at the root, where [trueLiteral] is the true one, or [literal] itself.
internal fun SearchContext.rootLiteral(literal: Int, trueLiteral: Int): Int {
    if (literal == trueLiteral || literal == (trueLiteral xor 1) || decisionLevel != 0) return literal
    val truth = litTruth(literal) ?: return literal
    return if (truth) trueLiteral else trueLiteral xor 1
}

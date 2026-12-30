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
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.solver.search.rawBoolValue
import com.eignex.klause.solver.search.rawLiteralTruth
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.util.PollStride
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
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
    private val onBoolAllocated: (Int) -> Unit,
    private val unassignedBoolValue: UnassignedBoolValue? = null,
) : SearchComponent, NonAssertingComponent {

    // Completed value of an unassigned Boolean variable not filled by this component.
    fun interface UnassignedBoolValue {
        operator fun invoke(variable: Int): Boolean
    }

    private var trueLit = -1
    private val entries = ArrayList<LazyOpEntry>()
    private val entryByKey = HashMap<OpKey, LazyOpEntry>()
    private val pendingClauses = PendingLemmaQueue()
    private var pendingBlast: PendingBlast? = null
    private var rootCheckPending = false
    private var unblastedCount = 0

    // Sparse overrides for unassigned result bits filled during the latest accepted leaf check.
    private var filledStates = EMPTY_BYTE_ARRAY
    private val filledVars = IntArrayList()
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
        // The key and the deferred operation share one immutable snapshot of the caller's bits.
        val key = OpKey(
            kind, condLit, canonLhs.copyOf(), if (canonRhs.isEmpty()) EMPTY_INT_ARRAY else canonRhs.copyOf(),
        )
        entryByKey[key]?.let { return it.result }
        val resultWidth = if (kind.predicate) 1 else canonLhs.size
        val result = IntArray(resultWidth) { allocateLit() }
        val entry = LazyOpEntry(
            kind = kind,
            lhs = key.lhs,
            rhs = key.rhs,
            condLit = condLit,
            result = result,
        )
        entries.add(entry)
        unblastedCount++
        entryByKey[key] = entry
        if (kind == LazyBvOpKind.MUL && canonLhs.isNotEmpty()) {
            // Bit 0 of a product is simply `lhs[0] & rhs[0]`; emitting 3 clauses propagates parity immediately.
            emitAndEquivalence(result[0], canonLhs[0], canonRhs[0], pendingClauses::add)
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
        clearFilledBits()
    }

    fun beginQuery() {
        clearFilledBits()
        rootCheckPending = true
    }

    // Completed value filled for unassigned [variable] at the latest accepted leaf: 0 for false, 1 for true, or -1.
    fun completedBoolValue(variable: Int): Int {
        if (filledVars.isEmpty() || variable !in filledStates.indices) return -1
        return when (filledStates[variable]) {
            FILLED_TRUE -> 1
            FILLED_FALSE -> 0
            else -> -1
        }
    }

    // Overlays filled unassigned result bits onto an independent accepted-leaf snapshot.
    fun applyCompletedValues(values: BooleanArray) {
        if (filledVars.isEmpty()) return
        for (i in 0 until filledVars.size) {
            val variable = filledVars[i]
            if (variable < values.size) {
                values[variable] = filledStates[variable] == FILLED_TRUE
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
        // At root only a clause whose entire support is fixed can refute the partial assignment.
        for (entry in entries) {
            if (entry.blasted) continue
            context.executionControls.cancellation.charge(entry.lhs.size.toLong())
            if (context.cancelled()) return ComponentResult.Indeterminate
            if (!hasAssignedBit(context, entry.result)) continue
            val clause = mismatch(context, entry, root = true) ?: continue
            if (allAssigned(context, clause)) {
                return ComponentResult.Conflict(SearchExplanation(clause))
            }
        }
        return ComponentResult.Consistent
    }

    override fun check(context: SearchContext): ComponentCheck {
        clearFilledBits()
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
        if (unblastedCount == 0) return ComponentCheck.Feasible
        // Registration order is topological. Each result is fresh, so a free bit can be filled once
        // and read by all later operations, including through a complemented wire.
        var violated = false
        var blastedThisCheck = false
        // The lemmas wait in the queue, so every operation is judged on the same assignment. The assigned bits of a
        // violated result stay facts for the operations that read them.
        for (entry in entries) {
            if (entry.blasted) continue
            context.executionControls.cancellation.charge(entry.lhs.size.toLong())
            if (context.cancelled()) {
                clearFilledBits()
                return ComponentCheck.Indeterminate
            }
            val clause = mismatch(context, entry, root = false) ?: continue
            if (!violated) {
                if (!context.consumeCheck()) {
                    clearFilledBits()
                    return ComponentCheck.Indeterminate
                }
                violated = true
                totalViolations++
            }
            when (recordViolationAndMaybeBlast(context, entry, allowBlast = !blastedThisCheck)) {
                BlastOutcome.BLASTED -> blastedThisCheck = true
                BlastOutcome.CANCELLED -> {
                    clearFilledBits()
                    return ComponentCheck.Indeterminate
                }
                // A guessed input is a premise of the lemma, never a fact on the trail.
                BlastOutcome.SKIPPED -> if (isFalsifiedClause(context, clause)) {
                    clearFilledBits()
                    return ComponentCheck.Infeasible(SearchExplanation(clause))
                } else {
                    pendingClauses.add(clause)
                }
            }
        }
        if (!violated) return ComponentCheck.Feasible
        clearFilledBits()
        context.requestPropagation()
        return flushPendingClauses(context).toCheck()
    }

    // The clause that refutes the lowest wrong bit of a result, or null. The free bits take their computed values.
    private fun mismatch(context: SearchContext, entry: LazyOpEntry, root: Boolean): IntArray? {
        val lhs = entry.lhs
        val rhs = entry.rhs
        val kind = entry.kind
        val bitwise = kind == LazyBvOpKind.AND || kind == LazyBvOpKind.OR || kind == LazyBvOpKind.XOR
        val selected = if (kind == LazyBvOpKind.ITE && truth(context, entry.condLit, root)) lhs else rhs
        val word = !bitwise && kind != LazyBvOpKind.ITE
        val a = if (word) unsigned(context, lhs, root) else BIG_ZERO
        val b = if (word && !kind.unary) unsigned(context, rhs, root) else BIG_ZERO
        val expected = if (word) evaluateExact(kind, a, b, lhs.size) else BIG_ZERO
        var chunkIndex = -1
        var chunk = 0L
        var clause: IntArray? = null
        for (i in entry.result.indices) {
            val literal = entry.result[i]
            val assigned = context.rawBoolValue(literal ushr 1)
            if (root && assigned < 0) continue
            val bit = when (kind) {
                LazyBvOpKind.AND -> truth(context, lhs[i], root) && truth(context, rhs[i], root)
                LazyBvOpKind.OR -> truth(context, lhs[i], root) || truth(context, rhs[i], root)
                LazyBvOpKind.XOR -> truth(context, lhs[i], root) != truth(context, rhs[i], root)
                LazyBvOpKind.ITE -> truth(context, selected[i], root)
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
            if (assigned < 0) {
                recordFilledBit(literal ushr 1, bit)
            } else if ((assigned == 1) != bit && clause == null) {
                clause = buildConflictClause(context, entry, a, b, i, bit, root)
            }
        }
        return clause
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
        fun addFalsifiedInputs(bits: IntArray, limit: Int) {
            for (i in 0 until limit) {
                val lit = bits[i]
                addFalsifiedLit(lit, truth(context, lit, root), add)
            }
        }

        val width = entry.lhs.size
        when {
            entry.kind == LazyBvOpKind.ITE -> {
                val condition = truth(context, entry.condLit, root)
                addFalsifiedLit(entry.condLit, condition, add)
                val selected = if (condition) entry.lhs else entry.rhs
                addFalsifiedLit(selected[mismatchBit], expBit, add)
            }
            entry.kind == LazyBvOpKind.AND || entry.kind == LazyBvOpKind.OR || entry.kind == LazyBvOpKind.XOR -> {
                val left = entry.lhs[mismatchBit]
                val right = entry.rhs[mismatchBit]
                val a = truth(context, left, root)
                val b = truth(context, right, root)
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
                    truth(context, entry.lhs[it], root) != truth(context, entry.rhs[it], root)
                }
                addFalsifiedLit(entry.lhs[i], truth(context, entry.lhs[i], root), add)
                addFalsifiedLit(entry.rhs[i], truth(context, entry.rhs[i], root), add)
            }
            (entry.kind == LazyBvOpKind.REDOR && expBit) || (entry.kind == LazyBvOpKind.REDAND && !expBit) -> {
                val lit = entry.lhs.first { truth(context, it, root) == expBit }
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
                    addFalsifiedLit(lit, truth(context, lit, root), add)
                }
            }
            entry.kind == LazyBvOpKind.UDIV && ub == BIG_ZERO -> addFalsifiedInputs(entry.rhs, entry.rhs.size)
            (entry.kind == LazyBvOpKind.UREM || entry.kind == LazyBvOpKind.SREM || entry.kind == LazyBvOpKind.SMOD) &&
                ub == BIG_ZERO -> {
                addFalsifiedInputs(entry.rhs, entry.rhs.size)
                val lhsBit = entry.lhs[mismatchBit]
                addFalsifiedLit(lhsBit, truth(context, lhsBit, root), add)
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
                    val sibling = entryByKey[OpKey(siblingKind, -1, entry.lhs, entry.rhs)]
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
        while (pending.allocatedCount < pending.tempGateCount) {
            val variable = context.allocateBoolean()
            if (variable == null) {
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

    private fun clearFilledBits() {
        if (filledVars.isEmpty()) return
        for (i in 0 until filledVars.size) {
            filledStates[filledVars[i]] = 0
        }
        filledVars.clear()
    }

    private fun recordFilledBit(variable: Int, value: Boolean) {
        if (variable >= filledStates.size) {
            val doubled = if (filledStates.size > Int.MAX_VALUE / 2) Int.MAX_VALUE else filledStates.size * 2
            filledStates = filledStates.copyOf(maxOf(variable + 1, doubled))
        }
        if (filledStates[variable].toInt() == 0) filledVars.add(variable)
        filledStates[variable] = if (value) FILLED_TRUE else FILLED_FALSE
    }

    private fun hasAssignedBit(context: SearchContext, bits: IntArray): Boolean {
        for (lit in bits) {
            if (context.rawBoolValue(lit ushr 1) >= 0) return true
        }
        return false
    }

    private fun allAssigned(context: SearchContext, literals: IntArray): Boolean {
        for (lit in literals) {
            if (context.rawBoolValue(lit ushr 1) < 0) return false
        }
        return true
    }

    private fun isFalsifiedClause(context: SearchContext, clause: IntArray): Boolean {
        for (lit in clause) {
            if (context.rawLiteralTruth(lit) != 0) return false
        }
        return true
    }

    private fun rootTruth(context: SearchContext, lit: Int): Boolean {
        if (lit == trueLit) return true
        if (lit == (trueLit xor 1)) return false
        val assigned = context.rawLiteralTruth(lit)
        return if (assigned >= 0) assigned == 1 else !Lit.isPositive(lit)
    }

    private fun leafTruth(context: SearchContext, lit: Int): Boolean {
        val assigned = context.rawLiteralTruth(lit)
        if (assigned >= 0) return assigned == 1
        return unassignedLeafTruth(lit)
    }

    private fun unassignedLeafTruth(lit: Int): Boolean {
        val variable = lit ushr 1
        val filled = completedBoolValue(variable)
        val value = if (filled >= 0) filled == 1 else (unassignedBoolValue?.invoke(variable) ?: false)
        return value == Lit.isPositive(lit)
    }

    private fun truth(context: SearchContext, lit: Int, root: Boolean): Boolean =
        if (root) rootTruth(context, lit) else leafTruth(context, lit)

    private fun packWord(context: SearchContext, bits: IntArray, start: Int, width: Int, root: Boolean): Long {
        var word = 0L
        if (root) {
            for (i in 0 until width) {
                if (rootTruth(context, bits[start + i])) word = word or (1L shl i)
            }
        } else {
            for (i in 0 until width) {
                if (leafTruth(context, bits[start + i])) word = word or (1L shl i)
            }
        }
        return word
    }

    private fun unsigned(context: SearchContext, bits: IntArray, root: Boolean): BigInt {
        if (bits.size <= Long.SIZE_BITS) return bigIntOf(packWord(context, bits, 0, bits.size, root).toULong())
        fun pack(start: Int, width: Int): BigInt {
            if (width <= Long.SIZE_BITS) return bigIntOf(packWord(context, bits, start, width, root).toULong())
            // A balanced merge avoids copying a growing prefix for each word.
            val lowWidth = (width - 1).takeHighestOneBit()
            val low = pack(start, lowWidth)
            val high = pack(start + lowWidth, width - lowWidth)
            return if (high == BIG_ZERO) low else (high shl lowWidth) + low
        }
        return pack(0, bits.size)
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

    private class OpKey(
        val kind: LazyBvOpKind,
        val condLit: Int,
        val lhs: IntArray,
        val rhs: IntArray,
    ) {
        override fun equals(other: Any?): Boolean =
            other is OpKey && kind == other.kind && condLit == other.condLit &&
                lhs.contentEquals(other.lhs) && rhs.contentEquals(other.rhs)

        override fun hashCode(): Int =
            ((kind.hashCode() * 31 + condLit) * 31 + lhs.contentHashCode()) * 31 + rhs.contentHashCode()
    }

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
        private val EMPTY_BYTE_ARRAY = ByteArray(0)
        private const val FILLED_FALSE: Byte = 1
        private const val FILLED_TRUE: Byte = 2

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

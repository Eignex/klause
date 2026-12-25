package com.eignex.klause.backtrack

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.stats.SearchStatsSink
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList

// Retained preparation avoids buying the same occurrence index on each short slice.
internal class Subsumption(
    private val tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
) : InprocessingPass {
    override val preservesVariables: Boolean get() = true
    override val spending = InprocessingSpending(InprocessingKind.Subsumption)
    private var cursor = 0
    private var pending: SubsumptionSlice? = null

    override fun reset() {
        cursor = 0
        pending = null
    }

    override fun run(
        session: PropagationSession,
        params: BacktrackParams,
        stats: SearchStatsSink?,
        containingWork: Long,
    ) {
        if (pending?.revision != session.learnedClauseRevision) pending = null
        if (!session.canSimplifyRoot || session.learnedClauseCount < 2) return
        spending.run(session, params, stats, containingWork = containingWork) { budget ->
            val slice = pending?.takeIf { it.revision == session.learnedClauseRevision }
                ?: SubsumptionSlice(session, cursor, params.subsumeBatch, tuning).also { pending = it }
            if (slice.advance(session, budget)) {
                cursor = if (slice.revision == session.learnedClauseRevision) slice.nextCursor else 0
                pending = null
            }
        }
    }
}

internal fun subsume(
    session: PropagationSession,
    params: BacktrackParams,
    startCursor: Int,
    stats: SearchStatsSink? = null,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
): Int {
    if (!session.canSimplifyRoot || session.learnedClauseCount < 2) return startCursor
    var next = startCursor
    InprocessingSpending(InprocessingKind.Subsumption, tuning).run(session, params, stats) {
        val slice = SubsumptionSlice(session, startCursor, params.subsumeBatch, tuning)
        slice.advance(session, it)
        next = if (slice.revision == session.learnedClauseRevision) slice.nextCursor else 0
    }
    return next
}

private class SubsumptionSlice(
    session: PropagationSession,
    start: Int,
    batch: Int,
    private val tuning: BacktrackTuning,
) {
    val revision = session.learnedClauseRevision
    private val count = session.learnedClauseCount
    private val size = minOf(count, batch.coerceAtLeast(1), tuning.subsumptionIndexClauses)
    var nextCursor = start.takeIf { it in 0 until count } ?: 0
        private set
    private val ids = IntArray(size)
    private val literals = arrayOfNulls<IntArray>(size)
    private val signatures = LongArray(size)
    private val occurrences = HashMap<Int, IntArrayList>()
    private var built = 0
    private var indexed = 0
    private var literalCount = 0
    private var target = 0
    private var literal = 0
    private var polarity = 0
    private var occurrence = 0
    private var strengthened: IntArray? = null
    private val derived = DerivedClauseBatch()

    init {
        session.chargeInprocessingWork(3L * size)
    }

    fun advance(session: PropagationSession, budget: InprocessingBudget): Boolean {
        while (built < size) {
            if (!budget.visit()) return false
            val id = nextCursor
            nextCursor = (nextCursor + 1) % count
            ids[built] = id
            budget.note("Candidates")
            val length = session.learnedClauseLiteralCount(id)
            val literalLimit = tuning.rootLiteralLimit
            if (length > literalLimit - literalCount) budget.note("Oversized")
            val row = session.rootClauseLiterals(session.problem.numFactors + id,
                literalLimit - literalCount)?.takeIf { it.size >= 2 }
            if (row != null) {
                // Copying and sorting are bounded by the retained literal ceiling.
                budget.charge(row.size * (2 + ceilLog2(row.size)))
                literals[built] = row.copyOf().also { it.sort() }
                signatures[built] = signatureOf(row)
                literalCount += row.size
                budget.note("Eligible")
            }
            built++
        }
        while (indexed < size) {
            if (!budget.visit()) return false
            literals[indexed]?.let { occurrences.getOrPut(it[0]) { IntArrayList() }.add(indexed) }
            indexed++
        }
        while (target < size) {
            if (budget.stopped()) return false
            val c = literals[target]
            if (c == null || ids[target] in derived.dropped || literal >= c.size) {
                finishTarget(session)
                continue
            }
            val key = if (polarity == 0) c[literal] else Lit.negate(c[literal])
            val list = occurrences[key]
            if (list == null || occurrence >= list.size) {
                if (polarity++ == 1) {
                    literal++
                    polarity = 0
                }
                occurrence = 0
                continue
            }
            if (!budget.visit()) return false
            val other = list[occurrence++]
            if (other == target || ids[other] in derived.dropped) continue
            val d = literals[other] ?: continue
            if (d.size > c.size || (signatures[other] and signatures[target].inv()) != 0L) continue
            if (!budget.visit(d.size * (1 + ceilLog2(c.size)))) {
                occurrence--
                return false
            }
            val flipped = subsetWithOneFlip(d, c) ?: continue
            if (flipped == NO_FLIP) {
                derived.dropped.add(ids[target])
            } else if (strengthened == null && c.size > 2) {
                budget.charge(c.size)
                strengthened = c.filter { it != flipped }.toIntArray()
            }
        }
        return derived.install(session, budget)
    }

    private fun finishTarget(session: PropagationSession) {
        strengthened?.takeUnless { ids[target] in derived.dropped }?.let {
            derived.replace(session, ids[target], it)
        }
        target++
        literal = 0
        polarity = 0
        occurrence = 0
        strengthened = null
    }
}

private const val NO_FLIP = -1

private fun subsetWithOneFlip(d: IntArray, c: IntArray): Int? {
    var flipped = NO_FLIP
    for (lit in d) {
        if (c.binarySearchInt(lit) >= 0) continue
        val neg = Lit.negate(lit)
        if (flipped == NO_FLIP && c.binarySearchInt(neg) >= 0) {
            flipped = neg
            continue
        }
        return null
    }
    return flipped
}

private fun signatureOf(literals: IntArray): Long {
    var sig = 0L
    for (lit in literals) sig = sig or (1L shl (Lit.variable(lit) * SIG_MIX ushr SIG_SHIFT))
    return sig
}

private fun ceilLog2(value: Int): Int = Int.SIZE_BITS - (value - 1).countLeadingZeroBits()
private const val SIG_MIX = 0x9E3779B1.toInt()
private const val SIG_SHIFT = 26

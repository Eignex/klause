package com.eignex.klause.solver.resources

import com.eignex.klause.util.WorkCounter
import com.eignex.kumulant.core.Concurrency
import com.eignex.util.concurrent.Mutex
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

internal class NodeAllowance private constructor(
    val limit: Long,
    private val ledger: Ledger,
    private val parent: NodeAllowance?,
) {
    constructor(limit: Long) : this(limit, Ledger(), null)

    init {
        require(limit >= 0L) { "node budget must be nonnegative, got $limit" }
    }

    private val used = WorkCounter(Concurrency.Relaxed)
    private val moves = WorkCounter(Concurrency.Relaxed)
    private var children: List<NodeAllowance>? = null
    private val boundaryTrace = if (parent == null && limit == 4_096L) BoundaryTrace() else null

    val spent: Long get() = saturatedAdd(used.value, pricedInstructions(moves.value))
    val boundaryDiagnostic: String? get() = boundaryTrace?.summary()

    internal fun spend() {
        record(nodes = 1L, instructions = 0L)
    }

    internal fun spendMoves(count: Long) {
        if (count > 0L) record(nodes = 0L, instructions = count)
    }

    internal fun decisionsLeft(): Long {
        val remaining = (limit - spent).coerceAtLeast(0L)
        return parent?.let { minOf(remaining, it.decisionsLeft()) } ?: remaining
    }

    internal fun movesLeft(): Long {
        val capacity = instructionsFor((limit - used.value).coerceAtLeast(0L))
        val remaining = (capacity - moves.value).coerceAtLeast(0L)
        return parent?.let { minOf(remaining, it.movesLeft()) } ?: remaining
    }

    fun exhausted(): Boolean = decisionsLeft() == 0L

    internal fun quotas(count: Int): List<NodeAllowance> = mapQuotas(count) { it }

    internal fun <T> mapQuotas(count: Int, map: (List<NodeAllowance>) -> T): T {
        require(count > 0)
        val remaining = decisionsLeft()
        return ledger.lock.withLock {
            val quotas = children?.also {
                require(it.size == count) { "a solve allowance cannot be repartitioned for another worker count" }
            } ?: run {
                val share = remaining / count
                val remainder = remaining % count
                List(count) { index -> NodeAllowance(share + if (index < remainder) 1L else 0L, ledger, this) }
                    .also { children = it }
            }
            map(quotas)
        }
    }

    private fun record(nodes: Long, instructions: Long) {
        if (nodes > 0L) used.add(nodes)
        if (instructions > 0L) moves.add(instructions)
        boundaryTrace?.let { trace ->
            val decisions = used.value
            val instructionTotal = moves.value
            val after = saturatedAdd(decisions, pricedInstructions(instructionTotal))
            if (after >= limit) trace.record(decisions, instructionTotal, nodes, instructions, after)
        }
        parent?.record(nodes, instructions)
    }

    private class Ledger {
        val lock = Mutex()
    }

    // This observer is for the single-lane diagnostic. It does not linearize concurrent snapshots.
    private class BoundaryTrace {
        private var count = 0
        private var chargedDecisions = 0L
        private var chargedInstructions = 0L
        private val initial = ArrayList<String>(4)

        fun record(decisions: Long, moves: Long, nodes: Long, instructions: Long, after: Long) {
            count++
            chargedDecisions += nodes
            chargedInstructions += instructions
            if (initial.size == 4) return
            val before = saturatedAdd(decisions - nodes, pricedInstructions(moves - instructions))
            val stack = Throwable().stackTraceToString().lineSequence().drop(3).take(12)
                .joinToString("|") { it.trim().replace(';', ':') }
            initial += "$before,$after,$decisions,$moves,$nodes,$instructions,$stack"
        }

        fun summary(): String = "$count,$chargedDecisions,$chargedInstructions~${initial.joinToString("~")}"
    }
}

private fun pricedInstructions(instructions: Long): Long =
    saturatedAdd(saturatedMul(instructions / 4L, 5L), instructions % 4L * 5L / 4L)

private fun instructionsFor(work: Long): Long = work / 5L * 4L + (work % 5L * 4L + 3L) / 5L

internal const val LS_INSTRUCTIONS_PER_WORK: Double = 0.8

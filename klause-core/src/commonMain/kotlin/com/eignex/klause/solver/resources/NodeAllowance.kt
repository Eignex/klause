package com.eignex.klause.solver.resources

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.WorkCounter
import com.eignex.kumulant.core.Concurrency
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul
import kotlin.math.ceil

@InternalKlauseApi
class NodeAllowance private constructor(
    val limit: Long,
    private val parent: NodeAllowance?,
) {
    constructor(limit: Long) : this(limit, null)

    init {
        require(limit >= 0L) { "node budget must be nonnegative, got $limit" }
    }

    private val used = WorkCounter(Concurrency.Relaxed)
    private val moves = WorkCounter(Concurrency.Relaxed)

    val spent: Long get() = saturatedAdd(used.value, pricedInstructions(moves.value))

    @InternalKlauseApi
    fun spend() {
        record(nodes = 1L, instructions = 0L)
    }

    @InternalKlauseApi
    fun spendWork(work: Long) {
        if (work > 0L) record(nodes = work, instructions = 0L)
    }

    @InternalKlauseApi
    fun trackedChild(limit: Long = Long.MAX_VALUE): NodeAllowance = NodeAllowance(limit, this)

    @InternalKlauseApi
    fun spendMoves(count: Long) {
        if (count > 0L) record(nodes = 0L, instructions = count)
    }

    @InternalKlauseApi
    fun decisionsLeft(): Long {
        val remaining = (limit - spent).coerceAtLeast(0L)
        return parent?.let { minOf(remaining, it.decisionsLeft()) } ?: remaining
    }

    @InternalKlauseApi
    fun movesLeft(): Long {
        val capacity = instructionsFor((limit - used.value).coerceAtLeast(0L))
        val remaining = (capacity - moves.value).coerceAtLeast(0L)
        return parent?.let { minOf(remaining, it.movesLeft()) } ?: remaining
    }

    fun exhausted(): Boolean = decisionsLeft() == 0L

    private fun record(nodes: Long, instructions: Long) {
        if (nodes > 0L) used.add(nodes)
        if (instructions > 0L) moves.add(instructions)
        parent?.record(nodes, instructions)
    }
}

@InternalKlauseApi
fun pricedInstructions(instructions: Long): Long =
    saturatedAdd(saturatedMul(instructions / 4L, 5L), instructions % 4L * 5L / 4L)

@InternalKlauseApi
fun instructionsFor(work: Long): Long = work / 5L * 4L + (work % 5L * 4L + 3L) / 5L

// Base exchange rate between local-search moves and backtrack search nodes (4 moves per 5 nodes, i.e. 1.25 nodes per
// move). Per-move inspection and repair visits are billed separately through spendWork as auxiliary work.
@InternalKlauseApi
const val LS_INSTRUCTIONS_PER_WORK: Double = 0.8

// Converts simplex and node-LP work to approximate CP-node cost for slice accounting.
@InternalKlauseApi
const val LP_WORK_PER_NODE: Long = 600L

// Converts component theory work (such as exact polynomial arithmetic) to approximate CP-node cost for slice
// accounting; follows [LP_WORK_PER_NODE] so complete and local-search polynomial arms price work at the same rate.
@InternalKlauseApi
const val THEORY_WORK_PER_NODE: Long = LP_WORK_PER_NODE

// Converts propagation visits to approximate CP-node cost without changing slice sizes.
@InternalKlauseApi
const val PROPAGATION_WORK_PER_NODE: Long = 4_000L

@InternalKlauseApi
fun instructionAllowance(nodes: Long): Long =
    if (nodes < 0L) Long.MAX_VALUE else ceil(nodes * LS_INSTRUCTIONS_PER_WORK).toLong()

// LP work in local-search moves, at the rates a portfolio weighs a node by: LP work per node, and moves per
// node. Rounded up, so a completion is never free.
@InternalKlauseApi
fun lpWorkToMoves(lpWork: Double): Long =
    ceil(lpWork / LP_WORK_PER_NODE * LS_INSTRUCTIONS_PER_WORK).toLong().coerceAtLeast(1L)

package com.eignex.klause.solver.execution

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

// What one turn settled about a block. A turn with neither a point nor a refutation leaves the block undecided.
internal class BlockTurn(
    val outcome: String,
    val stats: SolveStats,
    val point: OpenTheoryAssignment? = null,
    // The block's proved part of the minimized objective.
    val bound: BigFraction? = null,
    val reason: TerminationReason? = null,
    val refutes: Boolean = false,
)

internal fun OpenTheoryResult.blockTurn(satisfied: String = "SAT"): BlockTurn = when (this) {
    is OpenTheoryResult.Unsat -> BlockTurn("UNSAT", stats, refutes = true)
    is OpenTheoryResult.Sat -> BlockTurn(satisfied, stats, assignment, BigFraction.ZERO)
    is OpenTheoryResult.Unknown -> BlockTurn("UNKNOWN", stats, reason = reason)
}

// Decides a model by its independent blocks: one refuted block refutes the model, while a witness or a bound needs
// every block. A route schedules the blocks by the passes it runs, and prices, starts and debits each turn itself.
internal class BlockComposer(private val blocks: List<IndependentSourceProjection>) {
    private val started = TimeSource.Monotonic.markNow()
    private val turns = arrayOfNulls<BlockTurn>(blocks.size)
    private var spent = SolveStats.EMPTY

    // Why the last turn that ended early did so.
    var reason: TerminationReason? = null
        private set

    val outcomes: List<String> get() = turns.mapNotNull { it?.outcome }
    val undecided: List<Int> get() = blocks.indices.filter { turns[it]?.point == null }
    val points: List<Pair<IndependentSourceProjection, OpenTheoryAssignment>>
        get() = blocks.indices.mapNotNull { index -> turns[index]?.point?.let { blocks[index] to it } }

    // Gives each block of pending one turn, telling it how many blocks of the pass are left with it, and returns
    // whether a turn refuted the model.
    fun pass(
        halted: () -> Boolean,
        pending: List<Int> = blocks.indices.toList(),
        turn: (index: Int, remaining: Int) -> BlockTurn,
    ): Boolean {
        for ((position, index) in pending.withIndex()) {
            if (halted()) break
            val result = turn(index, pending.size - position)
            turns[index] = result
            spent = spent.mergedWith(result.stats)
            result.reason?.let { reason = it }
            if (result.refutes) return true
        }
        return false
    }

    // The first pass gives each block a fair share, so that an easy refutation comes early. The second donates what
    // quickly solved blocks left over to the blocks that used up their share. Returns whether a turn refuted the model.
    fun passes(halted: () -> Boolean, turn: (index: Int, remaining: Int) -> BlockTurn): Boolean =
        pass(halted, turn = turn) || (outcomes.size == blocks.size && pass(halted, undecided, turn))

    // The objective bound of the whole model, or null while a block has none.
    fun bound(constant: BigFraction): BigFraction? {
        var sum = constant
        for (turn in turns) sum += turn?.bound ?: return null
        return sum
    }

    fun stats(later: SolveStats = SolveStats.EMPTY): SolveStats = spent.mergedWith(later).let {
        it.copy(run = it.run.copy(wallMs = started.elapsedNow().inWholeMilliseconds))
    }
}

// Smallest first, so that an easy refutation comes early; blocks that weigh in the objective follow the others.
internal fun List<IndependentSourceProjection>.smallestFirst(
    hasObjective: (IndependentSourceProjection) -> Boolean = { false },
): List<IndependentSourceProjection> = sortedWith(
    compareBy<IndependentSourceProjection>(
        { if (hasObjective(it)) 1 else 0 },
        { it.bools.size + it.ints.size + it.reals.size },
        { it.factors.size },
    ),
)

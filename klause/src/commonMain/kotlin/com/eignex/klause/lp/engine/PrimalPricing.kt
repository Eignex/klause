package com.eignex.klause.lp.engine

import com.eignex.util.concurrent.ExecutionScope

// Each lane follows the serial visit order within its range. The owner resolves equal scores in
// ascending range order and is the only writer of the pivot, work ledger and progress trace.
internal class PrimalPricing(
    private val status: Array<VarStatus>,
    private val fixed: BooleanArray,
    private val costs: DoubleArray,
    private val weights: DoubleArray?,
    private val tolerance: Double,
    private val scope: ExecutionScope?,
) {
    private val width = minOf(scope?.parallelism ?: 1, maxOf(1, status.size / PRICING_COLUMNS_PER_LANE))
    private val candidates = Array(width) { Candidate() }

    class Candidate {
        var column = -1
        var atLower = true
        var score = 0.0
        var visited = 0
    }

    fun select(bland: Boolean): Candidate {
        if (bland || width == 1) return scan(candidates[0], 0, status.size, bland)
        checkNotNull(scope).forkJoin(width) { lane ->
            val start = (status.size.toLong() * lane / width).toInt()
            val end = (status.size.toLong() * (lane + 1) / width).toInt()
            scan(candidates[lane], start, end, false)
        }
        var best = candidates[0]
        var visited = 0
        for (candidate in candidates) {
            visited += candidate.visited
            if (candidate.score > best.score) best = candidate
        }
        best.visited = visited
        return best
    }

    private fun scan(result: Candidate, start: Int, end: Int, bland: Boolean): Candidate {
        var column = -1
        var lower = true
        var score = 0.0
        var visited = 0
        for (j in start until end) {
            val side = status[j]
            if (side == VarStatus.BASIC || fixed[j]) continue
            visited++
            val cost = costs[j]
            val atLower = side == VarStatus.AT_LOWER || (side == VarStatus.FREE && cost < 0.0)
            val gain = if (atLower) -cost else cost
            if (gain <= tolerance) continue
            val value = if (weights == null || bland) gain else gain * gain / weights[j]
            if (bland || value > score) {
                column = j
                lower = atLower
                score = value
                if (bland) break
            }
        }
        result.column = column
        result.atLower = lower
        result.score = score
        result.visited = visited
        return result
    }
}

package com.eignex.klause.count

import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.ln
import kotlin.random.Random

// Approximate projected model counting (ApproxMC2): S. Chakraborty, K. S. Meel, M. Y. Vardi, "Algorithmic
// Improvements in Approximate Counting for Probabilistic Inference: From Linear to Logarithmic SAT Calls",
// IJCAI 2016, https://www.ijcai.org/Abstract/16/503
//
// XOR hashes are appended as one GaussianXor system and each cell is enumerated by the backtrack solver. The
// count is within a `(1 ± ε)` factor with probability at least `1 - δ`: the median of `t = ⌈17·log2(3/δ)⌉`
// iterations, each estimating `cellCount · 2^m` for the smallest hash prefix `m` whose cell holds at most
// `thresh = 1 + 9.84·(1 + ε/(1+ε))·(1 + 1/ε)²` projected models.
internal object ApproxMC {

    internal data class Estimate(val count: Count, val log2Estimate: Double)

    fun run(problem: BakedProblem, config: ApproxCountConfig): Count =
        estimate(problem, config).count

    internal fun estimate(problem: BakedProblem, config: ApproxCountConfig): Estimate {
        val result = count(problem, config)
        return result.copy(count = result.count.copy(semantics = problem.semantics))
    }

    private fun count(problem: BakedProblem, config: ApproxCountConfig): Estimate {
        val cancellation = config.cancellation
        if (cancellation()) {
            return Estimate(
                Count(estimate = 0L, lower = 0L, upper = Long.MAX_VALUE, exact = false, confidence = 0.0),
                Double.NEGATIVE_INFINITY,
            )
        }
        val ctx = CellContext.resolve(problem, config.samplingSet, config.intSamplingSet, cancellation)
        if (cancellation()) {
            return Estimate(
                Count(estimate = 0L, lower = 0L, upper = Long.MAX_VALUE, exact = false, confidence = 0.0),
                Double.NEGATIVE_INFINITY,
            )
        }
        val eps = config.epsilon
        val thresh = threshold(eps)

        val base = cellCount(ctx, hashes = emptyList(), cap = thresh, cancellation = cancellation)
        if (base.complete) {
            val c = base.count.toLong()
            val log2C = if (c > 0L) log2(c.toDouble()) else Double.NEGATIVE_INFINITY
            return Estimate(Count(estimate = c, lower = c, upper = c, exact = true, confidence = 1.0), log2C)
        }

        if (!base.capped) {
            val lo = base.count.toLong()
            return Estimate(
                Count(estimate = lo, lower = lo, upper = Long.MAX_VALUE, exact = false, confidence = 0.0),
                Double.NEGATIVE_INFINITY,
            )
        }
        val t = iterationCount(config.delta)
        val baseSeed = config.seed ?: Random.Default.nextLong()
        val estimates = ArrayList<CoreResult>(t)
        // Seed each iteration's m-search from the previous iteration's transition point (ApproxMC2).
        var prevM = 1
        for (i in 0 until t) {
            if (cancellation()) break
            val res = core(ctx, thresh, seed = baseSeed + i.toLong(), startM = prevM, cancellation = cancellation)
                ?: break
            estimates.add(res)
            prevM = res.mStar
        }
        if (estimates.size < t) {
            // Dropping interrupted iterations changes both the sample size and its distribution, so
            // the requested confidence does not follow from the surviving cells.
            val lo = base.count.toLong()
            return Estimate(
                Count(estimate = lo, lower = lo, upper = Long.MAX_VALUE, exact = false, confidence = 0.0),
                Double.NEGATIVE_INFINITY,
            )
        }
        val med = median(estimates)
        val estimate = scaleCellCount(med.cellCount, med.hashes)
        val log2Est = log2(med.cellCount.toDouble()) + med.hashes.toDouble()
        // The (ε, δ) guarantee: the true count lies in [estimate/(1+ε), estimate·(1+ε)] w.p. ≥ 1-δ.
        val lower = floor(estimate / (1.0 + eps)).toLong()
        val upper = ceil(estimate * (1.0 + eps)).toLong()
        return Estimate(
            Count(estimate = estimate, lower = lower, upper = upper, exact = false, confidence = 1.0 - config.delta),
            log2Est,
        )
    }

    // Represents the exact unsaturated estimate `cellCount * 2^hashes` (`cellCount >= 1`, `hashes >= 0`).
    private class CoreResult(val cellCount: Int, val hashes: Int, val mStar: Int) : Comparable<CoreResult> {
        override fun compareTo(other: CoreResult): Int {
            val bitsA = Int.SIZE_BITS - cellCount.countLeadingZeroBits()
            val bitsB = Int.SIZE_BITS - other.cellCount.countLeadingZeroBits()
            val msbA = (bitsA - 1).toLong() + hashes.toLong()
            val msbB = (bitsB - 1).toLong() + other.hashes.toLong()
            if (msbA != msbB) return msbA.compareTo(msbB)
            val normA = cellCount shl (Int.SIZE_BITS - 1 - bitsA)
            val normB = other.cellCount shl (Int.SIZE_BITS - 1 - bitsB)
            return normA.compareTo(normB)
        }
    }

    // Lazy prefix cache over one random hash family; draws rows on demand while polling cancellation.
    private class LazyCellOracle(
        private val ctx: CellContext,
        private val thresh: Int,
        seed: Long,
        private val cancellation: ExecutionControl,
    ) {
        private val family = XorHashFamily(ctx.hashDomain, seed)
        private val drawnHashes = ArrayList<Xor>()
        private val cache = MutableIntObjectMap<CellResult>()
        var interrupted: Boolean = false
            private set

        fun cellAt(m: Int): CellResult? {
            cache.get(m)?.let { return it }
            while (drawnHashes.size < m) {
                val next = family.drawNext(cancellation)
                if (next == null) {
                    interrupted = true
                    return null
                }
                drawnHashes.add(next)
            }
            val res = cellCount(ctx, drawnHashes.subList(0, m), cap = thresh, cancellation = cancellation)
            cache.put(m, res)
            return res
        }

        // fits(m): the m-hash cell holds ≤ thresh projections; fits(0) is false (caller checked base).
        fun fits(m: Int): Boolean {
            if (cancellation()) {
                interrupted = true
                return false
            }
            val cell = cellAt(m) ?: return false
            if (!cell.complete && !cell.capped) interrupted = true
            return cell.complete
        }
    }

    // One iteration over a nested hash sequence. The cell count is non-increasing in m, so a galloping and
    // bisection search seeded from the previous transition finds the smallest fitting m in O(log n) solves. An
    // empty (over-split) cell recovers with thresh · 2^(m-1) rather than discarding the run, which would bias the
    // median upward. Null when no prefix fits or a cell was interrupted.
    private fun core(
        ctx: CellContext,
        thresh: Int,
        seed: Long,
        startM: Int,
        cancellation: ExecutionControl,
    ): CoreResult? {
        val n = ctx.hashDomain.size
        if (n == 0 || cancellation()) return null
        val oracle = LazyCellOracle(ctx, thresh, seed, cancellation)

        // Gallop out from the pivot to bracket lo (largest known non-fitting) < hi (smallest fitting).
        val pivot = startM.coerceIn(1, n)
        val pivotFits = oracle.fits(pivot)
        if (oracle.interrupted) return null
        val bracket = if (pivotFits) gallopDown(oracle, pivot) else gallopUp(oracle, pivot, n)
        if (oracle.interrupted || bracket == null) return null

        // Bisect (low, high]: !fits(low), fits(high).
        var low = bracket.first
        var high = bracket.second
        while (high - low > 1) {
            val mid = low + (high - low) / 2
            val midFits = oracle.fits(mid)
            if (oracle.interrupted) return null
            if (midFits) high = mid else low = mid
        }
        val mStar = high

        val cell = oracle.cellAt(mStar) ?: return null
        if (cell.count > 0) return CoreResult(cell.count, mStar, mStar)
        return CoreResult(thresh, mStar - 1, mStar) // empty cell: recover from mStar-1
    }

    private fun gallopDown(oracle: LazyCellOracle, pivot: Int): Pair<Int, Int>? {
        var hi = pivot
        var step = 1
        var lo = 0
        while (hi > step) {
            val candidate = hi - step
            if (!oracle.fits(candidate)) {
                lo = candidate
                break
            }
            hi = candidate
            step = if (step <= hi / 2) step * 2 else hi
        }
        return if (oracle.interrupted) null else lo to hi
    }

    private fun gallopUp(oracle: LazyCellOracle, pivot: Int, n: Int): Pair<Int, Int>? {
        var probe = pivot
        var step = 1
        while (probe < n) {
            val candidate = if (n - probe <= step) n else probe + step
            if (oracle.fits(candidate)) return probe to candidate
            if (oracle.interrupted) return null
            probe = candidate
            val remaining = n - probe
            step = if (step <= remaining / 2) step * 2 else remaining
        }
        return null // finest cell still over thresh
    }

    internal fun scaleCellCount(count: Int, hashes: Int): Long = when {
        count == 0 -> 0L
        hashes >= Long.SIZE_BITS - 1 || count.toLong() > (Long.MAX_VALUE shr hashes) -> Long.MAX_VALUE
        else -> count.toLong() shl hashes
    }

    private fun threshold(epsilon: Double): Int {
        val factor = (1.0 + epsilon / (1.0 + epsilon)) * (1.0 + 1.0 / epsilon) * (1.0 + 1.0 / epsilon)
        return ceil(1.0 + 9.84 * factor).toInt()
    }

    // Forced odd so the median is unambiguous. Subtracting logs avoids 3.0 / delta overflowing on subnormal delta.
    internal fun iterationCount(delta: Double): Int {
        val t = ceil(17.0 * ((ln(3.0) - ln(delta)) / ln(2.0))).toInt().coerceAtLeast(1)
        return if (t % 2 == 0) t + 1 else t
    }

    private fun median(values: MutableList<CoreResult>): CoreResult {
        values.sort()
        return values[values.size / 2]
    }

    private fun log2(x: Double): Double = ln(x) / ln(2.0)
}

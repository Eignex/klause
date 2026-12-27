package com.eignex.klause.count

import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.ln
import kotlin.math.roundToInt
import kotlin.random.Random

// Near-uniform XOR-hashed sampling (UniGen2), an accuracy-validation tool for measuring how biased the cheap
// sampling path is: S. Chakraborty, D. J. Fremont, K. S. Meel, S. A. Seshia, M. Y. Vardi, "On Parallel Scalable
// Uniform SAT Witness Generation", TACAS 2015, https://doi.org/10.1007/978-3-662-46681-0_25
//
// Estimates the projected count C once with ApproxMC. A small enough C is enumerated and sampled exactly. Otherwise
// it draws `m ≈ log2(C / pivot)` hashes and picks uniformly from a cell whose size lands in [loThresh, hiThresh],
// retrying out-of-band cells with a fresh family until a usable cell is found or cancellation stops it. It throws
// SamplingStoppedException rather than yield a sample without that guarantee.
internal object UniGen {

    fun samples(problem: BakedProblem, config: SamplingConfig): Sequence<Sample> = sequence {
        val cancellation = config.cancellation
        val kappa = config.tolerance
        val pivot = ceil(4.03 * (1.0 + 1.0 / kappa) * (1.0 + 1.0 / kappa)).toInt()
        val loThresh = floor(pivot / (1.0 + kappa)).toInt().coerceAtLeast(1)
        val hiThresh = ceil(1.0 + (1.0 + kappa) * pivot).toInt()

        val approx = ApproxMC.estimate(
            problem,
            ApproxCountConfig(
                epsilon = config.countEpsilon,
                delta = config.countDelta,
                samplingSet = config.samplingSet,
                intSamplingSet = config.intSamplingSet,
                seed = config.seed,
                cancellation = cancellation,
            ),
        )
        val estimate = approx.count
        val count = estimate.estimate
        if (count == 0L && estimate.exact) return@sequence
        if (estimate.confidence == 0.0) throw SamplingStoppedException(SamplingStopReason.CountUndecided)

        val ctx = CellContext.resolve(problem, config.samplingSet, config.intSamplingSet, cancellation)
        if (cancellation()) throw SamplingStoppedException(SamplingStopReason.NoUsableCell)

        var seedCounter = config.seed ?: Random.Default.nextLong()

        // Gate on the bounded enumeration, not the lossy estimate: a capped set is a search-order-biased
        // truncation, so it falls through to hashing.
        if (count <= hiThresh) {
            val all = cellCount(ctx, hashes = emptyList(), cap = hiThresh, cancellation = cancellation)
            if (all.complete) {
                if (all.representatives.isEmpty()) return@sequence
                while (true) {
                    val rng = Random(seedCounter++)
                    yield(all.representatives[rng.nextInt(all.representatives.size)])
                    if (cancellation.stoppedAfter()) {
                        throw SamplingStoppedException(SamplingStopReason.NoUsableCell)
                    }
                }
            }
            if (cancellation() || all.indeterminate) {
                throw SamplingStoppedException(SamplingStopReason.NoUsableCell)
            }
        }

        // Otherwise hash down to a cell in the target band, then pick uniformly within it.
        // Use the unsaturated log2 estimate so counts past Long.MAX_VALUE pick the true hash depth.
        val mStar = (approx.log2Estimate - log2(pivot.toDouble())).roundToInt()
            .coerceIn(0, ctx.hashDomain.size)
        val sampler = CellSampler(ctx, mStar, loThresh, hiThresh)
        while (true) {
            if (cancellation.stoppedAfter()) {
                throw SamplingStoppedException(SamplingStopReason.NoUsableCell)
            }
            when (val draw = sampler.draw(seedCounter++, cancellation)) {
                is DrawOutcome.Sampled -> yield(draw.sample)
                DrawOutcome.Rejected -> Unit
                DrawOutcome.Undecidable -> throw SamplingStoppedException(SamplingStopReason.NoUsableCell)
            }
        }
    }

    private sealed interface DrawOutcome {
        data class Sampled(val sample: Sample) : DrawOutcome
        data object Rejected : DrawOutcome
        data object Undecidable : DrawOutcome
    }

    private class CellSampler(
        private val ctx: CellContext,
        private val mStar: Int,
        private val loThresh: Int,
        private val hiThresh: Int,
    ) {
        private var unhashedOverCap = false

        fun draw(seed: Long, cancellation: ExecutionControl): DrawOutcome {
            val n = ctx.hashDomain.size
            val family = XorHashFamily(ctx.hashDomain, seed)
            val drawnHashes = ArrayList<Xor>()
            val rng = Random(seed * 0x9E3779B97F4A7C15uL.toLong() + 1)
            val lo = (mStar - 1).coerceAtLeast(0)
            val hi = (mStar + 1).coerceAtMost(n)
            var sawIndeterminate = false
            for (m in lo..hi) {
                if (cancellation()) return DrawOutcome.Rejected
                if (m == 0 && unhashedOverCap) continue
                while (drawnHashes.size < m) {
                    val next = family.drawNext(cancellation) ?: return DrawOutcome.Rejected
                    drawnHashes.add(next)
                }
                val cell = cellCount(ctx, drawnHashes.subList(0, m), cap = hiThresh, cancellation = cancellation)
                // Every hash family has the same zero-hash cell in this conditioned projection.
                if (m == 0 && cell.capped) unhashedOverCap = true
                if (cell.complete && cell.count in loThresh..hiThresh) {
                    return DrawOutcome.Sampled(cell.representatives[rng.nextInt(cell.representatives.size)])
                }
                if (cell.indeterminate && !cancellation()) sawIndeterminate = true
            }
            return if (sawIndeterminate) DrawOutcome.Undecidable else DrawOutcome.Rejected
        }
    }

    private fun log2(x: Double): Double = ln(x) / ln(2.0)
}

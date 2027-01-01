package com.eignex.klause.lp.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbLocalRow
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.lpRejection
import com.eignex.klause.bnb.toRejectedLp
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.lp
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

// Depth-and-cadence gate for non-root tree-node cut separation shared by finite and linear B&B adapters.
@InternalKlauseApi
class BnbNodeCutSchedule(private val tuning: BnbTuning) {
    private var opportunities: Long = 0L

    fun isDepthEligible(depth: Int): Boolean =
        depth > 0 && depth <= tuning.nodeCutMaxDepth && tuning.nodeCutMaxCuts > 0

    fun shouldSeparate(depth: Int): Boolean {
        if (!isDepthEligible(depth)) return false
        val opportunity = opportunities++
        return depth <= tuning.nodeCutFullDepth || (opportunity % tuning.nodeCutCadence) == 0L
    }
}

// Depth-and-cadence gate for periodic node heuristics (runs at every node up to `fullDepth`, then every `cadence`).
@InternalKlauseApi
class BnbDepthCadence(
    private val fullDepth: Int,
    private val cadence: Long,
) {
    private var attempts: Long = 0L

    fun shouldRun(depth: Int): Boolean = depth <= fullDepth || attempts++ % cadence == 0L
}

@InternalKlauseApi
fun isCutTailingOff(
    previousObjective: Double,
    nextObjective: Double,
    relativeTolerance: Double,
): Boolean = previousObjective.isFinite() &&
    nextObjective.isFinite() &&
    nextObjective - previousObjective <= relativeTolerance * maxOf(1.0, abs(previousObjective))

// Drives multi-round node/spatial cut separation over a `BnbNodeLpDriver`, keeping the latest
// non-fallback optimum along with the strongest certified float and exact bounds proved by any round.
@InternalKlauseApi
class BnbNodeCutRounds(
    private val driver: BnbNodeLpDriver,
    private val sink: SolveStatsSink,
    private val initial: BnbNodeLpResult.Optimal,
    private val minPrimalSize: Int,
    private val numericalMode: Boolean,
) {
    var current: BnbNodeLpResult.Optimal = initial
        private set
    var iterations: Int = 0
        private set
    var finished: Boolean = false
        private set
    private var bestBound = initial.certifiedBound
    private var bestExactBound = initial.exactBound
    private var refined = false

    // Appends `cuts`, re-solves warm-started through `solve`, and returns a terminal result if the node ends.
    fun resolve(
        cuts: List<BnbLocalRow>,
        stop: ExecutionControl,
        solve: (Basis?) -> BnbNodeLpResult,
    ): BnbNodeLpResult? {
        driver.applyNodeEdits(emptyList(), cuts, stop).lpRejection(stop)
            ?.let { return it.toRejectedLp(exactCertified = !numericalMode, iterations) }
        sink.lp.observeCuts(cuts.size)
        return absorb(solve(current.lpBasis), stop)
    }

    fun absorb(next: BnbNodeLpResult, stop: ExecutionControl): BnbNodeLpResult? {
        when (next) {
            is BnbNodeLpResult.Infeasible -> return BnbNodeLpResult.Infeasible(
                exactCertified = next.exactCertified,
                evidence = next.evidence,
                iterations = iterations + next.iterations,
            )
            is BnbNodeLpResult.Indeterminate -> {
                iterations += next.iterations
                if (stop() || next.paused) {
                    return BnbNodeLpResult.Indeterminate(
                        paused = next.paused,
                        reason = next.reason,
                        iterations = iterations,
                    )
                }
                finished = true
            }
            is BnbNodeLpResult.Optimal -> {
                val exact = next.exactBound
                val best = bestExactBound
                if (exact != null && (best == null || exact > best)) bestExactBound = exact
                if (next.isFallback || next.primal.size < minPrimalSize) {
                    iterations += next.iterations
                    raiseBound(next.certifiedBound)
                    finished = true
                } else {
                    adopt(next)
                }
            }
            is BnbNodeLpResult.Unbounded -> {
                iterations += next.iterations
                finished = true
            }
        }
        return null
    }

    fun adopt(next: BnbNodeLpResult.Optimal) {
        iterations += next.iterations
        raiseBound(next.certifiedBound)
        current = next
        refined = true
    }

    private fun raiseBound(bound: Double) {
        if (bound.isFinite() && bound > bestBound) bestBound = bound
    }

    fun result(): BnbNodeLpResult.Optimal {
        if (!refined && bestBound == initial.certifiedBound && bestExactBound == initial.exactBound) return initial
        return BnbNodeLpResult.Optimal(
            objective = current.objective,
            certifiedBound = bestBound,
            exactBound = bestExactBound,
            primal = current.primal,
            duals = current.duals,
            basis = current.lpBasis,
            iterations = iterations,
            exactEvidence = current.exactEvidence,
            isFallback = current.isFallback,
        )
    }
}

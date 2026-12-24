package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.evidence.QuadraticEngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.QuadraticWitnessPublication
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.publishedDouble
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticCertificate
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl

/**
 * What one quadratic worker has established: its incumbent, root bound and closed branches, and the certified
 * result they add up to. Incumbents and bounds are in source direction.
 */
internal class QuadraticIncumbentLedger(
    private val identity: ModelIdentity,
    private val scope: QuadraticEngineInvocation?,
    private val sense: ObjectiveSense,
    // Direction of the recorded branch limits. Converting costs native work, so only the final limit is converted.
    private val limitSense: ObjectiveSense,
    private val gapTolerance: OptimalityTolerance?,
    private val strategy: PolynomialStrategyParams,
    private val engine: FiniteEngine,
    private val native: QuadraticNativeScope,
    private val runtime: QuadraticWorkerRuntime,
    private val sink: SolveStatsSink,
    private val stats: () -> SolveStats,
    private val algebraic: () -> AlgebraicArithmetic,
) {
    var onAccepted: ((QuadraticIncumbent) -> Unit)? = null
    var incumbent: QuadraticIncumbent? = null
        private set
    private var rootBound: QuadraticObjectiveBound? = null
    private var limit: AlgebraicReal? = null
    private var attained = false
    private val proofs = mutableListOf<SourceDerivation>()

    fun better(left: AlgebraicReal, right: AlgebraicReal): Boolean = compared(left, right, sense) < 0

    fun improves(point: QuadraticIncumbent): Boolean = incumbent.let { it == null || better(point.value, it.value) }

    fun accept(point: QuadraticIncumbent, heuristic: Boolean = false) {
        if (!improves(point)) return
        if (point.sample.witnessCertificate?.quadraticPublication == null) {
            point.sample.witnessCertificate = EvidenceCertificate.published(identity,
                QuadraticWitnessPublication(requireNotNull(scope), point))
        }
        incumbent = point
        onAccepted?.invoke(point)
        runtime.publish(point)
        val approximate = point.value.publishedDouble()
        sink.ls.recordIncumbent(approximate, 0.0, sink.elapsedMs())
        val listener = if (heuristic) strategy.localSearch.onEvent else strategy.backtrack.onEvent
        listener?.invoke(SearchEvent.Incumbent(approximate))
    }

    fun boundRoot(value: AlgebraicReal, strict: Boolean, proof: SourceDerivation) {
        rootBound = QuadraticObjectiveBound(value, strict, certificate(proof, QuadraticClaim.Bound))
    }

    /** Close a branch that holds nothing beyond the limits recorded for the others. */
    fun record(proof: SourceDerivation) {
        proofs += proof
    }

    /** Close a branch whose best objective is [value], in the direction of the recorded limits. */
    fun record(value: AlgebraicReal, closedAttained: Boolean, proof: SourceDerivation) {
        proofs += proof
        val comparison = limit?.let { compared(value, it, limitSense) } ?: -1
        if (comparison < 0) {
            limit = value
            attained = closedAttained
        } else if (comparison == 0) attained = attained || closedAttained
    }

    /** End the worker when the incumbent is within the declared gap of the root bound. */
    fun closeGap(stop: ExecutionControl): Boolean {
        if (gapTolerance == null || gapTolerance.isExact || stop()) return false
        val point = incumbent ?: return false
        val bound = rootBound ?: return false
        if (!gapTolerance.closesDeclaredGap(point.value, bound.value, sense, algebraic()) || stop()) return false
        runtime.terminal =
            QuadraticOptimizationResult.Optimal(point, bound, bound.certificate, sense, stats(), gapClosed = true)
        return true
    }

    fun unbounded(proof: SourceDerivation): QuadraticOptimizationResult = QuadraticOptimizationResult.Unbounded(
        requireNotNull(incumbent), certificate(proof, QuadraticClaim.Unbounded), sense, stats(),
    )

    /** The result once the recorded branches cover the whole source. */
    fun completed(stop: ExecutionControl): QuadraticOptimizationResult {
        val coverage = QuadraticEngineDerivation.Branches(proofs)
        val best = limit ?: return QuadraticOptimizationResult.Infeasible(
            certificate(coverage, QuadraticClaim.Infeasible), sense, stats(),
        )
        val point = requireNotNull(incumbent)
        val value = if (limitSense == sense) best else algebraic().negate(best)
        val bound = QuadraticObjectiveBound(value, !attained, certificate(coverage, QuadraticClaim.Bound))
        if (attained) check(algebraic().compare(point.value, value) == 0)
        return when {
            stop() -> partial()
            attained -> QuadraticOptimizationResult.Optimal(
                point, bound, certificate(coverage, QuadraticClaim.Optimal), sense, stats(),
            )
            else -> QuadraticOptimizationResult.UnattainedLimit(
                point, bound, certificate(coverage, QuadraticClaim.UnattainedLimit), sense, stats(),
            )
        }
    }

    /**
     * The result of a worker that ended early. A stop of the solve itself is the reason even when the worker was
     * cancelled too, because that cancellation is usually the response to it.
     */
    fun partial(): QuadraticOptimizationResult {
        val worker = if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) {
            strategy.localSearch.cancellation
        } else strategy.backtrack.cancellation
        val reason = if (!native.stopped && (runtime.interrupted || worker())) {
            TerminationReason.Cancelled
        } else native.reason()
        return incumbent?.let { QuadraticOptimizationResult.BestFound(it, rootBound, reason, sense, stats()) }
            ?: QuadraticOptimizationResult.Unknown(rootBound, reason, sense, stats())
    }

    private fun certificate(proof: SourceDerivation, claim: QuadraticClaim): QuadraticCertificate =
        QuadraticCertificate.engine(identity, requireNotNull(scope), claim, proof)

    // Negative when [left] is the better value in [direction].
    private fun compared(left: AlgebraicReal, right: AlgebraicReal, direction: ObjectiveSense): Int =
        algebraic().compare(left, right).let { if (direction == ObjectiveSense.MINIMIZE) it else -it }
}

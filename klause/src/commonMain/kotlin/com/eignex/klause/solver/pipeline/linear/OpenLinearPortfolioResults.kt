@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.bnb.linear.linearValue
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.evidence.rationalBound
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioTerminalCheck
import com.eignex.klause.portfolio.PortfolioTerminalPublication
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.incompleteReason
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

internal class OpenLinearPortfolioResults(
    private val binding: EngineInvocation,
    private val original: SourceProofContext,
    private val values: OpenSourceObjective,
    private val incumbents: PortfolioIncumbents<OpenIncumbentValue>,
    private val cancellation: ExecutionControl,
    private val timeout: ExecutionControl = ExecutionControl.Never,
    private val gapTolerance: OptimalityTolerance? = original.semantics?.effective?.optimalityTolerance,
) : PortfolioTerminalCheck {
    private data class Accepted(val result: LinearOptimizationResult, val rayValue: BigFraction?)
    private val accepted = AtomicReference<Accepted?>(null)
    private val handles = ArrayList<Pair<PortfolioWorker, AtomicReference<LinearPortfolioSearch?>>>()

    // Whether a linear search ended the run with a verified claim.
    val settled: Boolean get() = accepted.load() != null

    fun retain(worker: PortfolioWorker, handle: AtomicReference<LinearPortfolioSearch?>) {
        handles += worker to handle
    }

    override fun check(worker: PortfolioWorker, search: ResumableSearch?): PortfolioTerminalPublication? {
        val native = when (search) {
            is OpenLinearPortfolioSearch -> search.native
            is LinearPortfolioSearch -> search
            else -> return null
        }
        val completed = native.result ?: return null
        val claim = completed.terminal?.claim
        if (claim == null && !completed.gapClosed) return null
        val rayValue = (claim as? SourceClaim.Ray)?.let { original.linearValue(it.sample, cancellation) }
        val mathematical = LinearPortfolioTerminal(binding, original, cancellation, gapTolerance) {
            accepted.store(Accepted(it, rayValue))
        }.check(worker, native) ?: return null
        if (mathematical.verification !is Verification.Accepted) return mathematical
        if (claim is SourceClaim.Ray && rayValue == null) return PortfolioTerminalPublication(
            Verification.Indeterminate("linear ray lacks its exact source base value")) {}
        val standing = incumbents.exchange.current()?.objective?.source
        val boundary = when (claim) {
            is SourceClaim.Optimal -> (claim.value as? SourceValue.Rational)?.value
            is SourceClaim.Limit -> (claim.value as? SourceValue.Rational)?.value
            else -> null
        }
        val contradicts = standing != null && (claim == SourceClaim.Refutation ||
            (boundary != null && (values.improves(standing, boundary) ||
                (claim is SourceClaim.Limit && standing == boundary))))
        return if (contradicts) PortfolioTerminalPublication(
            Verification.Rejected("linear terminal contradicts an accepted source incumbent")) {} else mathematical
    }

    fun fold(result: MinimizeResult): OpenTheoryOptimum {
        val terminal = accepted.load()
        val pooled = incumbents.exchange.current()
        val bound = strongestBound()
        val reason = terminal?.result?.reason ?: when {
            timeout() -> TerminationReason.Timeout
            cancellation() -> TerminationReason.Cancelled
            else -> result.incompleteReason ?: TerminationReason.BudgetExhausted
        }
        val authority = LinearOptimizationResult(original.scope, terminal?.result?.terminal, bound,
            pooled?.assignment, pooled?.objective?.source, reason, result.stats, original.semantics,
            gapClosed = terminal?.result?.gapClosed == true && pooled != null && bound != null &&
                gapTolerance.closesDeclaredGap(pooled.objective.source,
                    requireNotNull(bound.rationalBound),
                    requireNotNull(original.scope.objective).sense))
        val point = pooled?.assignment?.let { OpenTheoryAssignment.Sampled(it) }
        val score = pooled?.objective?.source?.let(::minimized)
        if (authority.gapClosed) return authority.openOptimum()
        return when (val claim = authority.terminal?.claim) {
            is SourceClaim.Optimal -> OpenTheoryOptimum.Optimal(checkNotNull(point), checkNotNull(score),
                result.stats, authority)
            SourceClaim.Refutation -> OpenTheoryOptimum.Infeasible(result.stats, authority)
            is SourceClaim.Ray -> OpenTheoryOptimum.Unbounded(OpenTheoryAssignment.Sampled(claim.sample),
                minimized(checkNotNull(terminal?.rayValue)), result.stats, authority)
            else -> OpenTheoryOptimum.Bounded(point, score, reason, result.stats, authority)
        }
    }

    private fun strongestBound(): SourceEvidence? {
        var standing: SourceEvidence? = accepted.load()?.result?.bound?.takeIf { it.scope == original.scope }
        for ((worker, reference) in handles) {
            if (!worker.permitsSourceProofs) continue
            val handle = reference.load() ?: continue
            if (!binding.matches(handle.invocation)) continue
            val snapshot = handle.result ?: continue
            if (snapshot.scope != original.scope) continue
            val candidate = snapshot.bound?.takeIf { it.scope == original.scope } ?: continue
            val claim = candidate.claim as? SourceClaim.Bound ?: continue
            val value = candidate.rationalBound ?: continue
            val oldValue = standing?.rationalBound
            if (oldValue == null || values.improves(oldValue, value) ||
                (oldValue == value && claim.strict && (standing?.claim as? SourceClaim.Bound)?.strict != true)
            ) standing = candidate
        }
        return standing
    }

    private fun minimized(value: BigFraction): BigFraction = values.minimizedSource(value)
}

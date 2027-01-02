package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.CompletedEngineResult
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
class WeightedClauseProof(
    private val worker: PortfolioWorker,
    private val relaxation: WeightedClauseRelaxation,
    private val lifetime: ExecutionControl,
) {
    private val invocation = checkNotNull(worker.evidenceInvocation)
    private val evidence = PortfolioEvidence(invocation.model, CandidateVerifier.trusting())
        .bindInvocation(checkNotNull(worker.sharingInvocation), lifetime)
    private var completion: MinimizeResult? = null
    private var projection: MinimizeResult? = null

    fun reset() {
        completion = null
        projection = null
    }

    fun project(result: MinimizeResult): MinimizeResult = relaxation.sourceResult(result, lifetime)

    fun finish(result: MinimizeResult): MinimizeResult {
        val source = project(result)
        completion = result
        projection = source
        return source
    }

    fun verify(kind: EvidenceKind, source: CompletedEngineResult.Minimize): Verification<Unit, Unit> {
        val privateResult = privateCompletion(source)
            ?: return Verification.Indeterminate("weighted proof has no matching relaxation completion")
        val completed = CompletedEngineResult.Minimize(invocation, privateResult, source.executionCutoff)
        return evidence.proof(worker, kind, completed)
    }

    private fun privateCompletion(source: CompletedEngineResult.Minimize): MinimizeResult? {
        val actual = completion ?: return null
        val projected = projection ?: return null
        val claimed = source.result
        if (claimed === projected) return actual
        if (source.executionCutoff != null) return null
        // The scheduler can promote unrestricted exhaustion to a terminal verdict.
        return when {
            actual is MinimizeResult.Unknown && actual.reason == TerminationReason.SearchExhausted &&
                claimed is MinimizeResult.Infeasible -> MinimizeResult.Infeasible(stats = actual.stats)
            actual is MinimizeResult.BestFound && actual.reason == TerminationReason.SearchExhausted &&
                claimed is MinimizeResult.Optimal && claimed.sample === projected.assignment ->
                MinimizeResult.Optimal(actual.sample, actual.objective, actual.stats, gapBound = claimed.gapBound)
            else -> null
        }
    }
}

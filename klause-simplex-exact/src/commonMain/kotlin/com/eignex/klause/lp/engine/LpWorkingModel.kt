package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.cleanupOnFailure

@InternalKlauseApi
class LpWorkingModel(val source: LpExactState, auxiliary: ExactLpModel) {
    val state = LpExactState(auxiliary)
}

@InternalKlauseApi
class LpWorkingScope internal constructor(
    private val source: LpExactState,
    private val owner: LpScopedSolver,
) {
    private val active: LpScopedSolver
        get() {
            check(!owner.closed) { "working scope is closed" }
            owner.requireAvailable()
            return owner
        }

    val state: LpExactState get() = owner.state
    val lastFloatTermination: LpFloatTermination? get() = owner.lastFloatTermination
    internal val metrics: LpScopedMetrics get() = owner.metrics
    internal val lastMetrics: LpSolveMetrics get() = owner.lastMetrics

    internal fun restrictPreparation(work: Long, allocation: Long) = owner.restrictPreparation(work, allocation)
    internal fun prepareFloat(work: Long): Boolean = owner.prepare(owner.cancellation, work)

    fun replaceState(next: LpWorkingModel): Boolean {
        val child = active
        require(next.source === source) { "working revision belongs to another source" }
        return cleanupOnFailure({ child.close() }) { child.resetRoot(next.state) }
    }

    fun solveFloat(allowance: LpFloatAllowance? = null): Pair<LpSolver, FloatLpResult?>? =
        active.solveFloat(allowance = allowance)

    internal fun solveRefinementFloat(warm: Basis?, allowance: LpFloatAllowance): Pair<LpSolver, FloatLpResult?>? =
        active.solveRefinementFloat(warm, owner.cancellation, allowance)

    fun solve(): CertifiedLpResult? = active.solve()

    fun <T> withWorkingModel(
        next: LpWorkingModel,
        allowance: LpFloatAllowance? = null,
        block: (LpWorkingScope) -> T,
    ): T = owner.withWorkingModel(next, allowance = allowance, block = block)
}

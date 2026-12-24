package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.TranscendentalProblem

/** Original exact real function source shared by traversal and heuristic neighborhood execution. */
class TranscendentalTheoryRequest internal constructor(
    /** Immutable source declarations, formula and exact function semantics. */
    val problem: TranscendentalProblem,
    /** Captured native-factor ownership and operation admission. */
    val preparedPlan: PreparedSourcePlan = problem.prepareExecutionPlan(),
)

/** Select source-bound transcendental completion without materializing continuous finite domains. */
fun TranscendentalProblem.pipelineRequest(): TranscendentalTheoryRequest = TranscendentalTheoryRequest(this)

internal fun TranscendentalTheoryParams.supportsInvocation(engine: FiniteEngine, protectFiniteScope: Boolean): Boolean {
    val complete = strategy.backtrack
    val local = strategy.localSearch
    val traversal = engine in setOf(FiniteEngine.BACKTRACK, FiniteEngine.FIXED, FiniteEngine.MIXED)
    val heuristic = engine in setOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS, FiniteEngine.MIXED)
    if (complete.componentFactory != null || complete.toleranceCheck != null) return false
    if (traversal && complete.onEvent != null) return false
    if (protectFiniteScope && (traversal || engine == FiniteEngine.ALNS) && (
            complete.clauseExchange != null || complete.cutExchange != null || complete.pooledIncumbents != null ||
                complete.globalVarBoundSink != null || complete.globalVarLowerSupplier != null ||
                complete.globalVarUpperSupplier != null || complete.globalVarImportSink != null ||
                complete.improvedSolutionSink != null || complete.onEvent != null)
    ) return false
    if (heuristic && (local.onEvent != null || local.initialAssignment != null ||
            local.pooledIncumbents != null || local.lsObjective != null)) return false
    val scopes = listOf(strategy.assumptions, complete.assumptions, local.assumptions)
    if (scopes.any { !it.deductions.isEmpty }) return false
    if (engine == FiniteEngine.MIXED && (!complete.assumptions.isEmpty || !local.assumptions.isEmpty)) return false
    val budgets = listOfNotNull(nodeBudget, complete.nodeBudget, local.nodeBudget)
    return budgets.all { it === budgets.first() }
}

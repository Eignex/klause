package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl

internal enum class FloatLpStatus { OPTIMAL, INDETERMINATE }

internal class LpSolution(
    val status: FloatLpStatus,
    val objectiveValue: Double,
    private val primalValues: DoubleArray,
) {
    fun primal(col: Int): Double = primalValues[col]
}

// A null float solve is not an infeasibility proof; only an exact Farkas ray certifies that.
internal fun solveLp(model: LpModel): LpSolution {
    val r = RevisedSimplex(model).solve()
        ?: return LpSolution(FloatLpStatus.INDETERMINATE, Double.NaN, DoubleArray(model.n))
    return LpSolution(FloatLpStatus.OPTIMAL, r.objective, r.primal)
}

// The arguments one consumer passed when it asked for a persistent solver.
internal class PersistentSolverRequest(
    val model: LpModel,
    val cancellation: ExecutionControl,
    val refactorUpdateLimit: Int,
    val iterationLimit: Int,
    val workLimit: Long,
    val trackDegeneracy: Boolean,
    val pricing: LpPricingOptions,
) {
    fun production(): PersistentLpSolver = ProductionLpEngineFactory.newPersistentSolver(
        model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
    )
}

// The production engines, with [create] answering every request for a persistent solver.
internal fun persistentEngineFactory(create: (PersistentSolverRequest) -> PersistentLpSolver): LpEngineFactory =
    object : LpEngineFactory by ProductionLpEngineFactory {
        override fun newPersistentSolver(
            model: LpModel,
            cancellation: ExecutionControl,
            refactorUpdateLimit: Int,
            iterationLimit: Int,
            workLimit: Long,
            trackDegeneracy: Boolean,
            pricing: LpPricingOptions,
        ): PersistentLpSolver = create(
            PersistentSolverRequest(
                model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
            ),
        )
    }

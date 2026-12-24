package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertIs
import kotlin.test.assertNotNull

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

internal fun coverModel(): LpModel {
    val b = LpBuilder()
    val x1 = b.addVar(0L, 10L, cost = 1L)
    val x2 = b.addVar(0L, 10L, cost = 1L)
    val x3 = b.addVar(0L, 10L, cost = 1L)
    val x4 = b.addVar(0L, 10L, cost = 1L)
    b.addRow(intArrayOf(x1, x2), longArrayOf(1L, 1L), Relation.GE, 3L)
    b.addRow(intArrayOf(x2, x3), longArrayOf(1L, 1L), Relation.GE, 4L)
    b.addRow(intArrayOf(x3, x4), longArrayOf(1L, 1L), Relation.GE, 5L)
    b.addRow(intArrayOf(x1, x4), longArrayOf(1L, 1L), Relation.GE, 2L)
    return b.build(Sense.MINIMIZE)
}

internal fun separateCovers(
    count: Int,
    coefficient: Long = 1L,
    cost: Long = 1L,
    extend: LpBuilder.() -> Unit = {},
): LpModel = LpBuilder().apply {
    repeat(count) {
        val column = addVar(0L, 5L, cost = cost)
        addRow(intArrayOf(column), longArrayOf(coefficient), Relation.GE, 1L)
    }
    extend()
}.build(Sense.MINIMIZE)

// One row over all the columns that `columns` adds, in their order.
internal fun singleRowLp(
    coefficients: LongArray,
    relation: Relation,
    rhs: Long,
    columns: LpBuilder.() -> Unit,
): LpModel = LpBuilder().apply {
    columns()
    addRow(IntArray(coefficients.size) { it }, coefficients, relation, rhs)
}.build(Sense.MINIMIZE)

// One column per cost and one row per neighbouring pair of columns, the last pair wrapping around.
internal fun pairCovers(vararg costs: Long, upper: Long = 1L, rowScale: Long = 1L): LpModel = LpBuilder().apply {
    for (cost in costs) addVar(0L, upper, cost = cost)
    for (column in costs.indices) {
        addRow(intArrayOf(column, (column + 1) % costs.size), longArrayOf(rowScale, rowScale), Relation.GE, rowScale)
    }
}.build(Sense.MINIMIZE)

internal fun LpModel.authorityState(): LpExactState = LpExactState(assertNotNull(authoritativeModel()))

internal fun LpModel.authorityWorkingModel(): LpModel = assertNotNull(authorityState().toWorkingModel())

internal fun LpExactState.componentOwner(factory: LpEngineFactory = ProductionLpEngineFactory): ComponentLpSolver =
    assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(ownerWorkingModel()), factory = factory))

// The arguments one consumer passed when it asked for a persistent solver.
internal class PersistentSolverRequest(
    val model: LpModel,
    val cancellation: ExecutionControl,
    val refactorUpdateLimit: Int,
    val iterationLimit: Int,
    val workLimit: Long,
    val trackDegeneracy: Boolean,
    val pricing: LpPricingOptions,
    val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
) {
    fun production(): PersistentLpSolver = ProductionLpEngineFactory.newPersistentSolver(
        model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
        feasibilityTolerance,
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
            feasibilityTolerance: Double,
        ): PersistentLpSolver = create(
            PersistentSolverRequest(
                model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
                feasibilityTolerance,
            ),
        )
    }

// The production engines, with `wrap` around every tableau solver they create. It receives the production solver
// and the work limit of the request.
internal fun tableauEngineFactory(wrap: (TableauCutSolver, Long) -> TableauCutSolver): LpEngineFactory =
    object : LpEngineFactory by ProductionLpEngineFactory {
        override fun newTableauSolver(
            model: LpModel,
            cancellation: ExecutionControl,
            iterationLimit: Int,
            workLimit: Long,
            trackDegeneracy: Boolean,
            pricing: LpPricingOptions,
            feasibilityTolerance: Double,
        ): TableauCutSolver = wrap(
            ProductionLpEngineFactory.newTableauSolver(
                model, cancellation, iterationLimit, workLimit, trackDegeneracy, pricing, feasibilityTolerance,
            ),
            workLimit,
        )
    }

// The engines of `others`, with `create` answering every request for a general solver. It receives the cancellation
// of the request and a call that builds the production solver for it.
internal fun generalEngineFactory(
    others: LpEngineFactory = ProductionLpEngineFactory,
    create: (ExecutionControl, () -> LpSolver) -> LpSolver,
): LpEngineFactory =
    object : LpEngineFactory by others {
        override fun newGeneralSolver(
            model: LpModel,
            cancellation: ExecutionControl,
            workLimit: Long,
            pricing: LpPricingOptions,
            feasibilityTolerance: Double,
        ): LpSolver = create(cancellation) {
            ProductionLpEngineFactory.newGeneralSolver(model, cancellation, workLimit, pricing, feasibilityTolerance)
        }
    }

// Finds no point; a test overrides the evidence it hands to the caller.
internal open class UnsolvedLp(override val infeasibleRay: DoubleArray? = null) : LpSolver {
    override fun solve(warm: Basis?): FloatLpResult? = null
    override fun solvePrimal(warm: Basis?): FloatLpResult? = null
}

// Ignores every event; a test overrides the ones it records.
internal open class SilentCertificationObserver : LpCertificationObserver {
    override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) = Unit
    override fun observeExactInput(accepted: Boolean) = Unit
    override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
}

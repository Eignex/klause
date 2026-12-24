package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisRepair
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.linalg.SparseMatrix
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

internal fun separateRows(
    count: Int,
    coefficient: Long,
    relation: Relation,
    rhs: Long,
    extend: LpBuilder.() -> Unit = {},
    column: LpBuilder.() -> Int,
): LpModel = LpBuilder().apply {
    repeat(count) { addRow(intArrayOf(column()), longArrayOf(coefficient), relation, rhs) }
    extend()
}.build(Sense.MINIMIZE)

internal fun separateRealRows(
    count: Int,
    relation: Relation,
    rhs: Double,
    extend: LpBuilder.() -> Unit = {},
    column: LpBuilder.() -> Int,
): LpModel = LpBuilder().apply {
    repeat(count) { addRealRow(intArrayOf(column()), doubleArrayOf(1.0), relation, rhs) }
    extend()
}.build(Sense.MINIMIZE)

internal fun separateCovers(
    count: Int,
    coefficient: Long = 1L,
    cost: Long = 1L,
    extend: LpBuilder.() -> Unit = {},
): LpModel = separateRows(count, coefficient, Relation.GE, 1L, extend) { addVar(0L, 5L, cost = cost) }

// The first block has two rows, every other block one.
internal fun unevenComponents(blocks: Int = 3): LpModel = LpBuilder().apply {
    repeat(blocks) { addVar(0L, 5L, cost = 1L) }
    addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 1L)
    addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 2L)
    for (column in 1 until blocks) addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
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

// What one request for a solver asks for. A limit that the kind of solver does not take keeps its default.
internal class SolverRequest(
    val cancellation: ExecutionControl,
    val workLimit: Long,
    val pricing: LpPricingOptions,
    val iterationLimit: Int = 0,
    val refactorUpdateLimit: Int = 0,
    val trackDegeneracy: Boolean = false,
)

// The engines of `others`, with one hook around the creation of each kind of solver. No solver exists before a hook
// calls `create`.
internal open class DecoratedLpEngineFactory(private val others: LpEngineFactory = ProductionLpEngineFactory) :
    LpEngineFactory {
    protected open fun generalSolver(request: SolverRequest, create: () -> LpSolver): LpSolver = create()

    protected open fun componentSolver(create: () -> ComponentLpSolverCapability): ComponentLpSolverCapability =
        create()

    protected open fun retainedComponentSolver(
        create: () -> RetainedComponentLpSolverCapability,
    ): RetainedComponentLpSolverCapability = create()

    protected open fun tableauSolver(request: SolverRequest, create: () -> TableauCutSolver): TableauCutSolver =
        create()

    protected open fun persistentSolver(
        request: SolverRequest,
        create: () -> PersistentLpSolver,
    ): PersistentLpSolver = create()

    final override fun newGeneralSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        workLimit: Long,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): LpSolver = generalSolver(SolverRequest(cancellation, workLimit, pricing)) {
        others.newGeneralSolver(model, cancellation, workLimit, pricing, feasibilityTolerance)
    }

    final override fun newComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
        feasibilityTolerance: Double,
    ): ComponentLpSolverCapability = componentSolver {
        others.newComponentSolver(model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance)
    }

    final override fun newRetainedComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
        feasibilityTolerance: Double,
    ): RetainedComponentLpSolverCapability = retainedComponentSolver {
        others.newRetainedComponentSolver(model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance)
    }

    final override fun newTableauSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): TableauCutSolver = tableauSolver(
        SolverRequest(cancellation, workLimit, pricing, iterationLimit, trackDegeneracy = trackDegeneracy),
    ) {
        others.newTableauSolver(
            model, cancellation, iterationLimit, workLimit, trackDegeneracy, pricing, feasibilityTolerance,
        )
    }

    final override fun newPersistentSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        refactorUpdateLimit: Int,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): PersistentLpSolver = persistentSolver(
        SolverRequest(cancellation, workLimit, pricing, iterationLimit, refactorUpdateLimit, trackDegeneracy),
    ) {
        others.newPersistentSolver(
            model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
            feasibilityTolerance,
        )
    }
}

// The production engines, with `wrap` around every tableau solver they create. It receives the production solver
// and the work limit of the request.
internal fun tableauEngineFactory(wrap: (TableauCutSolver, Long) -> TableauCutSolver): LpEngineFactory =
    object : DecoratedLpEngineFactory() {
        override fun tableauSolver(request: SolverRequest, create: () -> TableauCutSolver): TableauCutSolver =
            wrap(create(), request.workLimit)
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

internal fun hookedBasisSolvers(
    onRefactorize: (() -> Boolean) -> Boolean = { it() },
    onRepair: (BasisRepairControl, () -> BasisRepair?) -> BasisRepair? = { _, repair -> repair() },
    onFtran: (() -> Unit) -> Unit = { it() },
    onBtran: (() -> Unit) -> Unit = { it() },
    onClose: (() -> Unit) -> Unit = { it() },
): (SparseMatrix) -> BasisSolver = { matrix ->
    val delegate = KotlinBasisSolver(matrix)
    object : BasisSolver by delegate {
        override fun refactorize(basicIndex: IntArray): Boolean = onRefactorize { delegate.refactorize(basicIndex) }
        override fun refactorizeRepairing(basicIndex: IntArray, control: BasisRepairControl): BasisRepair? =
            onRepair(control) { delegate.refactorizeRepairing(basicIndex, control) }
        override fun ftran(x: IndexedVector, expectedDensity: Double) = onFtran { delegate.ftran(x, expectedDensity) }
        override fun btran(x: IndexedVector, expectedDensity: Double) = onBtran { delegate.btran(x, expectedDensity) }
        override fun close() = onClose { delegate.close() }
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

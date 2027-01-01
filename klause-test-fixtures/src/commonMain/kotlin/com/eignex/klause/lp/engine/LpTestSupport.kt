package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.basis.BasisRepair
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.linalg.SparseMatrix
import kotlin.test.assertIs
import kotlin.test.assertNotNull

@InternalKlauseApi
fun coverModel(upper: Long = 10L): LpModel {
    val b = LpBuilder()
    val x1 = b.addVar(0L, upper, cost = 1L)
    val x2 = b.addVar(0L, upper, cost = 1L)
    val x3 = b.addVar(0L, upper, cost = 1L)
    val x4 = b.addVar(0L, upper, cost = 1L)
    b.addRow(intArrayOf(x1, x2), longArrayOf(1L, 1L), Relation.GE, 3L)
    b.addRow(intArrayOf(x2, x3), longArrayOf(1L, 1L), Relation.GE, 4L)
    b.addRow(intArrayOf(x3, x4), longArrayOf(1L, 1L), Relation.GE, 5L)
    b.addRow(intArrayOf(x1, x4), longArrayOf(1L, 1L), Relation.GE, 2L)
    return b.build(Sense.MINIMIZE)
}

@InternalKlauseApi
fun separateRows(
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

@InternalKlauseApi
fun separateRealRows(
    count: Int,
    relation: Relation,
    rhs: Double,
    extend: LpBuilder.() -> Unit = {},
    column: LpBuilder.() -> Int,
): LpModel = LpBuilder().apply {
    repeat(count) { addRealRow(intArrayOf(column()), doubleArrayOf(1.0), relation, rhs) }
    extend()
}.build(Sense.MINIMIZE)

@InternalKlauseApi
fun separateCovers(
    count: Int,
    coefficient: Long = 1L,
    cost: Long = 1L,
    extend: LpBuilder.() -> Unit = {},
): LpModel = separateRows(count, coefficient, Relation.GE, 1L, extend) { addVar(0L, 5L, cost = cost) }

// The first block has two rows, every other block one.
@InternalKlauseApi
fun unevenComponents(blocks: Int = 3): LpModel = LpBuilder().apply {
    repeat(blocks) { addVar(0L, 5L, cost = 1L) }
    addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 1L)
    addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 2L)
    for (column in 1 until blocks) addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
}.build(Sense.MINIMIZE)

// One column per cost and one row per neighbouring pair of columns, the last pair wrapping around.
@InternalKlauseApi
fun pairCovers(vararg costs: Long, upper: Long = 1L): LpModel = LpBuilder().apply {
    for (cost in costs) addVar(0L, upper, cost = cost)
    for (column in costs.indices) {
        addRow(intArrayOf(column, (column + 1) % costs.size), longArrayOf(1L, 1L), Relation.GE, 1L)
    }
}.build(Sense.MINIMIZE)

@InternalKlauseApi
fun LpModel.authorityState(): LpExactState = LpExactState(assertNotNull(authoritativeModel()))

@InternalKlauseApi
fun LpModel.authorityWorkingModel(): LpModel = assertNotNull(authorityState().toWorkingModel())

@InternalKlauseApi
fun LpExactState.componentOwner(factory: LpEngineFactory = ProductionLpEngineFactory): ComponentLpSolver =
    assertIs<ComponentLpSolver>(newRetainedLpSolver(assertNotNull(ownerWorkingModel()), factory = factory))

// The arguments one consumer passed when it asked for a persistent solver.
@InternalKlauseApi
class PersistentSolverRequest(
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
@InternalKlauseApi
fun persistentEngineFactory(create: (PersistentSolverRequest) -> PersistentLpSolver): LpEngineFactory =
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

// Persistent solvers that refuse to adopt a state while `rejects` holds.
@InternalKlauseApi
fun rejectingEngineFactory(rejects: () -> Boolean): LpEngineFactory = persistentEngineFactory { request ->
    val delegate = request.production()
    object : PersistentLpSolver by delegate {
        override fun adopt(state: LpExactState, token: ExecutionControl): Boolean =
            !rejects() && delegate.adopt(state, token)
    }
}

// What one request for a solver asks for. A limit that the kind of solver does not take keeps its default.
@InternalKlauseApi
class SolverRequest(
    val cancellation: ExecutionControl,
    val workLimit: Long,
    val pricing: LpPricingOptions,
    val iterationLimit: Int = 0,
    val refactorUpdateLimit: Int = 0,
    val trackDegeneracy: Boolean = false,
)

// The engines of `others`, with one hook around the creation of each kind of solver. No solver exists before a hook
// calls `create`.
@InternalKlauseApi
open class DecoratedLpEngineFactory(private val others: LpEngineFactory = ProductionLpEngineFactory) :
    LpEngineFactory {
    protected open fun generalSolver(request: SolverRequest, create: () -> LpSolver): LpSolver = create()

    protected open fun componentSolver(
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
        queryAllowance: LpFloatAllowance?,
    ): RetainedComponentLpSolverCapability = componentSolver {
        others.newComponentSolver(
            model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance, queryAllowance,
        )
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

@InternalKlauseApi
enum class EngineConstruction { GENERAL, COMPONENT, TABLEAU, PERSISTENT }

@InternalKlauseApi
data class EngineConstructionCall(
    val kind: EngineConstruction,
    val iterationLimit: Int = 0,
    val workLimit: Long = 0L,
    val refactorUpdateLimit: Int = 0,
    val trackDegeneracy: Boolean = false,
    val tieSeed: Long = 0L,
)

@InternalKlauseApi
class RecordingLpEngineFactory(delegate: LpEngineFactory = ProductionLpEngineFactory) :
    DecoratedLpEngineFactory(delegate) {
    val calls = ArrayList<EngineConstructionCall>()
    val floatAllowances = ArrayList<LpFloatAllowance?>()

    private fun record(kind: EngineConstruction, request: SolverRequest) {
        calls += EngineConstructionCall(
            kind,
            iterationLimit = request.iterationLimit,
            workLimit = request.workLimit,
            refactorUpdateLimit = request.refactorUpdateLimit,
            trackDegeneracy = request.trackDegeneracy,
            tieSeed = request.pricing.tieSeed,
        )
    }

    override fun generalSolver(request: SolverRequest, create: () -> LpSolver): LpSolver {
        record(EngineConstruction.GENERAL, request)
        return create()
    }

    override fun componentSolver(
        create: () -> RetainedComponentLpSolverCapability,
    ): RetainedComponentLpSolverCapability {
        calls += EngineConstructionCall(EngineConstruction.COMPONENT)
        return create()
    }

    override fun tableauSolver(request: SolverRequest, create: () -> TableauCutSolver): TableauCutSolver {
        record(EngineConstruction.TABLEAU, request)
        return create()
    }

    override fun persistentSolver(request: SolverRequest, create: () -> PersistentLpSolver): PersistentLpSolver {
        record(EngineConstruction.PERSISTENT, request)
        val solver = create()
        return object : PersistentLpSolver by solver {
            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                floatAllowances += allowance
                return solver.resolveBounds(allowance)
            }
        }
    }
}

@InternalKlauseApi
class TrackingLpFactory(
    private val resolve: (PersistentLpSolver, LpFloatAllowance?) -> FloatLpResult? = { solver, allowance ->
        solver.resolveBounds(allowance)
    },
) : LpEngineFactory by ProductionLpEngineFactory {
    var created = 0
    var closed = 0
    lateinit var lastCancellation: ExecutionControl

    override fun newPersistentSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        refactorUpdateLimit: Int,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): PersistentLpSolver {
        created++
        lastCancellation = cancellation
        val delegate = ProductionLpEngineFactory.newPersistentSolver(
            model,
            cancellation,
            refactorUpdateLimit,
            iterationLimit,
            workLimit,
            trackDegeneracy,
            pricing,
        )
        return object : PersistentLpSolver by delegate {
            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = resolve(delegate, allowance)

            override fun close() {
                closed++
                delegate.close()
            }
        }
    }
}

// The float optimum survives while every exact reconstruction, refinement and continuation declines.
@InternalKlauseApi
fun declinedReconstruction(column: Int = 0, error: Double = 1e-6) = LpSolveContext(
    engineFactory = TrackingLpFactory { solver, allowance ->
        solver.resolveBounds(allowance)?.let { res ->
            FloatLpResult(
                res.basis,
                res.objective,
                res.duals,
                res.primal.copyOf().also { it[column] += error },
                optimal = true,
                exactState = res.exactState,
            )
        }
    },
    refinementLimits = LpRefinementLimits(maxRounds = 0, maxCoordinates = 0),
    exactContinuationLimits = ExactContinuationLimits(maxRows = 0, maxColumns = 0),
    reconstructionLimits = ReconstructionLimits(maxCoordinates = 0),
    basisLimits = ExactBasisLimits(
        factor = RationalBasisLimits(dimension = 0),
        verification = ReconstructionLimits(maxCoordinates = 0),
    ),
)

// The production engines, with `wrap` around every tableau solver they create. It receives the production solver
// and the work limit of the request.
@InternalKlauseApi
fun tableauEngineFactory(wrap: (TableauCutSolver, Long) -> TableauCutSolver): LpEngineFactory =
    object : DecoratedLpEngineFactory() {
        override fun tableauSolver(request: SolverRequest, create: () -> TableauCutSolver): TableauCutSolver =
            wrap(create(), request.workLimit)
    }

// The engines of `others`, with `create` answering every request for a general solver. It receives the cancellation
// of the request and a call that builds the production solver for it.
@InternalKlauseApi
fun generalEngineFactory(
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

@InternalKlauseApi
fun hookedBasisSolvers(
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
@InternalKlauseApi
open class UnsolvedLp(override val infeasibleRay: DoubleArray? = null) : LpSolver {
    override fun solve(warm: Basis?): FloatLpResult? = null
    override fun solvePrimal(warm: Basis?): FloatLpResult? = null
}

// Ignores every event; a test overrides the ones it records.
@InternalKlauseApi
open class SilentCertificationObserver : LpCertificationObserver {
    override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) = Unit
    override fun observeExactInput(accepted: Boolean) = Unit
    override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
}

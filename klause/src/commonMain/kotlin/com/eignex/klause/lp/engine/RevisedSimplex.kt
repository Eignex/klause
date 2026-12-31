package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisFactorCopy
import com.eignex.klause.simplex.basis.BasisOperationWork
import com.eignex.klause.simplex.basis.BasisPhaseWork
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisRepairStop
import com.eignex.klause.simplex.basis.BasisSolveQuality
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.BasisUpdate
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.RationalBasisOrder
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.WorkCursor
import com.eignex.klause.util.immediateWork
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.runFinally
import com.eignex.klause.util.suppressing
import com.eignex.util.collections.IntArrayList
import com.eignex.util.linalg.SparseMatrix
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.time.TimeSource

// Double-precision guides only; the authoritative bound comes from exact certification of `basis`.
internal class FloatLpResult(
    val basis: Basis,
    val objective: Double,
    val duals: DoubleArray,
    // Unshifted, length n.
    val primal: DoubleArray,
    val pivots: Int = 0,
    // Max (nnz factors) / nnz(B) across this solve's factorizations.
    val luMaxFill: Double = 0.0,
    // Max (nnz factors) / m².
    val luMaxDensity: Double = 0.0,
    // Density alone hides whether the dense basis was tiny or large.
    val luMaxDim: Int = 0,
    // 1 for a monolithic solve.
    val blocks: Int = 1,
    val warmStarted: Boolean = false,
    // 0 when the solve continued on kept factors.
    val refactorizations: Int = 0,
    // False for an iterate stopped short: dual feasibility still makes it a valid bound and its coordinates can guide
    // a checked candidate, but no reduced-cost fixing, tableau cut or infeasibility claim rests on it.
    val optimal: Boolean = true,
    val exactState: LpExactState? = null,
)

// Bounded-variable dual simplex in revised form: a `BasisSolver` owns the factors and updates, and the columns stay
// in sparse CSC. May return null (non-convergence, dual unboundedness, singular basis); candidates need independent
// certification against the source. A basis is named by index into `columns`, fixed for the solver's lifetime, so a
// pivot hands the solver the spike it already computed. `refactorUpdateLimit` caps updates beyond what the solver
// advises through `BasisUpdate.REFACTORIZE`. `iterationLimit` (0 is unbounded) and `workLimit` (0 is
// unbounded) may truncate a solve: every dual iterate is dual-feasible, so stopping short still bounds, while a
// truncated primal iterate is withheld.
// Devex pricing and Harris's two-pass ratio test: P. M. J. Harris, "Pivot selection methods of the Devex LP code",
// Math. Program. 5 (1973), https://doi.org/10.1007/BF01580108. Dual steepest edge: J. J. Forrest and D. Goldfarb,
// "Steepest-edge simplex algorithms for linear programming", Math. Program. 57 (1992),
// https://doi.org/10.1007/BF01581089. Bound-flipping ratio test: I. Maros, "A generalized dual phase-2 simplex
// algorithm", Eur. J. Oper. Res. 149 (2003), https://doi.org/10.1016/S0377-2217(02)00448-4.
internal class RevisedSimplex(
    private var model: LpModel,
    cancellation: ExecutionControl = ExecutionControl.Never,
    private val refactorUpdateLimit: Int = LpEngineTuning.DEFAULT.defaultRefactorUpdateLimit,
    private val iterationLimit: Int = 0,
    private val workLimit: Long = 0L,
    private val trackDegeneracy: Boolean = false,
    private val basisSolverFactory: ((SparseMatrix) -> BasisSolver)? = null,
    private val pricing: LpPricingOptions = LpPricingOptions(),
    private val reuseRationalOrder: Boolean = true,
    private val scalingOptions: LpScalingOptions = LpScalingOptions(),
    private val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    private val primalPricingTolerance: Double = simplexDualTolerance(feasibilityTolerance),
    private val syntheticWorkEnabled: Boolean = false,
    private val phaseOneLongSteps: Boolean = true,
    private val phaseOneIncrementalValues: Boolean = true,
    private val singletonStart: Boolean = true,
    initialScaling: LpScalingView? = null,
    initialMatrix: SimplexMatrixView? = null,
    private val allowUnscaledFallback: Boolean = true,
    private var initialFactorCopy: SimplexFactorCopy? = null,
    internal val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    private val numericalMode: Boolean = scalingOptions.numericalMode || pricing.numericalMode,
) : TableauCutSolver,
    PersistentLpSolver,
    ResumableLpSolver,
    LpDirectionalCostSolver,
    LpDirectionalBoundSolver {
    private var activeSolve: WorkCursor<FloatLpResult?>? = null
    private var solveStarted = false
    private var preparedCrashAttempted = false
    override val currentWork: Long get() = work.ops
    internal val lastDevexWeightCorrections: Int get() = observations.lastDevexWeightCorrections
    internal val lastHarrisMinistepSelections: Int get() = observations.lastHarrisMinistepSelections
    internal val lastTheoryPricingAttempts: Int get() = observations.lastTheoryPricingAttempts
    internal val lastTheoryPricingSamples: Int get() = observations.lastTheoryPricingSamples
    internal val lastTheoryPricingSuccessfulSamples: Int get() = observations.lastTheoryPricingSuccessfulSamples
    internal val lastTheoryPricingDeclines: Int get() = observations.lastTheoryPricingDeclines
    internal val lastTheoryPricingResourceStops: Int get() = observations.lastTheoryPricingResourceStops
    internal val lastTheoryPricingWorkOps: Long get() = observations.lastTheoryPricingWorkOps
    internal val lastTheoryPricingEstimatedFtranWorkOps: Long
        get() = observations.lastTheoryPricingEstimatedFtranWorkOps
    internal val lastTheoryPricingSelections: Int get() = observations.lastTheoryPricingSelections
    internal val lastTheorySelectedColumn: Int get() = observations.lastTheorySelectedColumn
    private val observations = SimplexObservations()
    internal var progressTrace: SimplexProgressTrace? =
        if (pricing.basisEntryLimit != Long.MAX_VALUE) SimplexProgressTrace() else null
        private set

    internal fun enableProgressTrace(profile: Boolean = false) {
        check(activeSolve == null)
        progressTrace = SimplexProgressTrace(profile)
    }

    private var profileSink: ((LpSolveMetrics, SimplexProgressTrace) -> Unit)? = null

    internal fun profileTo(sink: (LpSolveMetrics, SimplexProgressTrace) -> Unit) {
        enableProgressTrace(profile = true)
        profileSink = sink
    }

    private inline fun <T> profiled(phase: SimplexProfilePhase, block: () -> T): T = phaseMonitor.profiled(phase, block)

    private inline fun profiledCheckpoint(block: () -> Unit) {
        val trace = progressTrace?.takeIf { it.profile } ?: return block()
        val started = TimeSource.Monotonic.markNow()
        try {
            block()
        } finally {
            trace.checkpointNanos += started.elapsedNow().inWholeNanoseconds
        }
    }

    private fun traceProgress(phase: SimplexPhase, beta: DoubleArray) {
        val trace = progressTrace ?: return
        if (!trace.iteration(phase)) return
        var scaledObjective = 0.0
        var violation = 0.0
        var maximum = 0.0
        var count = 0
        for (j in 0 until numVars) {
            val value = when (status[j]) {
                VarStatus.AT_LOWER, VarStatus.FIXED -> lowerAt(j)
                VarStatus.AT_UPPER -> upperAt(j)
                else -> 0.0
            }
            if (cost(j) != 0.0) scaledObjective += cost(j) * value
        }
        for (i in 0 until m) {
            val j = basicVar[i]
            scaledObjective += cost(j) * beta[i]
            val below = if (finiteLowerAt(j)) lowerAt(j) - beta[i] else 0.0
            val above = if (finiteUpperAt(j)) beta[i] - upperAt(j) else 0.0
            val amount = maxOf(0.0, below, above)
            if (amount > feasibilityTolerance) {
                violation += amount
                maximum = maxOf(maximum, amount)
                count++
            }
        }
        val objective = model.objConstantD + numerical.sourceObjective(scaledObjective)
        trace.samples.add(SimplexProgressSample(phase, observations.pivots, work.ops,
            objective, violation, maximum, count))
    }
    internal val lastNumericalMetrics: SimplexNumericalMetrics get() = observations.numericalMetrics
    override val lastTermination: LpFloatTermination? get() = observations.termination
    private var numericalFailure = false
    private val tolerance = simplexDualTolerance(feasibilityTolerance)
    private fun cost(column: Int): Double = numerical.costD(column)
    private val solveControl = SimplexSolveControl(iterationLimit, workLimit, cancellation)
    private val m = model.m
    private val n = model.n
    private val numVars = model.numVars
    private val constructionState = model.exactState
    private var objectiveCostColumn: Int? = null
    private var numerical = initialScaling?.also {
        require(it.source === model && (!it.applied || !allowUnscaledFallback))
    } ?: LpScalingView.create(model, scalingOptions.copy(numericalMode = numericalMode))
        set(value) {
            if (!field.sharesCostsWith(value)) objectiveCostColumn = null
            field = value
        }
    private var continuationAvailable = false
    private var stoppedContinuationBasis: Basis? = null

    private val pricingState = SimplexPricingState(m, numVars, tuning)
    private val workspace = SimplexWorkspace(m, numVars)
    private val dualBoundPresence = SimplexDualBoundPresence()
    private val dualRhs = workspace.dualRhs
    private val dualValues = workspace.dualValues
    private val qualityRhs = workspace.qualityRhs
    private val basicRhs = workspace.basicRhs
    private val dualBeta = workspace.dualBeta
    private val primalBeta = workspace.primalBeta
    private val alphaValues = workspace.alphaValues
    private val reconcileQueue = workspace.reconcileQueue

    // Logical columns explicit, so `basicVar` names exactly what the basis solver factorizes.
    private var columns: SparseMatrix = initialMatrix?.also {
        require(initialScaling != null && it.matches(numerical))
    }?.columns ?: lpColumns(numerical)

    // The CSC the seam holds, read for pricing rather than copied.
    private var colPtr: IntArray = initialMatrix?.colPtr ?: columns.colPointers
    private var rowIdx: IntArray = initialMatrix?.rowIdx ?: columns.rowIndices
    private var colVal: DoubleArray = initialMatrix?.colVal ?: columns.values
    private val columnProductValues = DoubleArray(numVars)

    // `columns` by row in flat CSR, so the pivot row from a hypersparse ρ = B⁻ᵀeᵣ costs only touched rows.
    private lateinit var rowPtr: IntArray
    private lateinit var rowCols: IntArray
    private lateinit var rowVals: DoubleArray
    private lateinit var rowMaxAbs: DoubleArray
    private var maxColNnz: Int = 0

    private val basisLifecycle = SimplexBasisLifecycle(m, numVars)
    private val basicVar = basisLifecycle.basicVar
    private val status = basisLifecycle.status

    // Basis capture cannot recover an imported general status declaration, so it stays off through reuse.
    private var basisCaptureEligible = model.exactState == null
    override var solvedExactState: LpExactState? = null
        private set
    private val phaseMonitor = object : SimplexPhaseMonitor() {
        override val trace: SimplexProgressTrace? get() = progressTrace

        override fun sample(phase: SimplexPhase, beta: DoubleArray) = traceProgress(phase, beta)

        override suspend fun checkpoint(progress: SolveProgress) {
            if (activeSolve != null) pauseNumerical(progress.iterations)
        }
    }

    private val primalOperations = object : PrimalBasisOperations {
        override fun basicValues(out: DoubleArray): DoubleArray = this@RevisedSimplex.basicValues(out)
        override fun transposeGradient(gradient: DoubleArray, out: DoubleArray) {
            btranDense(gradient, out, dualVec)
        }
        override fun objectiveDuals(): DoubleArray = duals()
        override fun columnProducts(values: DoubleArray): DoubleArray = this@RevisedSimplex.columnProducts(values)
        override fun chargeColumn(column: Int) = this@RevisedSimplex.chargeColumn(column)
        override fun pivotalRow(row: Int): IndexedVector {
            this@RevisedSimplex.pivotalRow(row)
            return pivotEtaVec
        }
        override fun spike(column: Int): IndexedVector {
            this@RevisedSimplex.spike(column)
            return spikeVec
        }
        override fun foldPivot(row: Int, entering: Int, leaving: Int, withPivotEta: Boolean): PivotFold {
            pricingState.invalidateWeights()
            return this@RevisedSimplex.foldPivot(row, entering, leaving, withPivotEta = withPivotEta).let { fold ->
                if (fold == PivotFold.REBUILT && lastSafePointTrigger == EngineRefactorTrigger.RESIDUAL) {
                    PivotFold.RESIDUAL_REBUILT
                } else {
                    fold
                }
            }
        }

        override fun refactorAtSafePoint(): PrimalPhaseRefactor? = when (refactorAtQualitySafePoint()) {
            null -> null
            SimplexBasisRefactor.UNCHANGED -> if (routineRefactor) {
                PrimalPhaseRefactor.UNCHANGED
            } else {
                PrimalPhaseRefactor.RESTART
            }
            SimplexBasisRefactor.BASIS_CHANGED -> PrimalPhaseRefactor.BASIS_CHANGED
            SimplexBasisRefactor.FAILED -> PrimalPhaseRefactor.FAILED
        }
    }
    private val primalPhases = PrimalSimplexPhases(
        basisLifecycle, workspace, solveControl, observations, primalOperations, phaseMonitor,
        tolerance = tolerance, feasibilityTolerance = feasibilityTolerance, tuning = tuning,
    )

    private val artificialBounds = SimplexArtificialBounds(status, observations, tuning)
    private val costPerturbation = SimplexCostPerturbation(status, observations, pricing.tieSeed, tolerance, tuning)
    private val dualOperations = object : DualBasisOperations {
        override val updateCount: Int get() = solver().updateCount
        override fun basicValues(out: DoubleArray): DoubleArray = this@RevisedSimplex.basicValues(out)
        override fun objectiveDuals(): DoubleArray = duals()
        override fun dotColumn(values: DoubleArray, column: Int): Double = this@RevisedSimplex.dotColumn(values, column)
        override fun columnProducts(values: DoubleArray): DoubleArray = this@RevisedSimplex.columnProducts(values)
        override fun chargeColumn(column: Int) = this@RevisedSimplex.chargeColumn(column)
        override fun pivotalRow(row: Int): IndexedVector {
            this@RevisedSimplex.pivotalRow(row)
            return pivotEtaVec
        }
        override fun weightFtran(pivotRow: IndexedVector): IndexedVector = this@RevisedSimplex.weightFtran(pivotRow)
        override fun spike(column: Int): IndexedVector {
            this@RevisedSimplex.spike(column)
            return spikeVec
        }
        override fun flipDelta(columns: IntArrayList, count: Int): IndexedVector? =
            this@RevisedSimplex.flipDelta(columns, count)
        override fun refactorAtSafePoint(): SimplexBasisRefactor? = refactorAtQualitySafePoint()
        override fun pivotalRowResidualAcceptable(row: Int): Boolean =
            this@RevisedSimplex.pivotalRowResidualAcceptable(row)
        override fun recoverNumerically(): SimplexBasisRefactor = refactorize(LpRefactorReason.NUMERICAL_RECOVERY)
        override fun foldPivot(row: Int, entering: Int, leaving: Int): PivotFold =
            this@RevisedSimplex.foldPivot(row, entering, leaving, withPivotEta = true)
        override fun columnNnz(column: Int): Int = this@RevisedSimplex.columnNnz(column)
        override fun sampleBoundSupport(column: Int, leavingRow: Int, enforced: BooleanArray?): TheoryProbe =
            probeTheorySupport(column, leavingRow, enforced)
    }
    private val dualPhase = DualSimplexPhase(
        basisLifecycle, workspace, pricingState, artificialBounds, costPerturbation, solveControl, observations,
        dualOperations, phaseMonitor, pricing,
        tolerance = tolerance, feasibilityTolerance = feasibilityTolerance, tuning = tuning,
    )

    private val basicValueCache = SimplexBasicValues()
    private var dualValuesCached = false
    private var cachedDualObjective: ExactLpObjective? = null
    private var cachedDualScaleVersion = 0L
    private var cachedDualCostExponent = 0

    private val work = solveControl.work

    // Building a scaling view is preparation the next solve reports, apart from the iterations its work limit caps.
    private val pendingNumericalWork = LpWork().apply { add(numerical.metrics.work) }

    private val cancellation: ExecutionControl = solveControl.cancellation

    private var deferUnscaledSourceDiagnostics = false

    override fun deferUnscaledSourceDiagnostics() {
        deferUnscaledSourceDiagnostics = true
    }

    override val scalingMetrics: LpScalingMetrics
        get() = numerical.metrics.copy(
            sourcePrimalResidual = observations.sourcePrimalResidual,
            sourceBoundViolation = observations.sourceBoundViolation,
            sourceBasicDualResidual = observations.sourceBasicDualResidual,
        )
    internal val scaleVersion: Long get() = numerical.version

    private val basisRepairer = EngineBasisRepairer()
    private val refactorPolicyConfig = RefactorPolicyConfig(
        hardUpdateCap = refactorUpdateLimit,
        relativeResidualTolerance = tuning.refactorRelativeResidualTolerance,
        maxRelativeResidualTolerance = tuning.refactorMaxRelativeResidualTolerance,
        syntheticWorkEnabled = syntheticWorkEnabled,
    )
    private var refactorPolicy = RefactorPolicy(refactorPolicyConfig)
    private var pendingSolveQuality: BasisSolveQuality? = null
    private var qualitySampleDue = false

    internal val lastRefactorPolicyMetrics: RefactorPolicyMetrics get() = refactorPolicy.metrics

    override val exactBasisCache = ExactBasisCache(if (reuseRationalOrder) ::proposedRationalOrder else null)
    private var rejectedExactBasis: IntArray? = null

    private fun proposedRationalOrder(authority: ExactBasisAuthority): RationalBasisOrder? {
        val meter = authority.meter
        val state = model.exactState
        val original = constructionState
        if (state == null || original == null) return null
        meter.phase = ExactBasisPhase.ORDER_IDENTITY
        val availabilityWork = if (m == 0) 0L else 1L
        meter.charge(availabilityWork)
        val current = basisLifecycle.current
        // Updated factors cannot offer LU pivots, independently of the requested identity.
        if (basisLifecycle.factorized && current != null && current.updateCount != 0) {
            meter.orderDecline = ExactBasisOrderDecline.UPDATED
            return null
        }
        meter.charge(2L * state.model.keySize + numVars + 8L * m - availabilityWork, 256L + 8L * numVars + 8L * m)
        if (authority.model.exactState !== state || !original.sameMatrix(state) ||
            !authority.headings.contentEquals(basicVar) || !basisLifecycle.factorized || !trackedHeadingsConsistent()
        ) {
            meter.orderDecline = ExactBasisOrderDecline.STALE
            return null
        }
        if (current == null) return null
        // Reserve the owner's snapshot, all four copy getters, translation and validation scratch.
        meter.phase = ExactBasisPhase.ORDER_EXPORT
        meter.charge(16L * m + numVars, 768L + 48L * m + 4L * numVars)
        val order = current.ordering() ?: return null
        meter.poll()
        val sourceColumns = order.columns
        val units = order.unitRows
        val rows = order.rows
        val slots = order.slots
        if (sourceColumns.size != m || units.size != m || rows.size != m || slots.size != m) {
            meter.orderDecline = ExactBasisOrderDecline.INVALID
            return null
        }
        val positions = IntArray(numVars) { -1 }
        for (slot in authority.headings.indices) positions[authority.headings[slot]] = slot
        val translated = IntArray(m)
        for (slot in 0 until m) {
            val column = sourceColumns[slot]
            val unit = units[slot]
            if ((column !in 0 until numVars || unit != -1) && (column != -1 || unit !in 0 until m)) {
                meter.orderDecline = ExactBasisOrderDecline.INVALID
                return null
            }
            val heading = if (column >= 0) column else n + unit
            if (heading != basicVar[slot] || slots[slot] !in 0 until m) {
                meter.orderDecline = ExactBasisOrderDecline.STALE
                return null
            }
        }
        for (pivot in 0 until m) {
            val slot = slots[pivot]
            val heading = if (sourceColumns[slot] >= 0) sourceColumns[slot] else n + units[slot]
            translated[pivot] = positions[heading]
        }
        return RationalBasisOrder(rows, translated)
    }

    override fun continuationBasis(model: LpModel): Basis? {
        if (activeSolve?.isAdvancing == false) return null
        if (!continuationAvailable) return null
        val state = model.exactState ?: return null
        if (this.model.exactState !== state || constructionState?.sameMatrix(state) != true ||
            state.conflict != null || (0 until numVars).any { !model.exactBounds(it).consistent }
        ) {
            return null
        }
        val stopped = stoppedContinuationBasis
        val headings = stopped?.basicVars ?: basicVar
        val seats = stopped?.status ?: status
        if (rejectedExactBasis?.contentEquals(
                headings,
            ) == true || !basisStatusConsistent(model, headings, seats)
        ) {
            return null
        }
        return Basis(headings.copyOf(), seats.copyOf(), captureEligible = false)
    }

    override fun rejectSingularBasis(model: LpModel, basis: Basis): Boolean {
        if (activeSolve != null) return false
        val matches = if (model.exactState == null) this.model === model else this.model.exactState === model.exactState
        if (!matches || !basis.basicVars.contentEquals(basicVar)) return false
        rejectedExactBasis = basis.basicVars.copyOf()
        invalidateUncertainBasisState()
        return true
    }

    // One carrier per role: a solver may reuse the form it kept when its own vector comes back to
    // `BasisSolver.update`, which keeps an update at one FTRAN; a shared vector would defeat that.
    private val spikeVec = workspace.spikeVec
    private val pricingSpikeVec = workspace.pricingSpikeVec
    private val pivotEtaVec = workspace.pivotEtaVec
    private val rhsVec = workspace.rhsVec
    private val dualVec = workspace.dualVec

    // The work meter charges from this rather than the solver's fill, which differs between basis solvers; this
    // depends only on the model and the pivot path.
    private var nnzB = 0

    // Fed from the previous iteration's FTRAN and BTRAN results to steer the solver's sweep choice.
    private var ftranDensity = 0.0
    private var btranDensity = 0.0
    private var dseFtranDensity = 0.0

    // Null on any failure other than dual unboundedness, so the caller only prunes on a genuine infeasibility.
    override var infeasibleBasis: Basis? = null
        private set
    override var infeasibleRow: Int = -1
        private set

    // ρ = B⁻ᵀeᵣ; null unless `solve` returned null on infeasibility.
    override var infeasibleRay: DoubleArray? = null
        private set

    override var floatRecession: FloatLpRecession? = null
        private set

    // Uncharged: it informs the budgeting policy, and a meter that grew when the policy is on would measure itself.
    private fun recordDegeneracy(y: DoubleArray) {
        if (!trackDegeneracy) return
        val products = columnProducts(y)
        var count = 0
        for (j in 0 until numVars) {
            if (status[j] == VarStatus.BASIC) continue
            if (abs(cost(j) - products[j]) <= tolerance) count++
        }
        observations.degenerateColumns = count
    }

    override val lastDegenerateColumns: Int get() = observations.degenerateColumns
    override val lastColumns: Int get() = numVars
    override val lastPivots: Int get() = observations.pivots
    override val lastRefactorizations: Int get() = observations.refactorizations
    override val lastWarmStarted: Boolean get() = observations.warmStarted
    override val lastWorkOps: Long get() = work.ops
    override val lastSingularRefactorizations: Int get() = observations.singularRefactorizations
    override val lastSmallPivotBails: Int get() = observations.smallPivotBails
    override val lastMetrics: LpSolveMetrics get() = observations.snapshot(work.ops)
    override fun pausedDualProposal(cancellation: ExecutionControl): DoubleArray? {
        if (activeSolve?.isAdvancing != false || cancellation()) return null
        val proposal = DoubleArray(m)
        var nonzero = false
        // Row multipliers can lag the basis; exact checking against the original model supplies authority.
        for (row in 0 until m) {
            if (row % 256 == 0 && cancellation()) return null
            val value = try {
                numerical.sourceDual(row, dualValues[row])
            } catch (_: LpScalingArithmeticException) {
                return null
            }
            if (!value.isFinite()) return null
            proposal[row] = value
            if (value != 0.0) nonzero = true
        }
        return proposal.takeIf { nonzero && !cancellation() }
    }

    override val trialProgress: Map<String, Long> get() {
        val samples = progressTrace?.samples ?: return emptyMap()
        return buildMap {
            put("ProgressSamples", samples.size.toLong())
            samples.firstOrNull()?.let { put("FirstViolatedBasics", it.violatedBasics.toLong()) }
            samples.lastOrNull()?.let {
                put("LastViolatedBasics", it.violatedBasics.toLong())
                put("ProgressPhase" + it.phase.name, 1L)
            }
            progressTrace?.let {
                put("DegenerateSteps", it.degenerateSteps.values.sumOf(Int::toLong))
                put("BoundFlips", it.boundFlips.values.sumOf(Int::toLong))
                put("PricedColumns", it.pricedColumns)
            }
            put("NumericalWork", work.ops)
            put("Pivots", lastPivots.toLong())
            lastTermination?.let { put("Termination" + it.name, 1L) }
        }
    }

    init {
        if (initialMatrix == null) rebuildRowView() else {
            rowPtr = initialMatrix.rowPtr
            rowCols = initialMatrix.rowCols
            rowVals = initialMatrix.rowVals
            rowMaxAbs = initialMatrix.rowMaxAbs
            maxColNnz = initialMatrix.maxColNnz
        }
    }

    private fun matrixView(): SimplexMatrixView =
        SimplexMatrixView(numerical, columns, colPtr, rowIdx, colVal, rowPtr, rowCols, rowVals, rowMaxAbs, maxColNnz)

    private fun rebuildRowView() {
        // Counting-sort the column view by row into flat CSR for hypersparse pivotal-row assembly.
        val counts = IntArray(m)
        for (k in rowIdx.indices) counts[rowIdx[k]]++
        val ptr = IntArray(m + 1)
        var offset = 0
        for (i in 0 until m) {
            ptr[i] = offset
            offset += counts[i]
            counts[i] = ptr[i]
        }
        ptr[m] = offset
        val cols = IntArray(offset)
        val vals = DoubleArray(offset)
        val maxAbs = DoubleArray(m)
        var widestCol = 0
        for (j in 0 until numVars) {
            val start = colPtr[j]
            val end = colPtr[j + 1]
            val nnz = end - start
            if (nnz > widestCol) widestCol = nnz
            for (k in start until end) {
                val i = rowIdx[k]
                val at = counts[i]++
                val v = colVal[k]
                cols[at] = j
                vals[at] = v
                val mag = abs(v)
                if (mag > maxAbs[i] || mag.isNaN()) maxAbs[i] = mag
            }
        }
        rowPtr = ptr
        rowCols = cols
        rowVals = vals
        rowMaxAbs = maxAbs
        maxColNnz = widestCol
    }

    private fun columnNnz(j: Int): Int = colPtr[j + 1] - colPtr[j]

    // Costs the column's nonzeros rather than m, since an indexed vector clears only what it stored.
    private fun scatterColumn(j: Int, into: IndexedVector) {
        work.add(columnNnz(j))
        into.scatterStored(rowIdx, colPtr[j], colVal, colPtr[j], columnNnz(j))
    }

    // Uncharged pricing reads the current owner so an unscaled fallback cannot retain a retired CSC generation.
    internal fun columnDot(y: DoubleArray, j: Int): Double {
        if (j >= n) return y[j - n]
        var sum = 0.0
        for (k in colPtr[j] until colPtr[j + 1]) sum += colVal[k] * y[rowIdx[k]]
        return sum
    }

    private fun dotColumn(y: DoubleArray, j: Int): Double {
        chargeColumn(j)
        return columnDot(y, j)
    }

    private fun chargeColumn(j: Int) {
        work.add(columnNnz(j))
    }

    // One transposed pass gives each column the bits `columnDot` would; a logical's unit entry makes it yᵢ.
    private fun columnProducts(y: DoubleArray): DoubleArray {
        val out = columnProductValues
        for (j in 0 until n) {
            var sum = 0.0
            for (k in colPtr[j] until colPtr[j + 1]) sum += colVal[k] * y[rowIdx[k]]
            out[j] = sum
        }
        for (i in 0 until m) out[n + i] = y[i]
        return out
    }

    private fun solver(): BasisSolver = basisLifecycle.solver(
        columns,
        basisSolverFactory,
        refactorUpdateLimit,
        pricing.basisEntryLimit,
        pricing.basisWorkLimit,
    ) { cancellation() }

    internal var hasImportedFactors: Boolean = false
        private set
    private var factorCopyFailed = false

    override fun close() {
        initialFactorCopy = null
        val pending = activeSolve
        activeSolve = null
        runFinally({
            artificialBounds.clear()
            costPerturbation.clear()
            continuationAvailable = false
            stoppedContinuationBasis = null
            exactBasisCache.clear()
            clearSolveOutcome()
            val failure = basisLifecycle.retire()
            basicValueCache.invalidate()
            invalidateDualCache()
            solvedExactState = null
            failure?.let { throw it }
        }) {
            // An advancing operation unwinds through its own failure path.
            if (pending?.isAdvancing != true) pending?.close()
        }
    }

    private var repairStop: BasisRepairStop? = null
    private var repairCallbackFailure: Throwable? = null

    // A singular factorization goes to basis repair; `SimplexBasisRefactor.FAILED` leaves this engine unable to solve
    // until a later call succeeds.
    private fun refactorize(reason: LpRefactorReason): SimplexBasisRefactor = profiled(SimplexProfilePhase.REFACTOR) {
        invalidateDualCache()
        if (repairStop != null) {
            observations.termination = repairTermination()
            return@profiled SimplexBasisRefactor.FAILED
        }
        val copied = initialFactorCopy
        initialFactorCopy = null
        if (copied != null) {
            nnzB = 0
            for (slot in basicVar.indices) nnzB += columnNnz(basicVar[slot])
            work.add(nnzB)
            if (reason != LpRefactorReason.WARM_START ||
                !copied.install(basisLifecycle, columns, n, pricing.basisEntryLimit, pricing.basisWorkLimit) {
                    cancellation()
                }
            ) {
                factorCopyFailed = true
                observations.termination = if (cancellation()) LpFloatTermination.CANCELLED
                else LpFloatTermination.NUMERICAL
                return@profiled SimplexBasisRefactor.FAILED
            }
            hasImportedFactors = true
            refactorPolicy.importResidualBackoff(copied.residualBackoff)
            recordFactorization(checkNotNull(basisLifecycle.current), basisChanged = false)
            val weights = copied.dualWeights
            if (weights != null && weights.size == m) {
                pricingState.installSteepestEdge(weights)
            } else if (!pricingState.weightsValid) {
                pricingState.initDevex()
            }
            return@profiled SimplexBasisRefactor.UNCHANGED
        }
        observations.refactorizations++
        when (reason) {
            LpRefactorReason.INITIAL -> observations.initialRefactorizations++
            LpRefactorReason.WARM_START -> observations.warmStartRefactorizations++
            LpRefactorReason.SINGULAR_RECOVERY -> observations.singularRecoveryRefactorizations++
            LpRefactorReason.UPDATE_LIMIT -> observations.updateLimitRefactorizations++
            LpRefactorReason.BACKEND_REQUESTED -> observations.backendRequestedRefactorizations++
            LpRefactorReason.RECONCILE_RECOVERY -> observations.reconcileRecoveryRefactorizations++
            LpRefactorReason.NUMERICAL_RECOVERY -> observations.numericalRecoveryRefactorizations++
            LpRefactorReason.PRIMAL -> observations.primalRefactorizations++
        }
        nnzB = 0
        for (t in 0 until m) nnzB += columnNnz(basicVar[t])
        // The entries the elimination reads, not the fill it produces.
        work.add(nnzB)
        val solver = solver()
        val buildBefore = operationWork(solver)
        try {
            basisLifecycle.factorized = try {
                solver.refactorize(basicVar)
            } catch (_: ArithmeticException) {
                false
            }
            if (!basisLifecycle.factorized) {
                observations.singularRefactorizations++
                val remaining = solveControl.effectiveWorkLimit.takeIf { it > 0 }?.let { maxOf(0, it - work.ops) }
                val control = BasisRepairControl(cancellation, remaining)
                val recovery = try {
                    basisRepairer.recover(
                        solver,
                        basicVar,
                        n,
                        model.basisBoundStates(numericalMode),
                        status,
                        cancellation,
                        control,
                    )
                } finally {
                    work.add(control.spentWork)
                    repairStop = control.stop
                    repairCallbackFailure = control.callbackFailure
                    if (repairStop != null) observations.termination = repairTermination()
                }
                return@profiled when (recovery) {
                    is BasisRecoveryResult.Failed -> {
                        numericalFailure = true
                        if (recovery.decline == BasisRepairDecline.CANCELLED) {
                            repairStop = BasisRepairStop.CANCELLED
                            observations.termination = LpFloatTermination.CANCELLED
                        }
                        invalidateBasisDependentState()
                        SimplexBasisRefactor.FAILED
                    }

                    is BasisRecoveryResult.Recovered -> {
                        installRecoveredBasis(recovery.state)
                        recordFactorization(solver, basisChanged = true)
                        SimplexBasisRefactor.BASIS_CHANGED
                    }
                }
            }
            basisLifecycle.columns = basicVar.copyOf()
            basisLifecycle.unitRows = IntArray(m) { -1 }
            recordFactorization(solver, basisChanged = false)
            return@profiled SimplexBasisRefactor.UNCHANGED
        } finally {
            val buildAfter = operationWork(solver)
            val measured = if (buildBefore == null || buildAfter == null ||
                buildAfter.refactorization.attempts <= buildBefore.refactorization.attempts
            ) null else operationDelta(buildBefore, buildAfter) { it.refactorization.mergedWith(it.repair) }
            if (measured == null) observations.basisBuildUnmeasured++ else observations.basisBuildWork += measured
            if (buildBefore != null && buildAfter != null) {
                observations.basisBuildDeclines += maxOf(0L,
                    buildAfter.refactorization.declines - buildBefore.refactorization.declines) + maxOf(0L,
                    buildAfter.repair.declines - buildBefore.repair.declines)
            }
        }
    }

    private fun recordFactorization(solver: BasisSolver, basisChanged: Boolean) {
        numericalFailure = false
        observations.factorEntriesBuilt += solver.nnz.toLong()
        // Read off the solver, so unlike the work meter this measures the basis solver in play.
        if (m > 0 && nnzB > 0) {
            val held = solver.nnz.toDouble()
            val fill = held / nnzB
            if (fill > observations.maxLuFill) observations.maxLuFill = fill
            val density = held / (m.toDouble() * m.toDouble())
            if (density > observations.maxLuDensity) {
                observations.maxLuDensity = density
                observations.maxLuDim = m
            }
        }
        refactorPolicy.recordFactorization(
            solver.nnz,
            solver.basisWork?.build?.installedBuildUnits,
            solver.rcond,
            basisChanged,
        )
        if (basisChanged) pricingState.invalidateWeights()
        pendingSolveQuality = null
        qualitySampleDue = false
    }

    private fun installRecoveredBasis(recovered: EngineBasisState) {
        recovered.headings.copyInto(basicVar)
        recovered.statuses.copyInto(status)
        basisLifecycle.columns = recovered.ownerColumns
        basisLifecycle.unitRows = recovered.ownerUnitRows
        basisLifecycle.factorized = true
        nnzB = 0
        for (slot in 0 until m) nnzB += columnNnz(basicVar[slot])
        invalidateBasisDependentState()
        basisLifecycle.factorized = true
        basisLifecycle.kept = true
    }

    private fun invalidateDualCache() {
        dualValuesCached = false
        cachedDualObjective = null
    }

    private fun invalidateBasisDependentState() {
        exactBasisCache.clear()
        clearNumericalPublication()
        invalidateDualCache()
        ftranDensity = 0.0
        btranDensity = 0.0
        dseFtranDensity = 0.0
        pricingState.invalidateWeights()
        basisLifecycle.kept = false
    }

    // Dense FTRAN/BTRAN traverses the full basis and folded updates; an empty right-hand side traverses nothing.
    private fun chargeSolve(rhs: IndexedVector, operation: SimplexBasisOperation) {
        if (rhs.count == 0) return
        val charge = nnzB.toLong() + (basisLifecycle.current?.updateCount ?: 0).toLong() * m
        work.add(charge)
        progressTrace?.basisSolve(operation, charge)
    }

    // Hypersparse FTRAN/BTRAN cost from input/output support, average column density, and folded updates,
    // capped by the dense sweep. Depends only on the mathematical basis and pivot path, never on backend LU fill.
    private fun chargeSparseSolve(rhsCount: Int, resultCount: Int, operation: SimplexBasisOperation) {
        if (rhsCount == 0) return
        val updates = (basisLifecycle.current?.updateCount ?: 0).toLong()
        val support = rhsCount.toLong() + resultCount.toLong()
        val avgCol = if (m > 0) (nnzB / m).coerceAtLeast(1).toLong() else 1L
        val sparse = support * (avgCol + 1L) + updates + 1L
        val dense = nnzB.toLong() + updates * m.toLong()
        val charge = minOf(sparse, dense).coerceAtLeast(1L)
        work.add(charge)
        progressTrace?.basisSolve(operation, charge)
    }

    private fun operationDelta(
        before: BasisOperationWork?,
        after: BasisOperationWork?,
        phase: (BasisOperationWork) -> BasisPhaseWork,
    ): Long? {
        if (before == null || after == null || !before.complete || !after.complete || before.saturated ||
            after.saturated
        ) {
            return null
        }
        val start = phase(before).units
        val end = phase(after).units
        return if (end >= start) end - start else null
    }

    @Suppress("TooGenericExceptionCaught")
    private fun operationWork(solver: BasisSolver): BasisOperationWork? = try {
        solver.basisOperationWork
    } catch (_: Throwable) {
        null
    }

    private fun sampleSolveQuality(
        solver: BasisSolver,
        rhs: DoubleArray,
        solution: IndexedVector,
        transpose: Boolean,
        cadenceChecked: Boolean = false,
    ) {
        if ((!cadenceChecked && !shouldSampleQuality(transpose)) || (cadenceChecked && cancellation())) return
        val quality = try {
            solver.solveQuality(rhs, solution, transpose)
        } catch (_: ArithmeticException) {
            BasisSolveQuality(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
        }
        if (solver.updateCount == 0) {
            refactorPolicy.recordFreshResidual(quality, transpose)
            return
        }
        val pending = pendingSolveQuality
        if (pending == null || quality.relativeResidual > pending.relativeResidual ||
            !quality.relativeResidual.isFinite()
        ) {
            pendingSolveQuality = quality
        }
    }

    private fun shouldSampleQuality(transpose: Boolean = false): Boolean =
        refactorPolicy.shouldSample(
            cancelled = false,
            updateCount = basisLifecycle.current?.updateCount ?: 0,
            transpose = transpose,
        ) && !cancellation()

    private fun denseColumn(column: Int): DoubleArray = qualityRhs.also { dense ->
        dense.fill(0.0)
        for (k in colPtr[column] until colPtr[column + 1]) dense[rowIdx[k]] = colVal[k]
    }

    internal fun sparseAxpy(destination: DoubleArray, alpha: Double, column: Int) {
        if (alpha == 0.0) return
        for (k in colPtr[column] until colPtr[column + 1]) destination[rowIdx[k]] += alpha * colVal[k]
    }

    private fun ftranDense(
        b: DoubleArray,
        out: DoubleArray,
        carrier: IndexedVector,
        boundUpdateFtran: Boolean = false,
    ): DoubleArray {
        requireFiniteRhs(b)
        carrier.scatter(b)
        chargeSolve(carrier, SimplexBasisOperation.DENSE_FTRAN)
        val solver = solver()
        val before = operationWork(solver)
        profiled(SimplexProfilePhase.FTRAN) { solver.ftran(carrier, expectedDensity = 1.0) }
        refactorPolicy.recordBasisSolve(
            operationDelta(before, operationWork(solver)) { it.ftran },
            boundUpdateFtran,
        )
        if (qualitySampleDue || shouldSampleQuality(transpose = false)) {
            qualitySampleDue = false
            sampleSolveQuality(solver, b, carrier, transpose = false, cadenceChecked = true)
        }
        return carrier.gather(out)
    }

    private fun requireFiniteRhs(b: DoubleArray) {
        for (x in b) if (!x.isFinite()) throw BasisArithmeticException("nonfinite basis right-hand side")
    }

    private fun btranDense(
        b: DoubleArray, out: DoubleArray, carrier: IndexedVector, objective: Boolean = false,
    ): DoubleArray {
        requireFiniteRhs(b)
        carrier.scatter(b)
        return btranPrepared(b, out, carrier, objective)
    }

    private fun btranPrepared(
        b: DoubleArray, out: DoubleArray, carrier: IndexedVector, objective: Boolean,
    ): DoubleArray {
        chargeSolve(carrier, SimplexBasisOperation.DENSE_BTRAN)
        val solver = solver()
        val before = operationWork(solver)
        if (objective) observations.objectiveTransposeSolves++
        profiled(SimplexProfilePhase.BTRAN) { solver.btran(carrier, expectedDensity = 1.0) }
        refactorPolicy.recordBasisSolve(operationDelta(before, operationWork(solver)) { it.btran })
        if (qualitySampleDue || shouldSampleQuality(transpose = true)) {
            qualitySampleDue = false
            sampleSolveQuality(solver, b, carrier, transpose = true, cadenceChecked = true)
        }
        return carrier.gather(out)
    }

    // Left exactly as the solver filled it, so `foldPivot` can hand it back without another solve.
    private fun spike(q: Int) {
        scatterColumn(q, spikeVec)
        val rhsCount = spikeVec.count
        val solver = solver()
        val before = operationWork(solver)
        try {
            profiled(SimplexProfilePhase.FTRAN) { solver.ftran(spikeVec, ftranDensity) }
        } finally {
            chargeSparseSolve(rhsCount, spikeVec.count, SimplexBasisOperation.ENTERING_FTRAN)
        }
        refactorPolicy.recordBasisSolve(operationDelta(before, operationWork(solver)) { it.ftran })
        if (qualitySampleDue || shouldSampleQuality(transpose = false)) {
            qualitySampleDue = false
            sampleSolveQuality(solver, denseColumn(q), spikeVec, transpose = false, cadenceChecked = true)
        }
        ftranDensity = spikeVec.density
    }

    // Ratio tests choosing by strictly better step, or lowest index under Bland's rule, resolve near-ties in visit
    // order; reading densely keeps that ascending by row. `spikeVec` keeps the indexed form for `foldPivot`.
    private fun spikeDense(q: Int, out: DoubleArray): DoubleArray {
        spike(q)
        return spikeVec.gather(out)
    }

    // Δβ = B⁻¹ Σ_{f flipped} (s_f − s_f') A_f in the pre-pivot factorization.
    @Suppress("ReturnCount")
    private fun flipDelta(columns: IntArrayList, count: Int): IndexedVector? {
        rhsVec.clear()
        for (f in 0 until count) {
            val column = columns[f]
            val delta = when (status[column]) {
                VarStatus.AT_LOWER -> lowerAt(column) - upperAt(column)
                VarStatus.AT_UPPER -> upperAt(column) - lowerAt(column)
                else -> return null
            }
            if (!delta.isFinite()) return null
            val nnz = columnNnz(column)
            work.add(nnz)
            rhsVec.addScaledStored(delta, rowIdx, colPtr[column], colVal, colPtr[column], nnz)
        }
        var finite = true
        rhsVec.forEachStored { _, value -> if (!value.isFinite()) finite = false }
        if (!finite) return null
        val rhsCount = rhsVec.count
        if (rhsCount == 0) return rhsVec
        val solver = solver()
        val before = operationWork(solver)
        try {
            profiled(SimplexProfilePhase.FTRAN) { solver.ftran(rhsVec, maxOf(ftranDensity, rhsVec.density)) }
        } finally {
            chargeSparseSolve(rhsCount, rhsVec.count, SimplexBasisOperation.FLIP_FTRAN)
        }
        refactorPolicy.recordBasisSolve(operationDelta(before, operationWork(solver)) { it.ftran })
        return rhsVec
    }

    // ρ = B⁻ᵀeᵣ, left as the solver filled it. Defer residual sampling to the following FTRAN where
    // quality verification visits only the spike's support instead of scanning all n columns of B.
    private fun pivotalRow(r: Int) {
        pivotEtaVec.unit(r)
        val solver = solver()
        val before = operationWork(solver)
        try {
            profiled(SimplexProfilePhase.BTRAN) { solver.btran(pivotEtaVec, btranDensity) }
        } finally {
            chargeSparseSolve(1, pivotEtaVec.count, SimplexBasisOperation.PIVOTAL_BTRAN)
        }
        refactorPolicy.recordBasisSolve(operationDelta(before, operationWork(solver)) { it.btran })
        if (solver.updateCount > 0 && shouldSampleQuality(transpose = true)) qualitySampleDue = true
        btranDensity = pivotEtaVec.density
    }

    // τ = B⁻¹ ρ for exact dual steepest-edge updates, charged by hypersparse support without triggering quality
    // samples.
    private fun weightFtran(pivotRow: IndexedVector): IndexedVector {
        val rhsCount = pivotRow.count
        pricingSpikeVec.copyFrom(pivotRow)
        val solver = solver()
        profiled(SimplexProfilePhase.FTRAN) { solver.ftran(pricingSpikeVec, dseFtranDensity) }
        val charge = 2L * (rhsCount + pricingSpikeVec.count) + solver.updateCount.toLong() + 1L
        work.add(charge)
        progressTrace?.basisSolve(SimplexBasisOperation.WEIGHT_FTRAN, charge)
        dseFtranDensity = pricingSpikeVec.density
        return pricingSpikeVec
    }

    // `basicVar` must already name the new basis, since a rebuild here factorizes it. `withPivotEta` offers
    // `pivotEtaVec`, which a dual pivot has in hand and a primal one does not.
    private fun foldPivot(r: Int, q: Int, leaving: Int, withPivotEta: Boolean): PivotFold {
        invalidateDualCache()
        work.add(m)
        nnzB += columnNnz(q) - columnNnz(leaving)
        val solver = solver()
        val before = operationWork(solver)
        val outcome = profiled(SimplexProfilePhase.UPDATE) {
            solver.update(r, q, spikeVec, if (withPivotEta) pivotEtaVec else null)
        }
        if (outcome != BasisUpdate.SINGULAR) {
            refactorPolicy.recordAcceptedUpdate(operationDelta(before, operationWork(solver)) { it.update })
        }
        // APPLIED leaves the factors fit to carry on; REFACTORIZE leaves them fit but worn, and SINGULAR
        // parted them from the basis so only a rebuild recovers. The policy rebuilds on either of the
        // latter, and on an APPLIED once its update cap, cost or residual trigger fires.
        if (outcome != BasisUpdate.SINGULAR) {
            exactBasisCache.clear()
            basisLifecycle.columns[r] = q
            basisLifecycle.unitRows[r] = -1
        }
        val trigger = refactorPolicy.chooseAtSafePoint(
            solver.updateCount,
            solver.nnz,
            backendRequested = outcome == BasisUpdate.REFACTORIZE,
            backendSingular = outcome == BasisUpdate.SINGULAR,
            quality = pendingSolveQuality.also { pendingSolveQuality = null },
        )
        if (trigger == null) return PivotFold.UPDATED
        lastSafePointTrigger = trigger
        val reason = trigger.refactorReason()
        return when (refactorize(reason)) {
            SimplexBasisRefactor.UNCHANGED -> PivotFold.REBUILT
            SimplexBasisRefactor.BASIS_CHANGED -> PivotFold.BASIS_CHANGED
            SimplexBasisRefactor.FAILED -> PivotFold.FAILED
        }
    }

    private fun duals(): DoubleArray {
        if (costPerturbation.active) {
            invalidateDualCache()
            for (i in 0 until m) dualRhs[i] = costPerturbation.costAt(numerical, basicVar[i])
            return btranDense(dualRhs, dualValues, dualVec, objective = true)
        }
        val column = objectiveCostColumn()
        // Zero objective (the gated feasibility filter): the duals solve `Bᵀy = 0`, so the whole
        // BTRAN — a full pass over the factors, once per iteration — is a zero vector.
        if (column == NO_OBJECTIVE_COST) {
            dualValues.fill(0.0)
            return dualValues
        }
        if (column >= 0 && status[column] != VarStatus.BASIC) {
            // The transpose call still supplies basis accounting and numerical quality checks.
            dualRhs.fill(0.0)
            dualVec.clear()
            return btranPrepared(dualRhs, dualValues, dualVec, objective = true)
        }
        for (i in 0 until m) dualRhs[i] = cost(basicVar[i])
        return btranDense(dualRhs, dualValues, dualVec, objective = true)
    }

    private fun objectiveCostColumn(): Int =
        objectiveCostColumn ?: numerical.objectiveCostColumn().also { objectiveCostColumn = it }

    private fun captureBasis(captureEligible: Boolean): Basis = Basis(
        basicVar.copyOf(),
        status.copyOf(),
        captureEligible = captureEligible,
        dualWeights = pricingState.exportWeights(),
        weightScaleVersion = numerical.prefixScaleVersion(),
        weightPrefixRows = m,
        weightPrefixCols = n,
        residualBackoff = refactorPolicy.exportResidualBackoff(),
    )

    private fun isAllLogicalBasis(): Boolean {
        for (i in 0 until m) if (basicVar[i] != model.slackCol(i)) return false
        return true
    }

    private fun completePendingDualWeights() {
        val prefix = pricingState.pendingWeightPrefix
        if (prefix < 0) return
        if (!basisLifecycle.factorized) {
            pricingState.initDevex()
        } else {
            val solver = solver()
            var completed = true
            for (row in prefix until m) {
                if (cancellation() || solveControl.workExhausted()) {
                    completed = false
                    break
                }
                pricingSpikeVec.unit(row)
                profiled(SimplexProfilePhase.BTRAN) { solver.btran(pricingSpikeVec, btranDensity) }
                val charge = 2L * (1 + pricingSpikeVec.count) + solver.updateCount.toLong() + 1L
                work.add(charge)
                val norm = pricingSpikeVec.nrm2()
                pricingState.setPendingWeight(row, norm * norm)
            }
            if (completed) pricingState.finishSteepestEdge() else pricingState.initDevex()
        }
    }

    private fun ensureDualPricingWeights() {
        completePendingDualWeights()
        if (!pricingState.weightsValid) {
            if (isAllLogicalBasis()) pricingState.initSteepestEdge() else pricingState.initDevex()
        }
    }

    // Bound tightening keeps a parent's optimal basis dual-feasible, so a warm solve resumes in a few pivots. A
    // mismatched or singular warm basis falls back to a cold start, so reuse is sound whatever its origin.
    override fun solve(warm: Basis?): FloatLpResult? {
        check(activeSolve == null) { "LP solve is suspended" }
        val progress = SolveProgress()
        return immediateWork {
            runNumericalSolve(progress) { reset -> solveCore(warm, reuse = false, reset = reset, progress = progress) }
        }
    }

    override fun openSolve(allowance: LpFloatAllowance?, retainFundingStop: Boolean): WorkCursor<FloatLpResult?> =
        openSolve(allowance, retainFundingStop, warm = null)

    override fun openSolve(
        allowance: LpFloatAllowance?,
        retainFundingStop: Boolean,
        warm: Basis?,
    ): WorkCursor<FloatLpResult?> {
        check(activeSolve == null) { "LP solve is suspended" }
        return WorkCursor<FloatLpResult?>(completed = { activeSolve = null }) {
            val previous = solveControl.floatAllowance
            solveControl.floatAllowance = allowance
            solveControl.retainFundingStop = retainFundingStop
            val reuse = warm == null && solveStarted
            val progress = SolveProgress()
            try {
                runNumericalSolve(progress) { reset ->
                    solveCore(warm, reuse = reuse, reset = reset, progress = progress)
                }
            } finally {
                solveControl.floatAllowance = previous
                solveControl.retainFundingStop = false
            }
        }.also { activeSolve = it }
    }

    override fun promoteSolve(allowance: LpFloatAllowance): Boolean {
        val previous = solveControl.floatAllowance ?: return false
        val restartsShrink = allowance.restarts > 0 &&
            (previous.restarts == 0 || allowance.restarts < previous.restarts)
        if (activeSolve == null || allowance.work < previous.work ||
            allowance.iterations < previous.iterations || restartsShrink
        ) {
            return false
        }
        solveControl.floatAllowance = allowance
        return true
    }

    private suspend fun pauseNumerical(iterations: Long? = null) {
        val cursor = activeSolve ?: return
        solveControl.chargeWork()
        profiledCheckpoint { cursor.checkpoint(work.ops) }
        while (solveControl.retainFundingStop && !cancellation()) {
            val stop = when {
                solveControl.workExhausted() -> LpFloatTermination.WORK
                iterations != null && iterations >= solveControl.maxIterations -> LpFloatTermination.PIVOTS
                else -> break
            }
            observations.termination = stop
            profiledCheckpoint { cursor.pauseAt(work.ops) }
            observations.termination = null
        }
    }

    // An unenforced row's slack is pivoted into the basis and never leaves or re-enters, so the row only defines it.
    // Only `enforced` and the rhs change between calls, so the kept factorization carries over. Sound only for an
    // all-zero objective, where every basis is dual-feasible; with nothing kept this is a cold start, whose all-slack
    // basis already has every unenforced slack basic.
    override fun resolveGated(enforced: BooleanArray): FloatLpResult? {
        check(activeSolve == null) { "LP solve is suspended" }
        val progress = SolveProgress()
        return immediateWork {
            runNumericalSolve(progress) { reset ->
                solveCore(null, reuse = true, enforced = enforced, reset = reset, progress = progress)
            }
        }
    }

    override fun prepareLogicals(token: ExecutionControl): Basis? = prepareSourceBasis(null, token)

    override fun prepareBasis(basis: Basis, token: ExecutionControl): Basis? = prepareSourceBasis(basis, token)

    internal fun prepareScalarAdoption(
        previous: LpModel,
        next: LpModel,
        token: ExecutionControl,
        staging: LpComponentStaging,
    ): LpScalarAdoption? {
        val source = previous.exactState ?: return null
        val target = next.exactState ?: return null
        if (model !== previous || activeSolve != null || !basisLifecycle.kept || !basisLifecycle.factorized ||
            next.n != n || next.m != m || token()
        ) return null
        val view = numerical
        staging.reserve(numVars.toLong() + 1L)
        if (!source.sameMatrix(target) ||
            (0 until numVars).any { source.model.column(it).origin != target.model.column(it).origin }
        ) return null

        staging.reserve(dualBoundPresence.adoptionWork(previous, next))
        val nextView = stagedRefresh(view, next, staging) ?: return null
        return LpScalarAdoption {
            check(model === previous && numerical === view && activeSolve == null)
            continuationAvailable = false
            stoppedContinuationBasis = null
            replaceModel(next)
            numerical = nextView
            solveControl.stopToken = token
            observations.termination = null
            clearNumericalPublication()
        }
    }

    private fun stagedRefresh(view: LpScalingView, next: LpModel, staging: LpComponentStaging): LpScalingView? {
        staging.reserveConstruction(view.refreshWorkBound(next))
        staging.startConstruction()
        var refreshed: LpScalingView? = null
        try {
            refreshed = view.refresh(next)
        } finally {
            staging.recordConstruction(refreshed?.let { LpSolveMetrics(preparationOps = it.metrics.work) },
                complete = refreshed != null)
        }
        return refreshed
    }

    internal fun scalarFork(
        previous: LpModel,
        next: LpModel,
        warm: Basis,
        token: ExecutionControl,
        staging: LpComponentStaging,
        limits: LpPricingOptions,
    ): LpScalarFork? {
        val source = model.exactState ?: return null
        val target = next.exactState ?: return null
        if (model !== previous || activeSolve != null || !basisLifecycle.kept || !basisLifecycle.factorized ||
            basisSolverFactory != null || next.n != n || next.m != m || token()
        ) return null
        val view = numerical
        val scan = 4L * (numVars.toLong() + n + m) + colVal.size + 64L
        staging.reserve(scan)
        if (!source.sameMatrix(target) || !warm.validFor(target.model) ||
            !warm.basicVars.contentEquals(basicVar) ||
            (0 until numVars).any { source.model.column(it).origin != target.model.column(it).origin }
        ) return null
        if (token() || model !== previous || model.exactState !== source || numerical !== view ||
            activeSolve != null || !basisLifecycle.kept || !basisLifecycle.factorized ||
            !warm.basicVars.contentEquals(basicVar)
        ) return null
        val factors = probeFactorCopy() ?: return null
        val forkPricing = pricing.copy(
            basisEntryLimit = minOf(pricing.basisEntryLimit, limits.basisEntryLimit),
            basisWorkLimit = minOf(pricing.basisWorkLimit, limits.basisWorkLimit),
        )
        if (factors.entries > forkPricing.basisEntryLimit || factors.additionalWork > forkPricing.basisWorkLimit) {
            return null
        }
        val nextView = stagedRefresh(view, next, staging) ?: return null
        val workspaceWork = simplexWorkspaceWork(m, numVars)
        val copyHeaders = 6L * m + 64L
        if (factors.additionalWork > Long.MAX_VALUE - copyHeaders ||
            factors.additionalWork + copyHeaders > Long.MAX_VALUE - workspaceWork
        ) throw LpProjectionStop()
        staging.reserveConstruction(0L, workspaceWork + factors.additionalWork + copyHeaders)
        if (token() || model !== previous || model.exactState !== source || numerical !== view ||
            activeSolve != null || !basisLifecycle.kept || !basisLifecycle.factorized ||
            !warm.basicVars.contentEquals(basicVar)
        ) throw LpProjectionStop()
        val remaining = staging.startConstruction()
        val matrix = matrixView()
        val copy = SimplexFactorCopy(matrix.columns, factors, warm.basicVars,
            basisLifecycle.columns, basisLifecycle.unitRows, pricingState.exportWeights(),
            refactorPolicy.exportResidualBackoff())
        return LpScalarFork {
            RevisedSimplex(next, token, refactorUpdateLimit, iterationLimit, remaining,
                trackDegeneracy, basisSolverFactory, forkPricing, reuseRationalOrder,
                scalingOptions.copy(numericalMode = numericalMode),
                feasibilityTolerance, primalPricingTolerance, syntheticWorkEnabled, phaseOneLongSteps,
                phaseOneIncrementalValues, singletonStart, initialScaling = nextView, initialMatrix = matrix,
                allowUnscaledFallback = false, initialFactorCopy = copy, tuning = tuning,
                numericalMode = numericalMode)
        }
    }

    override val hasRetainedFactors: Boolean
        get() = activeSolve == null && basisLifecycle.kept && basisLifecycle.factorized

    override fun discardRetainedBasis() {
        if (activeSolve != null) return
        basisLifecycle.kept = false
        basicValueCache.invalidate()
    }

    override fun retainedBasis(): Basis? {
        if (activeSolve != null) return null
        if (!basisLifecycle.kept || !basisLifecycle.factorized || !headingsMatchStatuses(basicVar, status)) return null
        return captureBasis(captureEligible = false)
    }

    private fun prepareSourceBasis(warm: Basis?, token: ExecutionControl): Basis? {
        if (activeSolve != null) return null
        observations.termination = null
        continuationAvailable = false
        stoppedContinuationBasis = null
        exactBasisCache.clear()
        resetSolveState(false)
        basisLifecycle.kept = false
        basicValueCache.invalidate()
        pricingState.invalidateWeights()
        if (model.exactState == null || token()) return null
        solveControl.stopToken = token
        return try {
            val imported = warm != null && tryWarmStart(warm)
            if (!imported) coldStart()
            var prepared = refactorize(if (imported) LpRefactorReason.WARM_START else LpRefactorReason.INITIAL)
            if (prepared == SimplexBasisRefactor.FAILED && imported && !factorCopyFailed &&
                repairStop == null && !token() &&
                (workLimit == 0L || work.ops < workLimit)
            ) {
                coldStart()
                prepared = refactorize(LpRefactorReason.SINGULAR_RECOVERY)
            }
            if (prepared == SimplexBasisRefactor.FAILED || token() ||
                (workLimit > 0L && work.ops > workLimit)
            ) {
                null
            } else {
                basisLifecycle.kept = true
                captureBasis(captureEligible = false)
            }
        } catch (primary: BasisArithmeticException) {
            if (repairCallbackFailure === primary) closeAndRethrow(primary)
            close()
            null
        }
    }

    override fun adopt(state: LpExactState, token: ExecutionControl): Boolean {
        if (activeSolve != null) return false
        observations.termination = null
        val current = model.exactState ?: return false
        if (current === state) {
            if (token.pollStop()) return false
            solveControl.stopToken = token
            return true
        }
        if (!current.sameMatrix(state) || token.pollStop()) return false
        val next = state.ownerWorkingModel(LpProjectionMeter(cancellation = token)) ?: return false
        if (token.pollStop()) return false
        continuationAvailable = false
        stoppedContinuationBasis = null
        refreshNumerical(next)
        solveControl.stopToken = token
        clearSolveOutcome()
        return true
    }

    // Retires scaled factors atomically on decline.
    private fun refreshNumerical(next: LpModel) {
        val refreshed = numerical.refresh(next)
        if (refreshed != null) {
            replaceModel(next)
            numerical = refreshed
            pendingNumericalWork.add(refreshed.metrics.work)
            return
        }
        installUnscaledFallback(next)
    }

    private fun installUnscaledFallback(next: LpModel) {
        val fallback = LpScalingView.identityAfterFallback(next, numerical.metrics, numericalMode)
        val failure = basisLifecycle.retire()
        replaceModel(next)
        numerical = fallback
        pendingNumericalWork.add(fallback.metrics.work)
        columns = lpColumns(numerical)
        colPtr = columns.colPointers
        rowIdx = columns.rowIndices
        colVal = columns.values
        rebuildRowView()
        refactorPolicy = RefactorPolicy(refactorPolicyConfig)
        // Artificial sides and perturbed costs are scaled values of the retired view.
        artificialBounds.clear()
        costPerturbation.clear()
        invalidateBasisDependentState()
        if (failure != null) throw failure
    }

    private fun restoreScaledView(savedNumerical: LpScalingView, savedMatrix: SimplexMatrixView) {
        val failure = basisLifecycle.retire()
        numerical = savedNumerical.withFallbacks(numerical.metrics.fallbacks)
        columns = savedMatrix.columns
        colPtr = savedMatrix.colPtr
        rowIdx = savedMatrix.rowIdx
        colVal = savedMatrix.colVal
        rowPtr = savedMatrix.rowPtr
        rowCols = savedMatrix.rowCols
        rowVals = savedMatrix.rowVals
        rowMaxAbs = savedMatrix.rowMaxAbs
        maxColNnz = savedMatrix.maxColNnz
        refactorPolicy = RefactorPolicy(refactorPolicyConfig)
        artificialBounds.clear()
        costPerturbation.clear()
        invalidateBasisDependentState()
        if (failure != null) throw failure
    }

    private fun canRetryUnscaled(progress: SolveProgress, allowFallback: Boolean = allowUnscaledFallback): Boolean =
        allowFallback && numerical.applied && numerical.unscaledFallbackSafe &&
            !solveControl.restartsExhausted(progress)

    private fun replaceModel(next: LpModel) {
        dualBoundPresence.adopt(model, next)
        model = next
    }

    private fun invalidateUncertainBasisState() {
        continuationAvailable = false
        stoppedContinuationBasis = null
        basisLifecycle.invalidate()
        invalidateBasisDependentState()
    }

    override val basisLifecycleWork: BasisOperationWork?
        get() = basisLifecycle.operationWork

    private fun trackedHeadingsConsistent(): Boolean {
        if (basisLifecycle.columns.size != m || basisLifecycle.unitRows.size != m) return false
        if (!basisStatusConsistent(model, basicVar, status)) return false
        return basicVar.indices.all { slot ->
            val column = basisLifecycle.columns[slot]
            val unit = basisLifecycle.unitRows[slot]
            (column >= 0) != (unit >= 0) &&
                (if (column >= 0) column else n + unit) == basicVar[slot]
        }
    }

    private fun basisStatusConsistent(source: LpModel, headings: IntArray, seats: Array<VarStatus>): Boolean =
        headings.size == source.m && seats.size == source.numVars && headingsMatchStatuses(headings, seats) &&
            seats.indices.all { column ->
                seats[column].fits(source.hasFiniteLower(column), source.hasFiniteUpper(column)) {
                    source.fixed(column)
                }
            }

    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? =
        withFloatAllowance(allowance) {
            val progress = SolveProgress()
            immediateWork {
                runNumericalSolve(progress) { reset ->
                    solveCore(null, reuse = true, reset = reset, progress = progress)
                }
            }
        }

    override fun <T> withFloatAllowance(allowance: LpFloatAllowance?, solve: () -> T): T {
        check(activeSolve == null) { "LP solve is suspended" }
        val previous = solveControl.floatAllowance
        solveControl.floatAllowance = allowance
        return try {
            solve()
        } finally {
            solveControl.floatAllowance = previous
        }
    }

    override fun takePendingPreparationWork(): Long = pendingNumericalWork.ops.also { pendingNumericalWork.reset() }

    private fun clearSolveOutcome() {
        solvedExactState = null
        optimalBasis = null
        optimalPrimal = null
        infeasibleBasis = null
        infeasibleRow = -1
        infeasibleRay = null
        floatRecession = null
    }

    private fun clearNumericalPublication() {
        clearSolveOutcome()
        basicValueCache.invalidate()
    }

    private fun remainingStop(progress: SolveProgress): LpFloatTermination? = when {
        cancellation() || repairStop == BasisRepairStop.CANCELLED -> LpFloatTermination.CANCELLED
        repairStop == BasisRepairStop.WORK -> LpFloatTermination.WORK
        repairStop == BasisRepairStop.UNKNOWN_WORK -> LpFloatTermination.OTHER
        solveControl.workExhausted() -> LpFloatTermination.WORK
        progress.iterations >= solveControl.maxIterations -> LpFloatTermination.PIVOTS
        else -> null
    }

    private fun repairTermination(): LpFloatTermination = if (cancellation()) {
        LpFloatTermination.CANCELLED
    } else {
        when (repairStop) {
            BasisRepairStop.CANCELLED -> LpFloatTermination.CANCELLED
            BasisRepairStop.WORK -> LpFloatTermination.WORK
            BasisRepairStop.UNKNOWN_WORK, null -> LpFloatTermination.OTHER
        }
    }

    private fun resourcesRemain(progress: SolveProgress): Boolean {
        val stop = remainingStop(progress) ?: return true
        observations.termination = stop
        return false
    }

    private fun stopped(reason: LpFloatTermination, result: FloatLpResult? = null): FloatLpResult? {
        // A stop leaves the seated basis for continuation, which reads it against the real bounds.
        if (artificialBounds.active) {
            artificialBounds.clear()
            repairNonbasicStatuses()
        }
        costPerturbation.clear()
        observations.termination = reason
        return result
    }

    private suspend fun runNumericalSolve(
        progress: SolveProgress,
        block: suspend (reset: Boolean) -> FloatLpResult?,
    ): FloatLpResult? {
        val previous = progressTrace?.takeIf { it.profile }
        val checkpoints = previous?.checkpointNanos ?: 0L
        val started = previous?.let { TimeSource.Monotonic.markNow() }
        try {
            return runChargedSolve(progress, block)
        } finally {
            observations.lastPreparationOps = saturatedAdd(observations.lastPreparationOps,
                takePendingPreparationWork())
            solveControl.chargeWork()
            val trace = progressTrace
            if (started != null && trace != null) {
                val excluded = trace.checkpointNanos - if (trace === previous) checkpoints else 0L
                trace.recordPhase(SimplexProfilePhase.SOLVE,
                    maxOf(0L, started.elapsedNow().inWholeNanoseconds - excluded))
                profileSink?.invoke(lastMetrics, trace)
            }
        }
    }

    @Suppress("TooGenericExceptionCaught")
    private suspend fun runChargedSolve(
        progress: SolveProgress,
        block: suspend (reset: Boolean) -> FloatLpResult?,
    ): FloatLpResult? {
        observations.termination = null
        observations.numericalMetrics = SimplexNumericalMetrics()
        numericalFailure = false
        return try {
            var result = numericalSolve(progress, block, allowUnscaledFallback = allowUnscaledFallback)
            if (result?.optimal != true &&
                (progress.iterations >= solveControl.maxIterations || solveControl.workExhausted() ||
                    solveControl.restartsExhausted(progress))
            ) {
                observations.numericalMetrics.capExits++
            }
            if (rejectedExactBasis?.contentEquals(result?.basis?.basicVars ?: basicVar) == true) {
                clearNumericalPublication()
                basisLifecycle.kept = false
                result = null
                observations.termination = LpFloatTermination.OTHER
            }
            if (result == null && infeasibleRay == null && numericalFailure) {
                basisLifecycle.factorized = false
                basisLifecycle.kept = false
            }
            observations.termination = when {
                result?.optimal == true -> LpFloatTermination.OPTIMAL_CANDIDATE
                observations.termination != null -> observations.termination
                result != null -> LpFloatTermination.OTHER
                infeasibleRay != null -> LpFloatTermination.INFEASIBLE_CANDIDATE
                numericalFailure -> LpFloatTermination.NUMERICAL
                else -> LpFloatTermination.OTHER
            }
            result
        } catch (primary: Throwable) {
            observations.termination = null
            primary.suppressing { close() }
            throw primary
        }
    }

    // A checked basis failure cannot supply a terminal claim or a factorization safe to keep.
    @Suppress("TooGenericExceptionCaught")
    private suspend fun numericalSolve(
        progress: SolveProgress,
        block: suspend (reset: Boolean) -> FloatLpResult?,
        allowUnscaledFallback: Boolean,
        reset: Boolean = true,
    ): FloatLpResult? = try {
        stoppedContinuationBasis = null
        continuationAvailable = true
        numericalFailure = false
        val candidate = block(reset)
        if (candidate == null && canRetryUnscaled(progress, allowUnscaledFallback) &&
            infeasibleRay == null && numericalFailure && resourcesRemain(progress)
        ) {
            val persistent = model.exactState != null
            val savedNumerical = if (persistent) numerical else null
            val savedMatrix = if (persistent) matrixView() else null
            installUnscaledFallback(model)
            progress.dualStallPressure = 0
            progress.dualEpochSteps = 0L
            progress.dualEscalations = 0
            progress.dualNumericalRecoveryTried = false
            progress.primalDegenerate = 0
            val retry = numericalSolve(progress, block, false, reset = false)
            if (savedNumerical != null && savedMatrix != null && retry == null && !basisLifecycle.kept &&
                infeasibleRay == null && floatRecession == null && stoppedContinuationBasis == null
            ) {
                restoreScaledView(savedNumerical, savedMatrix)
            }
            return retry
        }
        val result = if (model.exactState != null && cancellation()) {
            observations.termination = LpFloatTermination.CANCELLED
            solvedExactState = null
            optimalBasis = null
            optimalPrimal = null
            null
        } else {
            candidate
        }
        result.also {
            if (model.exactState != null && it == null && solvedExactState == null) {
                basicValueCache.invalidate()
                val retainStoppedBasis = basisLifecycle.kept && basisLifecycle.factorized &&
                    !numericalFailure &&
                    (observations.termination == LpFloatTermination.WORK ||
                        observations.termination == LpFloatTermination.PIVOTS)
                if (!retainStoppedBasis) basisLifecycle.kept = false
                infeasibleBasis = null
                infeasibleRow = -1
                infeasibleRay = null
                floatRecession = null
            }
        }
    } catch (primary: ArithmeticException) {
        val recoverable = primary is LpScalingArithmeticException || primary is BasisArithmeticException
        if (!recoverable || repairCallbackFailure === primary) closeAndRethrow(primary)
        if (allowUnscaledFallback && numerical.applied && resourcesRemain(progress) &&
            !solveControl.restartsExhausted(progress)
        ) {
            installUnscaledFallback(model)
            numericalSolve(progress, block, false, reset = false)
        } else {
            retireAfterArithmeticFailure(primary)
        }
    } catch (primary: Throwable) {
        closeAndRethrow(primary)
    }

    @Suppress("TooGenericExceptionCaught")
    private fun closeAndRethrow(primary: Throwable): Nothing {
        primary.suppressing { close() }
        throw primary
    }

    @Suppress("TooGenericExceptionCaught")
    private fun retireAfterArithmeticFailure(primary: ArithmeticException): FloatLpResult? {
        observations.termination = LpFloatTermination.NUMERICAL
        val continuation = continuationBasis(model)
        try {
            close()
        } catch (cleanup: Throwable) {
            primary.addSuppressed(cleanup)
            throw primary
        }
        stoppedContinuationBasis = continuation
        continuationAvailable = continuation != null
        clearNumericalPublication()
        return null
    }

    private fun resetSolveState(warmAttempted: Boolean) {
        refactorPolicy.startSolve(m, n)
        factorCopyFailed = false
        progressTrace?.let { progressTrace = SimplexProgressTrace(it.profile) }
        solveStarted = true
        artificialBounds.clear()
        costPerturbation.clear()
        repairStop = null
        repairCallbackFailure = null
        clearSolveOutcome()
        observations.reset(warmAttempted)
        solveControl.resetWork()
        observations.lastPreparationOps = takePendingPreparationWork()
        observations.warmStarted = false
    }

    private sealed interface CoreStepOutcome {
        data class Done(val result: FloatLpResult?) : CoreStepOutcome
        data class Restart(val enforced: BooleanArray?) : CoreStepOutcome
    }

    private suspend fun solveCore(
        warm: Basis?,
        reuse: Boolean,
        enforced: BooleanArray? = null,
        reset: Boolean = true,
        progress: SolveProgress = SolveProgress(),
    ): FloatLpResult? {
        var curWarm = warm
        var curReuse = reuse
        var curEnforced = enforced
        var curReset = reset
        while (true) {
            when (val step = solveCoreStep(curWarm, curReuse, curEnforced, curReset, progress)) {
                is CoreStepOutcome.Done -> return step.result
                is CoreStepOutcome.Restart -> {
                    if (!beginRestart(progress)) return stopped(requireNotNull(observations.termination))
                    val restartBlock = tuning.perturbationMaxRounds + 1
                    if (step.enforced == null && tuning.perturbationMaxRounds > 0 &&
                        progress.restarts >= 2 * restartBlock
                    ) {
                        costPerturbation.clear()
                        return solvePrimalCore(null, reuse = false, reset = false, progress = progress)
                    }
                    curWarm = null
                    val resetCold = step.enforced == null && tuning.perturbationMaxRounds > 0 &&
                        progress.restarts == restartBlock
                    curReuse = !resetCold
                    if (resetCold) basisLifecycle.kept = false
                    curEnforced = step.enforced
                    curReset = false
                }
            }
        }
    }

    private suspend fun solveCoreStep(
        warm: Basis?,
        reuse: Boolean,
        enforced: BooleanArray? = null,
        reset: Boolean = true,
        progress: SolveProgress = SolveProgress(),
    ): CoreStepOutcome {
        // Per-solve state: the infeasibility certificate slots and counters must not leak across a
        // persistent instance's solves.
        if (reset) resetSolveState(reuse || warm != null)
        if (!reset && !resourcesRemain(progress)) return CoreStepOutcome.Done(null)
        if (model.exactState != null &&
            (enforced != null || cancellation() || model.exactState?.conflict != null)
        ) {
            if (cancellation()) observations.termination = LpFloatTermination.CANCELLED
            return CoreStepOutcome.Done(null)
        }
        val hadLive = basisLifecycle.kept && basisLifecycle.factorized
        if (reuse && hadLive && warm == null && enforced == null && reset) {
            tryReuseOptimalBounds()?.let { return CoreStepOutcome.Done(it) }
        }
        basicValueCache.clearOptimal()
        var kept = reuse && hadLive
        basisLifecycle.kept = false
        if (!kept && warm != null && hadLive && warm.basicVars.contentEquals(basicVar) &&
            tryWarmStart(warm)
        ) {
            kept = true
        }
        if (pricing.crashViolatedLogicals && reset && kept && warm == null && enforced == null &&
            !preparedCrashAttempted && model.exactState?.depth == 0 &&
            basicValueCache.model == null &&
            basicVar.indices.all { basicVar[it] == model.slackCol(it) }
        ) {
            preparedCrashAttempted = true
            kept = tryPreparedCrashStart(progress)
            if (!resourcesRemain(progress) || repairStop != null) return CoreStepOutcome.Done(null)
        }
        // A kept factorization implies the basis it factorizes is still seated, so that is the warmest
        // start there is; a warm basis alone still pays for a factorization.
        observations.warmStarted = if (reset) kept else observations.warmStarted || kept
        // A warm basis can be singular; the slack cold start never is.
        var coldDualFeasible = true
        if (!kept) {
            artificialBounds.clear()
            costPerturbation.clear()
            if (warm != null && tryWarmStart(warm)) {
                observations.warmStarted = true
            } else {
                coldDualFeasible = coldStart()
            }
            val initial = refactorize(
                if (observations.warmStarted) LpRefactorReason.WARM_START else LpRefactorReason.INITIAL,
            )
            val factorization = if (initial == SimplexBasisRefactor.FAILED) {
                if (repairStop != null || factorCopyFailed) return CoreStepOutcome.Done(null)
                // The warm basis factorized singular, so the solve runs from the slack start after all.
                coldDualFeasible = coldStart()
                observations.warmStarted = false
                refactorize(LpRefactorReason.SINGULAR_RECOVERY)
            } else {
                initial
            }
            if (factorization == SimplexBasisRefactor.FAILED) return CoreStepOutcome.Done(null)
            coldDualFeasible = coldDualFeasible && factorization == SimplexBasisRefactor.UNCHANGED
        }
        if (enforced != null) {
            // Every unenforced row's slack must be basic before the main loop. A failed reconciliation
            // resets to the all-slack cold start, where the invariant holds trivially.
            when (reconcileUnenforced(enforced)) {
                IterationResult.CONTINUE -> Unit

                IterationResult.RESTART, IterationResult.BASIS_CHANGED -> return CoreStepOutcome.Restart(enforced)

                IterationResult.FAILED -> {
                    if (repairStop != null) return CoreStepOutcome.Done(null)
                    coldDualFeasible = coldStart()
                    val factorization = refactorize(LpRefactorReason.RECONCILE_RECOVERY)
                    if (factorization == SimplexBasisRefactor.FAILED) return CoreStepOutcome.Done(null)
                    coldDualFeasible = coldDualFeasible && factorization == SimplexBasisRefactor.UNCHANGED
                }
            }
        }
        if (model.exactState != null) repairNonbasicStatuses()
        val before = basicValueCache.model?.exactState
        val after = model.exactState
        val objectiveOnly = kept && before != null && after != null && before.sameMatrix(after) &&
            before.boundRevision == after.boundRevision && before.popRevision == after.popRevision &&
            before.rowRevision == after.rowRevision && before.model.objective != after.model.objective
        if (objectiveOnly || (kept && before != null && basicValueCache.primalOnly)) {
            if (before.model.objective != after?.model?.objective) {
                observations.objectiveWarmAttempts++
                observations.objectiveWarmHits++
            }
            return CoreStepOutcome.Done(solvePrimalCore(null, reuse = true, reset = false, progress = progress))
        }
        val sameObjective = before?.model?.objective == after?.model?.objective
        val sameSeats = basicValueCache.status?.contentEquals(status) == true
        var dualRepair = (observations.warmStarted || after != null || !coldDualFeasible || !reset) &&
            (!kept || !sameObjective || !sameSeats || basicValueCache.unpriced) && !dualFeasible()
        if (dualRepair && enforced == null) {
            val pivotsBeforeOpening = observations.pivots
            when (trySingletonStart(kept, progress)) {
                IterationResult.CONTINUE -> Unit
                IterationResult.BASIS_CHANGED, IterationResult.RESTART -> return CoreStepOutcome.Restart(enforced)
                IterationResult.FAILED -> return CoreStepOutcome.Done(null)
            }
            if (observations.pivots > pivotsBeforeOpening) {
                dualRepair = !dualFeasible()
            }
        }
        // A zero objective keeps the real bounds and lets the dual phase prove infeasibility before primal pricing.
        val feasibilityOnly = dualRepair && after == null && enforced == null
        var retainedRepair = false
        if (dualRepair && !feasibilityOnly) {
            // A new objective or matrix can misprice many columns, and the primal continues that pivot path. A bound
            // edit or pop keeps every reduced cost, so only the columns that lost their seat need a flip or a box. A
            // basis that is still primal feasible needs no phase I, and the primal keeps its point.
            val slackStart = !kept && !observations.warmStarted && after != null
            val boundEdit = kept && sameObjective && before != null && after != null && before.sameMatrix(after)
            retainedRepair = boundEdit && !primalFeasible(basicValues(dualBeta))
            if (!(slackStart || retainedRepair) || !installArtificialBounds()) {
                if (kept && before != null && after != null && before.model.objective != after.model.objective) {
                    observations.objectiveWarmAttempts++
                    observations.objectiveWarmRepairs++
                }
                return CoreStepOutcome.Done(solvePrimalCore(null, reuse = true, reset = false, progress = progress))
            }
        }
        ensureDualPricingWeights()
        // Bounds stay fixed for this solve; the leaving scan otherwise reads every basic column from the
        // exact model on every iteration. Artificial sides count as finite until they are dropped.
        val finite = if (m > 0 && model.exactState != null) dualBoundPresence.capture(model, artificialBounds) else null
        val beta = dualBeta
        // Cached basic values were seated on the real bounds, which an artificial seat does not match.
        val useCached = kept && model.exactState != null && !artificialBounds.active && basicValueCache.restore(
            model, numerical, status, beta, workspace, work, colPtr,
            accumulate = { rhs, delta, column -> sparseAxpy(rhs, delta, column) },
            solve = { rhs, change -> ftranDense(rhs, change, rhsVec, boundUpdateFtran = true) },
        )
        return when (dualPhase.run(
            model, numerical, enforced, progress, finite?.lower, finite?.upper, finite?.fixed,
            rowPtr, rowCols, rowVals, rowMaxAbs, maxColNnz, useCached,
            zeroObjective = feasibilityOnly || objectiveCostColumn() == NO_OBJECTIVE_COST,
            feasibilityOnly = feasibilityOnly,
        )) {
            DualPhaseResult.OPTIMAL -> {
                val perturbed = costPerturbation.active
                if (perturbed) costPerturbation.clear()
                when {
                    feasibilityOnly -> {
                        pauseNumerical(progress.iterations)
                        CoreStepOutcome.Done(solvePrimalCore(null, reuse = true, reset = false, progress = progress))
                    }
                    perturbed || progress.dualCarriedPricingUsed || dualPhase.dualFeasibilityUncertain ->
                        finishCarriedDual(
                            beta, progress, enforced,
                            allowStoppedBound = !perturbed && !dualPhase.dualFeasibilityUncertain,
                        )
                    else -> finishOptimal(beta, progress, enforced)
                }
            }
            DualPhaseResult.RESTART -> {
                costPerturbation.clear()
                CoreStepOutcome.Restart(enforced)
            }
            DualPhaseResult.PRIMAL_HANDOFF -> {
                costPerturbation.clear()
                CoreStepOutcome.Done(handArtificialBasisToPrimal(progress, retainedRepair))
            }
            DualPhaseResult.STALLED_PRIMAL_HANDOFF -> {
                costPerturbation.clear()
                CoreStepOutcome.Done(solvePrimalCore(null, reuse = false, reset = false, progress = progress))
            }
            DualPhaseResult.NUMERICAL_FAILURE -> {
                costPerturbation.clear()
                numericalFailure = true
                CoreStepOutcome.Done(null)
            }
            DualPhaseResult.FAILED -> {
                costPerturbation.clear()
                CoreStepOutcome.Done(null)
            }
            DualPhaseResult.INFEASIBLE -> {
                val unpriced = costPerturbation.active
                costPerturbation.clear()
                infeasibleBasis = captureBasis(captureEligible = basisCaptureEligible)
                infeasibleRow = dualPhase.infeasibleRow
                infeasibleRay = DoubleArray(m) { numerical.sourceRayDual(it, pivotEtaVec[it]) }
                basisLifecycle.kept = !feasibilityOnly
                basicValueCache.retain(model, numerical, status, beta, unpriced = unpriced)
                solvedExactState = model.exactState
                CoreStepOutcome.Done(stopped(LpFloatTermination.INFEASIBLE_CANDIDATE))
            }
            DualPhaseResult.STOPPED -> {
                val reason = checkNotNull(dualPhase.termination)
                val bounded = if (!feasibilityOnly && dualPhase.publishStoppedBound &&
                    !dualPhase.dualFeasibilityUncertain
                ) {
                    boundOnly(beta, refresh = !dualPhase.betaCurrent)
                } else {
                    null
                }
                val canRetainBasis = !feasibilityOnly && basisLifecycle.factorized &&
                    (reason == LpFloatTermination.PIVOTS || reason == LpFloatTermination.WORK)
                val keepValues = canRetainBasis && bounded != null
                CoreStepOutcome.Done(
                    stopped(reason, bounded).also {
                        if (keepValues) {
                            basisLifecycle.kept = true
                            basicValueCache.retain(
                                model,
                                numerical,
                                status,
                                beta,
                                unpriced = progress.dualCarriedPricingUsed,
                            )
                        } else if (canRetainBasis) {
                            basisLifecycle.kept = true
                            basicValueCache.invalidate()
                        }
                    },
                )
            }
        }
    }

    private fun tryPreparedCrashStart(progress: SolveProgress): Boolean {
        if (!resourcesRemain(progress)) return true
        val before = work.ops
        val ceiling = solveControl.effectiveWorkLimit
        val offered = if (ceiling <= 0L) 100_000L else minOf(100_000L, (ceiling - before) / 8L)
        // The adjusted RHS visits all statuses, but only structural columns can be nonbasic.
        val scanWork = 2L * (m + colPtr[n].toLong()) + numVars
        if (scanWork >= offered) return true
        adjustedRhs(basicRhs)
        work.add(m.toLong() + numVars)
        var violations = 0
        val violatedRows = BooleanArray(m) { row ->
            val logical = model.slackCol(row)
            val value = basicRhs[row]
            val below = model.hasFiniteLower(logical) && value < numerical.lowerD(logical) - feasibilityTolerance
            val violated = below ||
                (model.hasFiniteUpper(logical) && value > numerical.upperD(logical) + feasibilityTolerance)
            if (violated) violations++
            violated
        }
        // A sparse leaving set already lets the dual phase price carried values without scanning the basis.
        if (violations == 0 || DualLeavingPricing.admitsIndex(m, violations, tuning.minIndexedLeavingRows)) return true
        val openingAllowance = offered - (work.ops - before)
        val forward = forwardFeasibilityCrashBasis(
            numerical, status, basicRhs, feasibilityTolerance, cancellation, openingAllowance,
            tuning.minCrashPivotRatio, numericalMode, ::sparseAxpy,
        )
        work.add(forward.metrics.workOps)
        val basis = forward.basis ?: run {
            if (forward.metrics.candidates == 0) return true
            val remaining = offered - (work.ops - before)
            if (remaining <= 0L || !resourcesRemain(progress)) return true
            val ordinary = triangularCrashBasis(
                model, cancellation, remaining, violatedRows, tuning.minCrashPivotRatio, numericalMode,
            )
            work.add(ordinary.metrics.workOps)
            ordinary.basis ?: return true
        }
        if (!resourcesRemain(progress)) return true
        val captureEligible = basisCaptureEligible
        if (!tryWarmStart(basis)) {
            basisCaptureEligible = captureEligible
            return true
        }
        if (refactorize(LpRefactorReason.WARM_START) != SimplexBasisRefactor.FAILED) return true
        basisCaptureEligible = captureEligible
        return false
    }

    @Suppress("ReturnCount")
    private suspend fun finishCarriedDual(
        beta: DoubleArray,
        progress: SolveProgress,
        enforced: BooleanArray?,
        allowStoppedBound: Boolean = true,
    ): CoreStepOutcome {
        fun stoppedBound(reason: LpFloatTermination, duals: DoubleArray? = null): CoreStepOutcome =
            CoreStepOutcome.Done(
                stopped(
                    reason,
                    if (allowStoppedBound && (reason == LpFloatTermination.WORK || model.exactState == null)) {
                        boundOnly(beta, checkedDuals = duals)
                    } else {
                        null
                    },
                ),
            )
        terminalPricingStop()?.let { return stoppedBound(it) }
        val y = duals()
        terminalPricingStop()?.let { return stoppedBound(it, y) }
        when (refactorAtQualitySafePoint()) {
            null -> Unit
            SimplexBasisRefactor.UNCHANGED, SimplexBasisRefactor.BASIS_CHANGED -> {
                progress.dualIterations--
                pauseNumerical(progress.iterations)
                return CoreStepOutcome.Restart(null)
            }
            SimplexBasisRefactor.FAILED -> return CoreStepOutcome.Done(null)
        }
        val products = columnProducts(y)
        var start = 0
        while (start < numVars) {
            val end = start + minOf(256, numVars - start)
            work.add(end - start)
            val feasible = checkDualFeasibility(products, start, end, terminalPricing = true)
            terminalPricingStop()?.let { return stoppedBound(it, y) }
            if (!feasible) {
                pauseNumerical(progress.iterations)
                return CoreStepOutcome.Done(solvePrimalCore(null, reuse = true, reset = false, progress = progress))
            }
            start = end
        }
        return finishOptimal(beta, progress, enforced, y)
    }

    @Suppress("ReturnCount")
    private suspend fun finishOptimal(
        beta: DoubleArray,
        progress: SolveProgress,
        enforced: BooleanArray?,
        checkedDuals: DoubleArray? = null,
    ): CoreStepOutcome {
        val result = optimal(beta, checkedDuals)
        if ((model.exactState == null || numericalMode) && !unscaledSlackDualFeasible(result.duals)) {
            clearNumericalPublication()
            basisLifecycle.kept = false
            numericalFailure = true
            return CoreStepOutcome.Done(null)
        }
        val updates = solver().updateCount
        val depth = model.exactState?.depth ?: 0
        val residualChecked = !deferUnscaledSourceDiagnostics || (numerical.applied && depth == 0)
        val minUpdates = if (depth == 0) 1 else tuning.optimalResidualCheckMinUpdates
        if (updates < minUpdates || progress.optimalResidualRecoveryTried) {
            if (updates < minUpdates) retainOptimalResult(result, enforced, residualsChecked = false)
            return CoreStepOutcome.Done(result)
        }
        if (!residualChecked) recordSourceResiduals(beta, result.duals)
        val useScaledResiduals = numerical.applied && numericalMode
        val primalResidual = if (useScaledResiduals) {
            observations.scaledPrimalResidual
        } else {
            observations.sourcePrimalResidual
        }
        val boundViolation = if (useScaledResiduals) {
            observations.scaledBoundViolation
        } else {
            observations.sourceBoundViolation
        }
        val primalBad = !observations.sourcePrimalResidual.isFinite() || !primalResidual.isFinite() ||
            primalResidual > feasibilityTolerance
        val boundBad = !observations.sourceBoundViolation.isFinite() || !boundViolation.isFinite() ||
            boundViolation > feasibilityTolerance
        if (!primalBad && !boundBad) {
            retainOptimalResult(result, enforced, residualsChecked = true)
            return CoreStepOutcome.Done(result)
        }
        if (cancellation() || solveControl.workExhausted() ||
            !resourcesRemain(progress) || solveControl.restartsExhausted(progress)
        ) {
            return CoreStepOutcome.Done(result)
        }
        progress.optimalResidualRecoveryTried = true
        basicValueCache.invalidate()
        clearNumericalPublication()
        pauseNumerical(progress.iterations)
        return when (refactorize(LpRefactorReason.NUMERICAL_RECOVERY)) {
            SimplexBasisRefactor.UNCHANGED, SimplexBasisRefactor.BASIS_CHANGED -> CoreStepOutcome.Restart(enforced)
            SimplexBasisRefactor.FAILED -> CoreStepOutcome.Done(null)
        }
    }

    private fun retainOptimalResult(
        result: FloatLpResult,
        enforced: BooleanArray?,
        residualsChecked: Boolean,
    ) {
        if (enforced != null || model.exactState == null || artificialBounds.active || costPerturbation.active ||
            !result.optimal || trackDegeneracy || progressTrace != null
        ) {
            return
        }
        basicValueCache.retainOptimal(
            result,
            basicVar,
            numVars,
            observations.sourcePrimalResidual,
            observations.sourceBoundViolation,
            observations.sourceBasicDualResidual,
            residualsChecked,
        )
    }

    // Skips full status/basic-value/row scans and unscaled residual recomputation on zero-pivot bound edits when
    // every changed basic column stays within its scaled and unscaled bounds and no changed nonbasic seat moves.
    @Suppress("ReturnCount")
    private fun tryReuseOptimalBounds(): FloatLpResult? {
        if (artificialBounds.active || costPerturbation.active || trackDegeneracy || progressTrace != null) return null
        val cached = basicValueCache.optimalResult ?: return null
        val prevModel = basicValueCache.model ?: return null
        val prevNumerical = basicValueCache.numerical ?: return null
        val prevState = prevModel.exactState ?: return null
        val nextState = model.exactState ?: return null
        val beta = basicValueCache.values ?: return null
        val slots = basicValueCache.basicSlot ?: return null
        if (basicValueCache.primalOnly || basicValueCache.unpriced ||
            prevNumerical.version != numerical.version ||
            prevNumerical.costExponent != numerical.costExponent ||
            prevState.matrixRevision != nextState.matrixRevision ||
            prevState.objectiveRevision != nextState.objectiveRevision ||
            prevState.baseModel !== nextState.baseModel ||
            nextState.conflict != null ||
            cancellation() ||
            solveControl.workExhausted()
        ) {
            return null
        }
        val updates = solver().updateCount
        val residualChecked = !deferUnscaledSourceDiagnostics || numerical.applied
        val minUpdates = if (nextState.depth == 0) 1 else tuning.optimalResidualCheckMinUpdates
        if (updates >= minUpdates && !basicValueCache.residualsChecked) return null
        val checkUnscaled = residualChecked || updates >= minUpdates
        var checkedColumns = 0L
        var maxChangedViolation = 0.0
        val unchanged = nextState.checkChangedBounds(prevState) { col ->
            checkedColumns++
            if (status[col] == VarStatus.BASIC) {
                val violation = changedBasicViolation(col, slots, beta, checkUnscaled)
                if (violation < 0.0) false else {
                    if (violation > maxChangedViolation) maxChangedViolation = violation
                    true
                }
            } else {
                changedNonbasicKeepsSeat(col, prevModel, prevNumerical)
            }
        }
        work.add(checkedColumns + 1L)
        if (unchanged != true) return null
        basisLifecycle.kept = true
        solvedExactState = nextState
        optimalBasis = cached.basis
        optimalPrimal = cached.primal
        observations.warmStarted = true
        observations.termination = LpFloatTermination.OPTIMAL_CANDIDATE
        observations.sourcePrimalResidual = basicValueCache.sourcePrimalResidual
        observations.sourceBoundViolation = maxOf(basicValueCache.sourceBoundViolation, maxChangedViolation)
        observations.sourceBasicDualResidual = basicValueCache.sourceBasicDualResidual
        val reused = FloatLpResult(
            cached.basis,
            cached.objective,
            cached.duals,
            cached.primal,
            pivots = 0,
            luMaxFill = 0.0,
            luMaxDensity = 0.0,
            luMaxDim = 0,
            warmStarted = true,
            refactorizations = 0,
            optimal = true,
            exactState = nextState,
        )
        basicValueCache.advanceOptimal(model, numerical, reused, observations.sourceBoundViolation)
        return reused
    }

    // Returns the unscaled violation (>= 0) if the basic column still satisfies its bounds, or -1.0 if violated.
    @Suppress("ReturnCount")
    private fun changedBasicViolation(col: Int, slots: IntArray, beta: DoubleArray, checkUnscaled: Boolean): Double {
        val slot = slots[col]
        if (slot !in 0 until m || basicVar[slot] != col) return -1.0
        val scaledValue = beta[slot]
        if (!scaledValue.isFinite()) return -1.0
        if ((finiteLowerAt(col) && scaledValue < lowerAt(col) - feasibilityTolerance) ||
            (finiteUpperAt(col) && scaledValue > upperAt(col) + feasibilityTolerance)
        ) {
            return -1.0
        }
        if (!checkUnscaled) return 0.0
        val sourceValue = numerical.sourceCoordinate(col, scaledValue)
        if (!sourceValue.isFinite()) return -1.0
        var violation = 0.0
        if (model.hasFiniteLower(col)) violation = maxOf(violation, model.lowerD(col) - sourceValue)
        if (model.hasFiniteUpper(col)) violation = maxOf(violation, sourceValue - model.upperD(col))
        val effective = effectiveColumnViolation(col, violation)
        return if (!effective.isFinite() || effective > feasibilityTolerance) -1.0 else violation
    }

    @Suppress("ReturnCount", "CyclomaticComplexMethod")
    private fun changedNonbasicKeepsSeat(col: Int, prevModel: LpModel, prevNumerical: LpScalingView): Boolean {
        if (model.fixed(col) != prevModel.fixed(col)) return false
        return when (status[col]) {
            VarStatus.AT_LOWER, VarStatus.FIXED -> {
                if (!finiteLowerAt(col) ||
                    numerical.lowerD(col) != prevNumerical.lowerD(col) ||
                    model.lowerD(col) != prevModel.lowerD(col)
                ) return false
                if (status[col] == VarStatus.FIXED &&
                    (!finiteUpperAt(col) ||
                        numerical.upperD(col) != prevNumerical.upperD(col) ||
                        model.upperD(col) != prevModel.upperD(col))
                ) return false
                if (finiteUpperAt(col) && lowerAt(col) > upperAt(col) + feasibilityTolerance) return false
                if (model.hasFiniteUpper(col) && model.lowerD(col) > model.upperD(col) + feasibilityTolerance) {
                    return false
                }
                !(numericalMode && col >= n && !model.hasFiniteUpper(col) && prevModel.hasFiniteUpper(col))
            }
            VarStatus.AT_UPPER -> {
                if (!finiteUpperAt(col) ||
                    numerical.upperD(col) != prevNumerical.upperD(col) ||
                    model.upperD(col) != prevModel.upperD(col)
                ) return false
                if (finiteLowerAt(col) && lowerAt(col) > upperAt(col) + feasibilityTolerance) return false
                if (model.hasFiniteLower(col) && model.lowerD(col) > model.upperD(col) + feasibilityTolerance) {
                    return false
                }
                !(numericalMode && col >= n && !model.hasFiniteLower(col) && prevModel.hasFiniteLower(col))
            }
            VarStatus.FREE, VarStatus.BASIC -> false
        }
    }

    private suspend fun terminalPricingStop(): LpFloatTermination? {
        pauseNumerical()
        return when {
            cancellation() -> LpFloatTermination.CANCELLED
            pricingResourceStopped() -> LpFloatTermination.WORK
            else -> null
        }
    }

    private fun beginRestart(progress: SolveProgress): Boolean {
        if (!resourcesRemain(progress)) return false
        if (solveControl.restartsExhausted(progress)) {
            observations.termination = LpFloatTermination.NUMERICAL
            return false
        }
        progress.restarts++
        basisLifecycle.kept = true
        return true
    }

    private fun pivotalRowResidualAcceptable(row: Int): Boolean {
        val solver = solver()
        if (solver.updateCount == 0) return true
        val rhs = qualityRhs.also {
            it.fill(0.0)
            it[row] = 1.0
        }
        val quality = try {
            solver.solveQuality(rhs, pivotEtaVec, transpose = true)
        } catch (_: ArithmeticException) {
            BasisSolveQuality(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
        }
        qualitySampleDue = false
        return refactorPolicy.checkPivotalRowResidual(quality, solver.updateCount)
    }

    private fun refactorAtQualitySafePoint(): SimplexBasisRefactor? {
        val current = solver()
        val trigger = refactorPolicy.chooseAtSafePoint(
            current.updateCount,
            current.nnz,
            quality = pendingSolveQuality.also { pendingSolveQuality = null },
        ) ?: return null
        lastSafePointTrigger = trigger
        return refactorize(trigger.refactorReason())
    }

    // The trigger of the latest safe-point refactor: a routine cost trigger that leaves the basis unchanged needs no
    // recovery, while a residual one spends the shared restart budget.
    private var lastSafePointTrigger: EngineRefactorTrigger? = null

    private val routineRefactor: Boolean
        get() = when (lastSafePointTrigger) {
            EngineRefactorTrigger.HARD_UPDATE_CAP,
            EngineRefactorTrigger.FILL_GROWTH,
            EngineRefactorTrigger.SOLVE_WORK_GROWTH,
            EngineRefactorTrigger.SYNTHETIC_WORK,
            -> true

            else -> false
        }

    // b − Σ_{j nonbasic at upper} A_j·u_j.
    private fun adjustedRhs(out: DoubleArray) {
        work.add(m)
        for (i in 0 until m) out[i] = numerical.rhsD(i)
        for (j in 0 until numVars) {
            if (status[j] == VarStatus.BASIC) continue
            val u = currentSeat(status[j], j)
            if (u == 0.0) continue
            work.add(2 * (colPtr[j + 1] - colPtr[j]))
            sparseAxpy(out, -u, j)
        }
    }

    // Reads an artificial side where one is installed.
    private fun currentSeat(side: VarStatus, column: Int): Double = artificialBounds.seat(numerical, side, column)

    private fun defaultStatus(column: Int, columnCost: Double = cost(column)): VarStatus = when {
        model.exactState != null && model.fixed(column) -> VarStatus.FIXED

        model.hasFiniteLower(column) && (columnCost >= 0.0 || !model.hasFiniteUpper(column)) -> VarStatus.AT_LOWER

        model.hasFiniteUpper(column) -> VarStatus.AT_UPPER

        else -> VarStatus.FREE
    }

    private fun repairNonbasicStatuses() {
        for (j in 0 until numVars) {
            if (status[j] == VarStatus.BASIC) continue
            status[j] = when {
                model.fixed(j) -> VarStatus.FIXED
                status[j] == VarStatus.AT_LOWER && finiteLowerAt(j) -> VarStatus.AT_LOWER
                status[j] == VarStatus.AT_UPPER && finiteUpperAt(j) -> VarStatus.AT_UPPER
                else -> defaultStatus(j)
            }
        }
    }

    private fun dualFeasible(): Boolean =
        checkDualFeasibility(columnProducts(duals()), 0, numVars, terminalPricing = false)

    private fun checkDualFeasibility(products: DoubleArray, start: Int, end: Int, terminalPricing: Boolean): Boolean {
        for (j in start until end) {
            if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
            chargeColumn(j)
            val reduced = cost(j) - products[j]
            if (terminalPricing) observations.dualTerminalColumnEntries += columnNnz(j)
            if (!reduced.isFinite() || !status[j].allowsReducedCost(reduced, tolerance)) {
                dualFailureColumn = j
                return false
            }
        }
        return true
    }

    private var dualFailureColumn = -1

    @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
    private fun trySingletonStart(kept: Boolean, progress: SolveProgress): IterationResult {
        val eligibleBasis = if (model.exactState != null) kept else !kept && !observations.warmStarted
        if (!singletonStart || !eligibleBasis || basicValueCache.model != null || progress.iterations != 0L) {
            return IterationResult.CONTINUE
        }
        val first = dualFailureColumn
        if (first !in 0 until n || status[first] != VarStatus.FREE) return IterationResult.CONTINUE
        for (i in 0 until m) {
            work.add(1)
            if (basicVar[i] != n + i) return IterationResult.CONTINUE
        }
        // Each seated free column has one nonzero in the remaining logical rows and zeros below it, so the
        // structural block stays upper-triangular and nonsingular across chained equality definitions.
        while (true) {
            val q = dualFailureColumn
            if (q !in 0 until n || status[q] != VarStatus.FREE) return IterationResult.CONTINUE
            var row = -1
            var pivotVal = 0.0
            for (entry in colPtr[q] until colPtr[q + 1]) {
                work.add(1)
                val value = colVal[entry]
                if (value == 0.0) continue
                val candidate = rowIdx[entry]
                if (basicVar[candidate] == n + candidate) {
                    if (row != -1) return IterationResult.CONTINUE
                    row = candidate
                    pivotVal = value
                }
            }
            if (row == -1) return IterationResult.CONTINUE
            val leaving = n + row
            if (!model.fixed(leaving) || !pivotVal.isFinite() || abs(pivotVal) < tolerance) {
                return IterationResult.CONTINUE
            }
            if (!resourcesRemain(progress)) return IterationResult.FAILED
            spike(q)
            if (!resourcesRemain(progress)) return IterationResult.FAILED
            if (abs(spikeVec[row]) < tolerance) return IterationResult.CONTINUE
            status[leaving] = model.sideStatus(leaving, upper = false)
            basicVar[row] = q
            status[q] = VarStatus.BASIC
            pricingState.invalidateWeights()
            observations.pivots++
            progress.dualIterations++
            observations.numericalMetrics.singletonStarts++
            when (foldPivot(row, q, leaving, withPivotEta = false)) {
                PivotFold.UPDATED, PivotFold.REBUILT, PivotFold.RESIDUAL_REBUILT -> Unit
                PivotFold.BASIS_CHANGED -> return IterationResult.BASIS_CHANGED
                PivotFold.FAILED -> return IterationResult.FAILED
            }
            val products = columnProducts(duals())
            for (j in 0 until numVars) {
                if (j % SIMPLEX_CANCEL_POLL == 0 && !resourcesRemain(progress)) return IterationResult.FAILED
                work.add(1)
                if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
                chargeColumn(j)
                val reduced = cost(j) - products[j]
                when {
                    reduced > tolerance && model.hasFiniteLower(j) -> status[j] = VarStatus.AT_LOWER
                    reduced < -tolerance && model.hasFiniteUpper(j) -> status[j] = VarStatus.AT_UPPER
                }
            }
            if (checkDualFeasibility(products, 0, numVars, terminalPricing = false)) {
                return IterationResult.CONTINUE
            }
        }
    }

    private fun finiteLowerAt(column: Int): Boolean = artificialBounds.finiteLowerAt(model, column)
    private fun finiteUpperAt(column: Int): Boolean = artificialBounds.finiteUpperAt(model, column)
    private fun lowerAt(column: Int): Double = artificialBounds.lowerAt(numerical, column)
    private fun upperAt(column: Int): Double = artificialBounds.upperAt(numerical, column)

    private fun installArtificialBounds(): Boolean =
        artificialBounds.install(model, numerical, primalOperations, tolerance) {
            if (dualFeasible()) {
                true
            } else {
                artificialBounds.clear()
                repairNonbasicStatuses()
                false
            }
        }

    // The primal would only reseat the artificial seats of a slack start arbitrarily, so it restarts there. A retained
    // basis has few such seats, and its pivots stay useful.
    private suspend fun handArtificialBasisToPrimal(progress: SolveProgress, retained: Boolean): FloatLpResult? {
        observations.numericalMetrics.artificialHandoffs++
        artificialBounds.clear()
        if (!retained) {
            coldStart()
            if (refactorize(LpRefactorReason.PRIMAL) == SimplexBasisRefactor.FAILED) return null
        }
        return solvePrimalCore(null, reuse = true, reset = false, progress = progress)
    }

    // Evicting another unenforced slack re-queues it, bounded by a 2m guard; a singular spike or exhausted guard fails
    // and the caller cold-starts. Only called with an all-zero objective, so arbitrary evicted statuses keep the
    // basis dual-feasible.
    private fun reconcileUnenforced(enforced: BooleanArray): IterationResult {
        val alphaBuf = alphaValues
        var guard = 0
        var i = 0
        val requeued = reconcileQueue
        requeued.clear()
        var queuePosition = 0
        while (true) {
            val row = when {
                i < m -> i++
                queuePosition < requeued.size -> requeued[queuePosition++]
                else -> return IterationResult.CONTINUE
            }
            val sc = n + row
            if (enforced[row] || status[sc] == VarStatus.BASIC) continue
            if (guard++ > 2 * m) return IterationResult.FAILED
            val alpha = spikeDense(sc, alphaBuf)
            // Pivot the slack in where its spike is largest, preferring not to evict another
            // unenforced slack (which would only re-queue it).
            var r = -1
            var best = tolerance
            var rAny = -1
            var bestAny = tolerance
            for (t in 0 until m) {
                val mag = abs(alpha[t])
                if (mag > bestAny) {
                    bestAny = mag
                    rAny = t
                }
                val v = basicVar[t]
                if (!(v >= n && !enforced[v - n]) && mag > best) {
                    best = mag
                    r = t
                }
            }
            if (r == -1) r = rAny
            if (r == -1) {
                observations.smallPivotBails++
                numericalFailure = true
                return IterationResult.FAILED // singular spike: no pivotable row
            }
            val evicted = basicVar[r]
            if (evicted >= n && !enforced[evicted - n]) requeued.add(evicted - n)
            status[evicted] = VarStatus.AT_LOWER
            basicVar[r] = sc
            status[sc] = VarStatus.BASIC
            pricingState.invalidateWeights()
            observations.pivots++
            // No pivotal row here: this is a designated primal-style pivot, so the solver computes the
            // transposed solve itself if its update needs one.
            when (foldPivot(r, sc, evicted, withPivotEta = false)) {
                PivotFold.UPDATED, PivotFold.REBUILT, PivotFold.RESIDUAL_REBUILT -> Unit
                PivotFold.BASIS_CHANGED -> return IterationResult.BASIS_CHANGED
                PivotFold.FAILED -> return IterationResult.FAILED
            }
        }
    }

    private fun probeTheorySupport(candidate: Int, leavingRow: Int, enforced: BooleanArray?): TheoryProbe {
        observations.lastTheoryPricingSamples++
        val solveCharge = nnzB.toLong() + (basisLifecycle.current?.updateCount ?: 0).toLong() * m
        addTheoryPricingWork(solveCharge)
        observations.lastTheoryPricingEstimatedFtranWorkOps += solveCharge
        observations.lastTheoryPricingWorkOps += columnNnz(candidate).toLong()
        scatterColumn(candidate, pricingSpikeVec)
        if (pricingResourceStopped()) return TheoryProbe.ResourceStopped
        val solver = solver()
        val before = operationWork(solver)
        var failed = false
        try {
            profiled(SimplexProfilePhase.FTRAN) { solver.ftran(pricingSpikeVec, ftranDensity) }
        } catch (_: ArithmeticException) {
            failed = true
        } finally {
            refactorPolicy.recordBasisSolve(operationDelta(before, operationWork(solver)) { it.ftran })
        }
        if (pricingResourceStopped()) return TheoryProbe.ResourceStopped
        if (failed) return TheoryProbe.ArithmeticDeclined
        observations.lastTheoryPricingSuccessfulSamples++
        var support = 0
        pricingSpikeVec.forEachStored { row, value ->
            addTheoryPricingWork(1L)
            if (row != leavingRow && abs(value) >= theorySupportTolerance(tolerance) &&
                basicVariableIsNonFree(row, enforced)
            ) {
                support++
            }
        }
        return if (pricingResourceStopped()) TheoryProbe.ResourceStopped else TheoryProbe.Success(support)
    }

    private fun basicVariableIsNonFree(row: Int, enforced: BooleanArray?): Boolean {
        val variable = basicVar[row]
        if (enforced != null && variable >= n && !enforced[variable - n]) return false
        return model.hasFiniteLower(variable) || model.hasFiniteUpper(variable)
    }

    private fun addTheoryPricingWork(amount: Long) {
        work.add(amount)
        observations.lastTheoryPricingWorkOps += amount
    }

    private fun pricingResourceStopped(): Boolean = solveControl.pricingResourceStopped()

    private fun optimal(beta: DoubleArray, checkedDuals: DoubleArray? = null): FloatLpResult = profiled(
        SimplexProfilePhase.OUTPUT,
    ) {
        basisLifecycle.kept = true
        solvedExactState = model.exactState
        basicValueCache.retain(model, numerical, status, beta)
        val obj = objectiveAt(beta)
        val primal = sourcePrimalPoint(beta)
        val basis = captureBasis(captureEligible = basisCaptureEligible)
        optimalBasis = basis
        optimalPrimal = primal
        val exactState = model.exactState
        val reuseDuals = checkedDuals == null && !costPerturbation.active && dualValuesCached &&
            exactState != null && cachedDualObjective === exactState.model.objective &&
            cachedDualScaleVersion == numerical.version && cachedDualCostExponent == numerical.costExponent &&
            observations.pivots == 0 && observations.refactorizations == 0
        val scaledDuals = checkedDuals ?: if (reuseDuals) dualValues else duals()
        if (!costPerturbation.active && exactState != null && scaledDuals === dualValues) {
            dualValuesCached = true
            cachedDualObjective = exactState.model.objective
            cachedDualScaleVersion = numerical.version
            cachedDualCostExponent = numerical.costExponent
        } else {
            invalidateDualCache()
        }
        recordDegeneracy(scaledDuals)
        val y = DoubleArray(m) { numerical.sourceDual(it, scaledDuals[it]) }
        val depth = model.exactState?.depth ?: 0
        if (!deferUnscaledSourceDiagnostics || (numerical.applied && depth == 0)) {
            recordSourceResiduals(beta, y)
        } else if (numerical.applied) {
            if (!obj.isFinite()) throw LpScalingArithmeticException()
            for (v in primal) if (!v.isFinite()) throw LpScalingArithmeticException()
            for (v in y) if (!v.isFinite()) throw LpScalingArithmeticException()
        }
        return@profiled floatResult(basis, obj, y, primal, optimal = true)
    }

    private fun floatResult(
        basis: Basis,
        objective: Double,
        duals: DoubleArray,
        primal: DoubleArray,
        optimal: Boolean,
    ): FloatLpResult = FloatLpResult(
        basis,
        model.objectiveD(objective),
        duals.copyOf(),
        primal,
        observations.pivots,
        observations.maxLuFill,
        observations.maxLuDensity,
        luMaxDim = observations.maxLuDim,
        warmStarted = observations.warmStarted,
        refactorizations = observations.refactorizations,
        optimal = optimal,
        exactState = model.exactState,
    )

    private fun objectiveAt(beta: DoubleArray): Double {
        // The shifted model's constant includes the objective contribution from its origins.
        var scaledSum = 0.0
        for (j in 0 until numVars) {
            val c = cost(j)
            if (c != 0.0 && status[j] != VarStatus.BASIC) scaledSum += c * numerical.seat(status[j], j)
        }
        for (i in 0 until m) {
            val c = cost(basicVar[i])
            if (c != 0.0) scaledSum += c * beta[i]
        }
        return model.objConstantD + numerical.sourceObjective(scaledSum)
    }

    private fun sourcePrimalPoint(beta: DoubleArray): DoubleArray {
        val primal = DoubleArray(n)
        for (j in 0 until n) {
            primal[j] = model.loShiftD(j) + numerical.sourceCoordinate(j, numerical.seat(status[j], j))
        }
        for (i in 0 until m) {
            val v = basicVar[i]
            if (v < n) primal[v] = model.loShiftD(v) + numerical.sourceCoordinate(v, beta[i])
        }
        return primal
    }

    private fun recordSourceResiduals(beta: DoubleArray, sourceDuals: DoubleArray) {
        val started = TimeSource.Monotonic.markNow()
        try {
            computeSourceResiduals(beta, sourceDuals)
        } finally {
            observations.sourceResidualCalls++
            if (numerical.applied) observations.sourceResidualScaledCalls++
            observations.sourceResidualNanos += started.elapsedNow().inWholeNanoseconds
            progressTrace?.let {
                it.sourcePrimalResidual = observations.sourcePrimalResidual
                it.sourceBoundViolation = observations.sourceBoundViolation
                it.sourceBasicDualResidual = observations.sourceBasicDualResidual
            }
        }
    }

    private fun computeSourceResiduals(beta: DoubleArray, sourceDuals: DoubleArray) {
        val values = DoubleArray(numVars)
        for (j in 0 until numVars) {
            if (status[j] != VarStatus.BASIC) {
                values[j] = numerical.sourceCoordinate(j, numerical.seat(status[j], j))
            }
        }
        for (i in 0 until m) values[basicVar[i]] = numerical.sourceCoordinate(basicVar[i], beta[i])

        val residual = DoubleArray(m) { -model.rhsD(it) }
        for (j in 0 until n) {
            if (values[j] != 0.0) {
                model.forEachInColumnD(j) { row, coefficient -> residual[row] += coefficient * values[j] }
            }
        }
        for (i in 0 until m) residual[i] += values[n + i]
        var maxSourceResidual = 0.0
        var maxScaledResidual = 0.0
        for (i in 0 until m) {
            maxSourceResidual = maxOf(maxSourceResidual, abs(residual[i]))
            maxScaledResidual = maxOf(maxScaledResidual, effectiveRowResidual(i, residual[i]))
        }
        observations.sourcePrimalResidual = maxSourceResidual
        observations.scaledPrimalResidual = maxScaledResidual

        var boundViolation = 0.0
        var scaledBoundViolation = 0.0
        for (j in 0 until numVars) {
            var columnViolation = 0.0
            if (model.hasFiniteLower(j)) columnViolation = maxOf(columnViolation, model.lowerD(j) - values[j])
            if (model.hasFiniteUpper(j)) columnViolation = maxOf(columnViolation, values[j] - model.upperD(j))
            if (columnViolation > 0.0 || !columnViolation.isFinite()) {
                boundViolation = maxOf(boundViolation, columnViolation)
                scaledBoundViolation = maxOf(scaledBoundViolation, effectiveColumnViolation(j, columnViolation))
            }
        }
        observations.sourceBoundViolation = maxOf(0.0, boundViolation)
        observations.scaledBoundViolation = maxOf(0.0, scaledBoundViolation)

        var dualResidual = 0.0
        for (v in basicVar) {
            val dot = if (v < n) {
                var sum = 0.0
                model.forEachInColumnD(v) { row, coefficient -> sum += coefficient * sourceDuals[row] }
                sum
            } else {
                sourceDuals[v - n]
            }
            dualResidual = maxOf(dualResidual, abs(model.costD(v) - dot))
        }
        observations.sourceBasicDualResidual = dualResidual
        if (numerical.applied &&
            (!observations.sourcePrimalResidual.isFinite() ||
                !observations.sourceBoundViolation.isFinite() ||
                !observations.scaledPrimalResidual.isFinite() ||
                !observations.scaledBoundViolation.isFinite() ||
                !dualResidual.isFinite())
        ) {
            throw LpScalingArithmeticException()
        }
    }

    private fun effectiveRowResidual(row: Int, sourceResidual: Double): Double {
        val absResidual = abs(sourceResidual)
        if (!numerical.applied || !numericalMode || !absResidual.isFinite()) return absResidual
        val scaled = abs(numerical.scaleRowResidual(row, sourceResidual))
        return if (scaled < absResidual) scaled else absResidual
    }

    private fun effectiveColumnViolation(column: Int, sourceViolation: Double): Double {
        if (!numerical.applied || !numericalMode || !sourceViolation.isFinite()) return sourceViolation
        val scaled = numerical.scaleColumnResidual(column, sourceViolation)
        return if (scaled < sourceViolation) scaled else sourceViolation
    }

    // Leaves `optimalBasis` and `optimalPrimal` alone, so tableau cut generation declines on its own.
    private fun truncated(
        beta: DoubleArray,
        checkedDuals: DoubleArray? = null,
        refresh: Boolean = false,
    ): FloatLpResult = profiled(SimplexProfilePhase.OUTPUT) {
        if (refresh) dualOperations.basicValues(beta)
        solvedExactState = model.exactState
        val obj = objectiveAt(beta)
        val primal = sourcePrimalPoint(beta)
        val exactState = model.exactState
        val reuseDuals = checkedDuals == null && !costPerturbation.active && dualValuesCached &&
            exactState != null && cachedDualObjective === exactState.model.objective &&
            cachedDualScaleVersion == numerical.version && cachedDualCostExponent == numerical.costExponent &&
            observations.pivots == 0 && observations.refactorizations == 0
        val scaledDuals = checkedDuals ?: if (reuseDuals) dualValues else duals()
        if (!costPerturbation.active && exactState != null && scaledDuals === dualValues) {
            dualValuesCached = true
            cachedDualObjective = exactState.model.objective
            cachedDualScaleVersion = numerical.version
            cachedDualCostExponent = numerical.costExponent
        } else {
            invalidateDualCache()
        }
        recordDegeneracy(scaledDuals)
        val y = DoubleArray(m) { numerical.sourceDual(it, scaledDuals[it]) }
        recordSourceResiduals(beta, y)
        val basis = captureBasis(captureEligible = basisCaptureEligible)
        return@profiled floatResult(basis, obj, y, primal, optimal = false)
    }

    // The power-of-two scaling is linear, so a scaled ray maps to original coordinates as a point's offset does.
    private fun recession(beta: DoubleArray, scaled: DoubleArray): FloatLpRecession {
        val direction = DoubleArray(n) { numerical.sourceCoordinate(it, scaled[it]) }
        val point = FloatLpResult(
            Basis(basicVar.copyOf(), status.copyOf(), captureEligible = false),
            model.objectiveD(objectiveAt(beta)),
            DoubleArray(m),
            sourcePrimalPoint(beta),
            observations.pivots,
            optimal = false,
            exactState = model.exactState,
        )
        return FloatLpRecession(point, direction)
    }

    // A boxed or cost-perturbed iterate bounds only the modified LP, so it is withheld.
    private fun boundOnly(
        beta: DoubleArray,
        checkedDuals: DoubleArray? = null,
        refresh: Boolean = false,
    ): FloatLpResult? = if (artificialBounds.active || costPerturbation.active) {
        null
    } else {
        truncated(beta, checkedDuals, refresh)
    }

    private var optimalBasis: Basis? = null

    private var optimalPrimal: DoubleArray? = null

    private fun probeFactorCopy(): BasisFactorCopy? = if (basisSolverFactory == null && basisLifecycle.factorized) {
        basisLifecycle.current?.factorCopy?.takeIf { it.dimension == m }
    } else null

    override fun numericalDirectionalBounds(
        point: LpModel, column: Int, split: Long, allowance: Long, minimumGain: Double?,
        token: ExecutionControl, directions: LpProbeDirections, retainDeductions: Boolean,
        observe: (LpProbeMetrics) -> Unit,
    ): LpNumericalDirectionalBounds? {
        fun decline(reason: LpProbeDecline): Nothing? = declinedProbe(reason, observe)
        val basis = optimalBasis ?: return decline(LpProbeDecline.NO_OPTIMUM)
        if (token()) return decline(LpProbeDecline.CANCELLED)
        val state = model.exactState ?: return decline(LpProbeDecline.OWNER)
        if (point.exactState !== state || solvedExactState !== state) return decline(LpProbeDecline.STALE_POINT)
        val primal = optimalPrimal ?: return decline(LpProbeDecline.NO_POINT)
        val factors = basisLifecycle.current ?: return decline(LpProbeDecline.BUSY)
        if (activeSolve != null || !basisLifecycle.factorized) return decline(LpProbeDecline.BUSY)
        if (column !in 0 until n || split == Long.MAX_VALUE) return decline(LpProbeDecline.SPLIT)
        val slot = basis.basicVars.indexOf(column)
        val value = primal[column]
        if (slot < 0 || !(split.toDouble() < value && value < (split + 1L).toDouble())) {
            return decline(LpProbeDecline.SPLIT)
        }
        val transposeWork = 8L * m + maxOf(nnzB, factors.nnz).toLong() + factors.updateCount.toLong() * m
        val pricingWork = 2L * colVal.size + 16L * numVars
        val charge = transposeWork + pricingWork
        if (charge >= allowance) return decline(LpProbeDecline.ALLOWANCE)
        observe(LpProbeMetrics(transposeWork))
        return try {
            val row = IndexedVector(m)
            row.unit(slot)
            factors.btran(row, expectedDensity = 1.0)
            val scale = numerical.sourceCoordinate(column, 1.0)
            val downViolation = (value - split.toDouble()) / scale
            val upViolation = ((split + 1L).toDouble() - value) / scale
            val screeningWork = 12L * row.count
            val screen = minimumGain != null && screeningWork < allowance - charge
            if (screen) {
                observe(LpProbeMetrics(screeningWork))
                val zeroGain = hasZeroLogicalGain(
                    numerical, basis, dualValues, row, downViolation, upViolation, tolerance, token,
                )
                if (token()) return decline(LpProbeDecline.CANCELLED)
                if (zeroGain) return decline(LpProbeDecline.ZERO_LOGICAL_GAIN)
            }
            observe(LpProbeMetrics(pricingWork))
            val line = LpRetainedDualLine(numerical, basis, dualValues, row, tolerance, token)
            if (!line.price()) return decline(if (token()) LpProbeDecline.CANCELLED else LpProbeDecline.NO_OPTIMUM)
            // Most columns do not enter either breakpoint list.
            var certificateWork = allowance - charge - if (screen) screeningWork else 0L
            var sortDeclined = false
            val fundSort: (Int) -> Boolean = { count ->
                val passes = Int.SIZE_BITS - (count - 1).countLeadingZeroBits()
                val work = 2L * count * passes
                val funded = work <= certificateWork
                if (!funded) {
                    sortDeclined = true
                } else if (work > 0L) {
                    certificateWork -= work
                    observe(LpProbeMetrics(work))
                }
                funded
            }
            fun proposalDecline(): LpProbeDecline =
                if (sortDeclined) LpProbeDecline.ALLOWANCE else LpProbeDecline.CERTIFICATE
            val down = if (directions == LpProbeDirections.UP) null else line.proposal(true, downViolation, fundSort)
            val up = if (directions == LpProbeDirections.DOWN) null else line.proposal(false, upViolation, fundSort)
            if (up == null && down == null) return decline(proposalDecline())
            if (sortDeclined) observe(LpProbeMetrics(0L, decline = LpProbeDecline.ALLOWANCE))
            if (minimumGain != null) {
                val objectiveScale = state.model.objective.scale.approximation
                val downGain = down?.gain ?: up?.gain ?: return decline(LpProbeDecline.GAIN)
                val upGain = up?.gain ?: downGain
                if (!objectiveScale.isFinite() || objectiveScale <= 0.0 || minOf(downGain, upGain) <= 0.0 ||
                    maxOf(downGain, upGain) / objectiveScale < minimumGain
                ) return decline(LpProbeDecline.GAIN)
            }
            checkNumericalDualPair(
                point, column, split, down, up, certificateWork, token, retainDeductions, observe,
                feasibilityTolerance,
            )
        } catch (_: ArithmeticException) {
            decline(LpProbeDecline.CHILD)
        }
    }

    override fun directionalCosts(
        pointModel: LpModel,
        columns: IntArray,
        allowance: Long,
        token: ExecutionControl,
        charge: (Long) -> Unit,
    ): List<LpDirectionalCost?>? {
        if (columns.isEmpty() || columns.size > 2 || allowance <= 0L || token() || activeSolve != null ||
            optimalBasis == null || !basisLifecycle.factorized ||
            (model !== pointModel && (model.exactState == null || model.exactState !== pointModel.exactState))
        ) return null
        val factors = basisLifecycle.current ?: return null
        if (nnzB < 0 || nnzB > colVal.size) return null
        // Basic columns are skipped before either CSC dot product.
        val nonbasicNnz = colVal.size.toLong() - nnzB
        val shareCosts = columns.size == 2 && nonbasicNnz > 2L * numVars
        val shared = if (shareCosts) 2L * numVars + nonbasicNnz else 0L
        val scans = if (shareCosts) nonbasicNnz else 2L * nonbasicNnz
        val perColumn = 6L * m + 8L * numVars + scans + nnzB + factors.updateCount.toLong() * m
        if (shared > allowance || perColumn > (allowance - shared) / columns.size ||
            columns.any { it !in 0 until n }
        ) return null
        val required = shared + columns.size * perColumn
        charge(required)
        if (token()) return null
        val row = IndexedVector(m)
        return try {
            val reducedCosts = if (shareCosts) directionalReducedCosts(token) ?: return null else null
            columns.map { column ->
                if (token()) return null
                val slot = basicVar.indexOf(column)
                if (slot < 0) null else {
                    row.unit(slot)
                    factors.btran(row, expectedDensity = 1.0)
                    if (token()) return null
                    directionalRowCosts(column, row, token, reducedCosts)
                }
            }
        } catch (_: ArithmeticException) {
            null
        }
    }

    private fun directionalReducedCosts(token: ExecutionControl): DoubleArray? {
        val costs = DoubleArray(numVars)
        val products = columnProducts(dualValues)
        for (j in 0 until numVars) {
            if (j % 256 == 0 && token()) return null
            if (status[j] != VarStatus.BASIC && !model.fixed(j)) {
                costs[j] = cost(j) - products[j]
            }
        }
        return costs
    }

    private fun directionalRowCosts(
        column: Int,
        row: IndexedVector,
        token: ExecutionControl,
        reducedCosts: DoubleArray?,
    ): LpDirectionalCost? {
        var down = Double.POSITIVE_INFINITY
        var up = Double.POSITIVE_INFINITY
        for (j in 0 until numVars) {
            if (j % 256 == 0 && token()) return null
            if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
            val coefficient = row.dot(columns, j)
            val reducedCost = reducedCosts?.get(j) ?: (cost(j) - columnDot(dualValues, j))
            if (!coefficient.isFinite() || !reducedCost.isFinite()) return null
            val orientation = if (status[j] == VarStatus.AT_UPPER) -1.0 else 1.0
            val orientedCost = reducedCost * orientation
            if (orientedCost < -tolerance) return null
            val effect = coefficient * orientation
            if (status[j] == VarStatus.FREE) {
                if (abs(reducedCost) > tolerance) return null
                if (abs(effect) > tolerance) return LpDirectionalCost(0.0, 0.0)
            } else if (effect > tolerance) {
                down = minOf(down, maxOf(0.0, orientedCost) / effect)
            } else if (effect < -tolerance) {
                up = minOf(up, maxOf(0.0, orientedCost) / -effect)
            }
        }
        val scale = numerical.sourceCoordinate(column, 1.0) *
            (model.exactState?.model?.objective?.scale?.approximation ?: 1.0)
        if (!scale.isFinite() || scale <= 0.0 || !down.isFinite() || !up.isFinite()) return null
        val sourceDown = numerical.sourceObjective(down)
        val sourceUp = numerical.sourceObjective(up)
        return LpDirectionalCost(sourceDown / scale, sourceUp / scale)
    }

    override fun tableauCuts(request: TableauCutRequest): TableauCuts {
        val basis = optimalBasis ?: return TableauCuts.EMPTY
        val primal = optimalPrimal ?: return TableauCuts.EMPTY
        if (request.empty) return TableauCuts.EMPTY
        return integerTableauCuts(model, basis, primal, request, feasibilityTolerance, tuning) { charge ->
            liveTableauRows(basis, charge)
        }
    }

    override fun liveTableauRowSource(basis: Basis): TableauRowSource = TableauRowSource { charge ->
        liveTableauRows(basis, charge)
    }

    // The retained factors serve the optimum's rows only while they still factor its basis in its slot order;
    // otherwise the caller refactors a copy.
    private fun liveTableauRows(basis: Basis, charge: (Long) -> Unit): TableauRowReader? {
        if (activeSolve != null || !basisLifecycle.factorized || solvedExactState !== model.exactState) return null
        val factors = basisLifecycle.current ?: return null
        charge(3L * numVars + 2L * m)
        if (!basis.basicVars.contentEquals(basicVar) || !trackedHeadingsConsistent()) return null
        val transposeWork = 4L * m + nnzB.toLong() + factors.updateCount.toLong() * 8L
        return FactoredTableauRows(factors, basis.basicVars, numerical, btranDensity, transposeWork)
    }

    // False (cold start) on a mismatch, a rejected basis, or a status the bounds cannot seat. A singular warm
    // factorization is caught by `solveCore`'s refactor fallback.
    private fun tryWarmStart(warm: Basis, installDualWeights: Boolean = true): Boolean {
        if (rejectedExactBasis?.contentEquals(warm.basicVars) == true) return false
        basisCaptureEligible = basisCaptureEligible && warm.captureEligible
        if (!basisStatusConsistent(model, warm.basicVars, warm.status)) return false
        invalidateDualCache()
        warm.basicVars.copyInto(basicVar)
        warm.status.copyInto(status)
        refactorPolicy.importResidualBackoff(warm.residualBackoff)
        if (installDualWeights) installWarmDualWeights(warm) else pricingState.invalidateWeights()
        return true
    }

    private fun installWarmDualWeights(warm: Basis) {
        val weights = warm.dualWeights
        val prefixMatches = weights != null && weights.size in 1..m && weights.size == warm.weightPrefixRows &&
            numerical.matchesScalePrefix(warm.weightPrefixRows, warm.weightPrefixCols, warm.weightScaleVersion)
        when {
            prefixMatches && weights.size == m -> pricingState.installSteepestEdge(weights)
            prefixMatches && (weights.size until m).all { basicVar[it] == model.slackCol(it) } ->
                pricingState.installPartialSteepestEdge(weights)
            else -> pricingState.initDevex()
        }
    }

    // Returns whether the all-logical start is dual-feasible by inspection.
    private fun coldStart(): Boolean {
        exactBasisCache.clear()
        invalidateDualCache()
        pricingState.initSteepestEdge()
        var dualFeasible = true
        for (i in 0 until m) {
            val logical = model.slackCol(i)
            basicVar[i] = logical
            status[logical] = VarStatus.BASIC
            dualFeasible = dualFeasible && cost(logical) == 0.0
        }
        // With zero-cost logicals, the reduced costs are the scaled structural costs.
        for (j in 0 until n) {
            val columnCost = cost(j)
            val seat = defaultStatus(j, columnCost)
            status[j] = seat
            dualFeasible = dualFeasible && seat.allowsReducedCost(columnCost, tolerance)
        }
        return dualFeasible
    }

    // All slacks basic, structurals at lower: primal-feasible whenever each rhs(i) is within its slack's bounds.
    private fun lowerStart() {
        exactBasisCache.clear()
        invalidateDualCache()
        pricingState.invalidateWeights()
        for (i in 0 until m) {
            basicVar[i] = model.slackCol(i)
            status[model.slackCol(i)] = VarStatus.BASIC
        }
        for (j in 0 until n) status[j] = if (model.hasFiniteLower(j)) model.sideStatus(j, false) else defaultStatus(j)
    }

    private fun basicValues(out: DoubleArray): DoubleArray {
        adjustedRhs(basicRhs)
        return ftranDense(basicRhs, out, rhsVec)
    }

    private fun primalFeasible(beta: DoubleArray): Boolean {
        for (i in 0 until m) {
            val v = basicVar[i]
            if (model.hasFiniteLower(v) && beta[i] < numerical.lowerD(v) - feasibilityTolerance) return false
            if (model.hasFiniteUpper(v) && beta[i] > numerical.upperD(v) + feasibilityTolerance) return false
        }
        return true
    }

    // Minimizes w = Σ max(0, l_i − β_i) + max(0, β_i − u_i) with phase-1 duals π = B⁻ᵀγ, γ the violation sign. The
    // ratio test passes crossings that leave a negative slope. FAILED with w > 0 is only an infeasibility candidate.
    private suspend fun primalPhase1(progress: SolveProgress): IterationResult =
        profiled(SimplexProfilePhase.FEASIBILITY_REPAIR) {
            when (primalPhases.repair(
                model, numerical, progress, phaseOneLongSteps, phaseOneIncrementalValues, canRetryUnscaled(progress),
            )) {
                PrimalPhaseResult.COMPLETE -> IterationResult.CONTINUE
                PrimalPhaseResult.RESTART -> IterationResult.RESTART
                PrimalPhaseResult.BASIS_CHANGED -> IterationResult.BASIS_CHANGED
                PrimalPhaseResult.INFEASIBLE -> {
                    if (model.exactState != null) {
                        infeasibleRay = DoubleArray(m) { numerical.sourceRayDual(it, workspace.phaseOneDuals[it]) }
                        solvedExactState = model.exactState
                        basisLifecycle.kept = true
                        basicValueCache.retain(model, numerical, status, workspace.phaseOneBeta, unpriced = true)
                    }
                    IterationResult.FAILED
                }
                PrimalPhaseResult.NUMERICAL_FAILURE -> {
                    numericalFailure = true
                    IterationResult.FAILED
                }
                PrimalPhaseResult.FAILED, PrimalPhaseResult.UNBOUNDED -> IterationResult.FAILED
            }
        }

    // Phase 2 prices by Dantzig's rule, switching to Bland's after a degenerate stall (R. G. Bland, "New finite
    // pivoting rules for the simplex method", Math. Oper. Res. 2 (1977), https://doi.org/10.1287/moor.2.2.103), and an
    // entering variable that reaches its opposite bound first just flips. Null on any failure, so the caller falls
    // back to the dual path; the result is certified downstream like `solve`'s.
    override fun solvePrimal(warm: Basis?): FloatLpResult? {
        check(activeSolve == null) { "LP solve is suspended" }
        val progress = SolveProgress()
        return immediateWork {
            runNumericalSolve(progress) { reset -> solvePrimalCore(warm, reset = reset, progress = progress) }
        }
    }

    private suspend fun solvePrimalCore(
        warm: Basis?,
        reuse: Boolean = false,
        reset: Boolean = true,
        progress: SolveProgress = SolveProgress(),
    ): FloatLpResult? {
        var curWarm = warm
        var curReuse = reuse
        var curReset = reset
        while (true) {
            when (val step = solvePrimalCoreStep(curWarm, curReuse, curReset, progress)) {
                is CoreStepOutcome.Done -> return step.result
                is CoreStepOutcome.Restart -> {
                    if (!beginRestart(progress)) return stopped(requireNotNull(observations.termination))
                    if (canRetryUnscaled(progress) &&
                        tuning.perturbationMaxRounds > 0 &&
                        progress.restarts >= 3 * (tuning.perturbationMaxRounds + 1)
                    ) {
                        numericalFailure = true
                        return null
                    }
                    curWarm = null
                    curReuse = true
                    curReset = false
                }
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount", "LongMethod")
    private suspend fun solvePrimalCoreStep(
        warm: Basis?,
        reuse: Boolean = false,
        reset: Boolean = true,
        progress: SolveProgress = SolveProgress(),
    ): CoreStepOutcome {
        if (reset) resetSolveState(warm != null || reuse)
        // The primal runs on the real bounds and costs only; repairing the statuses below reseats any artificial seat.
        artificialBounds.clear()
        costPerturbation.clear()
        if (!reset && !resourcesRemain(progress)) return CoreStepOutcome.Done(null)
        if (model.exactState != null && (cancellation() || model.exactState?.conflict != null)) {
            if (cancellation()) observations.termination = LpFloatTermination.CANCELLED
            return CoreStepOutcome.Done(null)
        }
        basisLifecycle.kept = false
        pricingState.invalidateWeights()
        if (!reuse || !basisLifecycle.factorized) {
            if (warm == null || !tryWarmStart(warm, installDualWeights = false)) {
                lowerStart()
            } else {
                observations.warmStarted = true
            }
            if (refactorize(LpRefactorReason.PRIMAL) == SimplexBasisRefactor.FAILED) {
                if (repairStop != null) return CoreStepOutcome.Done(null)
                lowerStart()
                observations.warmStarted = false
                if (refactorize(LpRefactorReason.SINGULAR_RECOVERY) == SimplexBasisRefactor.FAILED) {
                    return CoreStepOutcome.Done(null)
                }
            }
        }
        pricingState.invalidateWeights()
        if (model.exactState != null) repairNonbasicStatuses()
        val beta = basicValues(primalBeta)
        if (solveControl.workExhausted()) return CoreStepOutcome.Done(stopped(LpFloatTermination.WORK))
        when (refactorAtQualitySafePoint()) {
            null -> Unit
            SimplexBasisRefactor.UNCHANGED -> {
                if (routineRefactor) basicValues(beta) else return CoreStepOutcome.Restart(null)
            }
            SimplexBasisRefactor.BASIS_CHANGED -> return CoreStepOutcome.Restart(null)
            SimplexBasisRefactor.FAILED -> return CoreStepOutcome.Done(null)
        }
        if (!primalFeasible(beta)) {
            when (primalPhase1(progress)) {
                IterationResult.CONTINUE -> Unit
                IterationResult.RESTART, IterationResult.BASIS_CHANGED -> return CoreStepOutcome.Restart(null)
                IterationResult.FAILED -> return CoreStepOutcome.Done(null)
            }
            basicValues(beta)
            if (!primalFeasible(beta)) return CoreStepOutcome.Done(null) // phase-1 could not reach feasibility
        }
        return when (primalPhases.optimize(
            model, numerical, progress, beta, primalPricingTolerance, rowPtr, rowCols, rowVals,
            canRetryUnscaled = canRetryUnscaled(progress),
        )) {
            PrimalPhaseResult.COMPLETE -> if ((model.exactState == null || numericalMode) && !primalFeasible(beta)) {
                numericalFailure = true
                CoreStepOutcome.Done(null)
            } else {
                finishOptimal(beta, progress, enforced = null)
            }
            PrimalPhaseResult.RESTART, PrimalPhaseResult.BASIS_CHANGED -> CoreStepOutcome.Restart(null)
            PrimalPhaseResult.UNBOUNDED -> CoreStepOutcome.Done(finishPrimalRecession(beta))
            PrimalPhaseResult.NUMERICAL_FAILURE -> {
                numericalFailure = true
                CoreStepOutcome.Done(null)
            }
            PrimalPhaseResult.FAILED, PrimalPhaseResult.INFEASIBLE -> CoreStepOutcome.Done(null)
        }
    }

    private suspend fun finishPrimalRecession(beta: DoubleArray): FloatLpResult? {
        val ray = primalPhases.unboundedRay
        if ((model.exactState == null || numericalMode) && ray != null) {
            cleanNegligibleRecessionRates(ray)
            // Dropping tiny rates at finite sides can leave the direction outside the row nullspace.
            if (!primalFeasible(beta) || !recessionFitsRows(ray)) {
                if (cancellation()) return stopped(LpFloatTermination.CANCELLED)
                if (solveControl.workExhausted()) return stopped(LpFloatTermination.WORK)
                numericalFailure = true
                return null
            }
        }
        // Only an exact-state owner can mark its retained basis as primal-only for the next solve.
        basisLifecycle.kept = model.exactState != null
        basicValueCache.retain(model, numerical, status, beta, primalOnly = true)
        solvedExactState = model.exactState
        floatRecession = ray?.let { recession(beta, it) }
        return stopped(LpFloatTermination.UNBOUNDED_CANDIDATE)
    }

    // On an unscaled solve, a slack column has unit matrix entry against `rowMaxAbs[i]`, so a tiny
    // wrong-sign slack reduced cost `d_{n+i}` translates into `|d_{n+i}| * rowMaxAbs[i]` in structural units.
    @Suppress("ReturnCount")
    private fun unscaledSlackDualFeasible(duals: DoubleArray): Boolean {
        if (numerical.applied) return true
        for (i in 0 until m) {
            val j = n + i
            if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
            val rowScale = rowMaxAbs[i]
            if (rowScale <= 1.0) continue
            val reduced = cost(j) - duals[i]
            if (!reduced.isFinite()) return false
            val scaledViolation = when (status[j]) {
                VarStatus.AT_LOWER -> -reduced * rowScale
                VarStatus.AT_UPPER -> reduced * rowScale
                VarStatus.FREE -> abs(reduced) * rowScale
                else -> 0.0
            }
            if (!scaledViolation.isFinite() || scaledViolation > tolerance) return false
        }
        return true
    }

    // Zeros a tiny zero-cost FTRAN component only when every row touching that column stays within its own
    // row-local residual tolerance afterward, so genuine small rates alongside huge rates are preserved.
    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private suspend fun cleanNegligibleRecessionRates(ray: DoubleArray) {
        var rayMaxAbs = 0.0
        for (v in ray) {
            val a = abs(v)
            if (!a.isFinite()) return
            if (a > rayMaxAbs) rayMaxAbs = a
        }
        val noiseFloor = NEGLIGIBLE_DUAL * rayMaxAbs
        if (noiseFloor == 0.0 || !noiseFloor.isFinite()) return
        val relativeTol = recessionRowResidualTolerance(feasibilityTolerance)
        for (col in 0 until numVars) {
            val saved = ray[col]
            if (saved == 0.0 || abs(saved) > noiseFloor || cost(col) != 0.0) continue
            ray[col] = 0.0
            var safe = true
            for (k in colPtr[col] until colPtr[col + 1]) {
                val i = rowIdx[k]
                if (!rowFitsRecession(i, ray, relativeTol)) {
                    safe = false
                    break
                }
                if (solveControl.workExhausted()) pauseNumerical()
                if (cancellation() || solveControl.workExhausted()) {
                    ray[col] = saved
                    return
                }
            }
            if (!safe) ray[col] = saved
        }
    }

    private fun rowFitsRecession(i: Int, ray: DoubleArray, relativeTol: Double): Boolean {
        val from = rowPtr[i]
        val to = rowPtr[i + 1]
        val rowSize = to - from
        work.add(rowSize.toLong())
        var total = 0.0
        var magnitude = 0.0
        for (k in from until to) {
            val term = rowVals[k] * ray[rowCols[k]]
            total += term
            magnitude += abs(term)
        }
        if (magnitude == 0.0) return true
        val limit = maxOf((rowSize + 4.0) * UNIT_ROUNDOFF, relativeTol) * magnitude
        return magnitude.isFinite() && abs(total) <= limit
    }

    @Suppress("ReturnCount")
    private suspend fun recessionFitsRows(ray: DoubleArray): Boolean {
        var rayMaxAbs = 0.0
        for (v in ray) {
            val a = abs(v)
            if (!a.isFinite()) return false
            if (a > rayMaxAbs) rayMaxAbs = a
        }
        if (rayMaxAbs == 0.0) return false
        val relativeTol = recessionRowResidualTolerance(feasibilityTolerance)
        for (i in 0 until m) {
            if (i % SIMPLEX_CANCEL_POLL == 0 || solveControl.workExhausted()) {
                pauseNumerical()
                if (cancellation() || solveControl.workExhausted()) return false
            }
            if (!rowFitsRecession(i, ray, relativeTol)) return false
        }
        return !cancellation()
    }
}

private enum class IterationResult {
    CONTINUE,
    RESTART,
    BASIS_CHANGED,
    FAILED,
}

private fun EngineRefactorTrigger.refactorReason(): LpRefactorReason = when (this) {
    EngineRefactorTrigger.BACKEND_SINGULAR -> LpRefactorReason.SINGULAR_RECOVERY

    EngineRefactorTrigger.BACKEND_REQUESTED -> LpRefactorReason.BACKEND_REQUESTED

    // The cost triggers end an update chain that has grown too dear, as the hard cap does; only a bad residual is
    // numerical recovery.
    EngineRefactorTrigger.HARD_UPDATE_CAP,
    EngineRefactorTrigger.FILL_GROWTH,
    EngineRefactorTrigger.SOLVE_WORK_GROWTH,
    EngineRefactorTrigger.SYNTHETIC_WORK,
    -> LpRefactorReason.UPDATE_LIMIT

    EngineRefactorTrigger.RESIDUAL -> LpRefactorReason.NUMERICAL_RECOVERY
}

// Slack column n + i is materialized as e_i because the basis seam names columns by index into this matrix. Rebuilt
// only when the unscaled fallback replaces the scaling view; anything replacing the matrix builds a fresh engine.
private fun lpColumns(model: LpScalingView): SparseMatrix {
    val m = model.m
    val n = model.n
    var nnz = m // one per slack column
    for (j in 0 until n) model.forEachInColumn(j) { _, _ -> nnz++ }
    val pointers = IntArray(n + m + 1)
    val rows = IntArray(nnz)
    val vals = DoubleArray(nnz)
    var k = 0
    for (j in 0 until n) {
        model.forEachInColumn(j) { i, v ->
            rows[k] = i
            vals[k] = v
            k++
        }
        pointers[j + 1] = k
    }
    for (i in 0 until m) {
        rows[k] = i
        vals[k] = 1.0
        k++
        pointers[n + i + 1] = k
    }
    return SparseMatrix.fromColumnEntries(m, n + m, pointers, rows, vals)
}

internal class SimplexNumericalMetrics {
    var singletonStarts = 0
    var primalBlandEntries = 0
    var capExits = 0

    var artificialStarts = 0

    var artificialWidenings = 0

    var artificialHandoffs = 0

    var dualPerturbations = 0
}

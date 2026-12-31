package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisOperationWork
import com.eignex.klause.simplex.basis.BasisPhaseWork
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisRepairStop
import com.eignex.klause.simplex.basis.BasisSolveQuality
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.BasisUpdate
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.linalg.SparseMatrix
import kotlin.math.abs

// The primal and dual phases share a matrix, factorization, pricing weights and work meter.
// A basis repair can change the headings, invalidating results held by the solve driver.
internal abstract class SimplexBasisKernel(
    protected var model: LpModel,
    cancellation: ExecutionControl,
    protected val refactorUpdateLimit: Int,
    protected val iterationLimit: Int,
    protected val workLimit: Long,
    protected val basisSolverFactory: ((SparseMatrix) -> BasisSolver)?,
    protected val pricing: LpPricingOptions,
    protected val scalingOptions: LpScalingOptions,
    protected val feasibilityTolerance: Double,
    protected val syntheticWorkEnabled: Boolean,
    initialScaling: LpScalingView?,
    initialMatrix: SimplexMatrixView?,
    protected val allowUnscaledFallback: Boolean,
    protected var initialFactorCopy: SimplexFactorCopy?,
    internal val tuning: LpEngineTuning,
    protected val numericalMode: Boolean,
) {
    protected abstract val phaseMonitor: SimplexPhaseMonitor
    protected abstract val exactBasisCache: ExactBasisCache
    protected abstract fun clearNumericalPublication()

    protected val observations = SimplexObservations()

    protected inline fun <T> profiled(phase: SimplexProfilePhase, block: () -> T): T =
        phaseMonitor.profiled(phase, block)

    protected var numericalFailure = false
    protected val tolerance = simplexDualTolerance(feasibilityTolerance)
    protected fun cost(column: Int): Double = numerical.costD(column)
    protected val solveControl = SimplexSolveControl(iterationLimit, workLimit, cancellation)
    protected val m = model.m
    protected val n = model.n
    protected val numVars = model.numVars
    protected val constructionState = model.exactState
    private var objectiveCostColumn: Int? = null
    protected var numerical = initialScaling?.also {
        require(it.source === model && (!it.applied || !allowUnscaledFallback))
    } ?: LpScalingView.create(model, scalingOptions.copy(numericalMode = numericalMode))
        set(value) {
            if (!field.sharesCostsWith(value)) objectiveCostColumn = null
            field = value
        }

    protected val pricingState = SimplexPricingState(m, numVars, tuning)
    protected val workspace = SimplexWorkspace(m, numVars)
    protected val dualBoundPresence = SimplexDualBoundPresence()
    private val dualRhs = workspace.dualRhs
    protected val dualValues = workspace.dualValues
    private val qualityRhs = workspace.qualityRhs
    protected val basicRhs = workspace.basicRhs

    // Logical columns explicit, so `basicVar` names exactly what the basis solver factorizes.
    protected var columns: SparseMatrix = initialMatrix?.also {
        require(initialScaling != null && it.matches(numerical))
    }?.columns ?: lpColumns(numerical)

    // The CSC the seam holds, read for pricing rather than copied.
    protected var colPtr: IntArray = initialMatrix?.colPtr ?: columns.colPointers
    protected var rowIdx: IntArray = initialMatrix?.rowIdx ?: columns.rowIndices
    protected var colVal: DoubleArray = initialMatrix?.colVal ?: columns.values
    private val columnProductValues = DoubleArray(numVars)

    // `columns` by row in flat CSR, so the pivot row from a hypersparse ρ = B⁻ᵀeᵣ costs only touched rows.
    protected lateinit var rowPtr: IntArray
    protected lateinit var rowCols: IntArray
    protected lateinit var rowVals: DoubleArray
    protected lateinit var rowMaxAbs: DoubleArray
    protected var maxColNnz: Int = 0

    protected val basisLifecycle = SimplexBasisLifecycle(m, numVars)
    protected val basicVar = basisLifecycle.basicVar
    protected val status = basisLifecycle.status

    protected val artificialBounds = SimplexArtificialBounds(status, observations, tuning)
    protected val costPerturbation = SimplexCostPerturbation(status, observations, pricing.tieSeed, tolerance, tuning)

    protected var dualValuesCached = false
    protected var cachedDualObjective: ExactLpObjective? = null
    protected var cachedDualScaleVersion = 0L
    protected var cachedDualCostExponent = 0

    protected val work = solveControl.work

    protected val cancellation: ExecutionControl = solveControl.cancellation

    private val basisRepairer = EngineBasisRepairer()
    private val refactorPolicyConfig = RefactorPolicyConfig(
        hardUpdateCap = refactorUpdateLimit,
        relativeResidualTolerance = tuning.refactorRelativeResidualTolerance,
        maxRelativeResidualTolerance = tuning.refactorMaxRelativeResidualTolerance,
        syntheticWorkEnabled = syntheticWorkEnabled,
    )
    protected var refactorPolicy = RefactorPolicy(refactorPolicyConfig)
    private var pendingSolveQuality: BasisSolveQuality? = null
    private var qualitySampleDue = false

    internal val lastRefactorPolicyMetrics: RefactorPolicyMetrics get() = refactorPolicy.metrics

    // One carrier per role: a solver may reuse the form it kept when its own vector comes back to
    // `BasisSolver.update`, which keeps an update at one FTRAN; a shared vector would defeat that.
    protected val spikeVec = workspace.spikeVec
    private val pricingSpikeVec = workspace.pricingSpikeVec
    protected val pivotEtaVec = workspace.pivotEtaVec
    protected val rhsVec = workspace.rhsVec
    private val dualVec = workspace.dualVec

    // The work meter charges from this rather than the solver's fill, which differs between basis solvers; this
    // depends only on the model and the pivot path.
    protected var nnzB = 0

    // Fed from the previous iteration's FTRAN and BTRAN results to steer the solver's sweep choice.
    private var ftranDensity = 0.0
    protected var btranDensity = 0.0
    private var dseFtranDensity = 0.0

    init {
        if (initialMatrix == null) rebuildRowView() else {
            rowPtr = initialMatrix.rowPtr
            rowCols = initialMatrix.rowCols
            rowVals = initialMatrix.rowVals
            rowMaxAbs = initialMatrix.rowMaxAbs
            maxColNnz = initialMatrix.maxColNnz
        }
    }

    protected fun matrixView(): SimplexMatrixView =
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

    protected fun chargeColumn(j: Int) {
        work.add(columnNnz(j))
    }

    // One transposed pass gives each column the bits `columnDot` would; a logical's unit entry makes it yᵢ.
    protected fun columnProducts(y: DoubleArray): DoubleArray {
        val out = columnProductValues
        for (j in 0 until n) {
            var sum = 0.0
            for (k in colPtr[j] until colPtr[j + 1]) sum += colVal[k] * y[rowIdx[k]]
            out[j] = sum
        }
        for (i in 0 until m) out[n + i] = y[i]
        return out
    }

    protected fun solver(): BasisSolver = basisLifecycle.solver(
        columns,
        basisSolverFactory,
        refactorUpdateLimit,
        pricing.basisEntryLimit,
        pricing.basisWorkLimit,
    ) { cancellation() }

    internal var hasImportedFactors: Boolean = false
        private set
    protected var factorCopyFailed = false

    protected var repairStop: BasisRepairStop? = null
    protected var repairCallbackFailure: Throwable? = null

    // A singular factorization goes to basis repair; `SimplexBasisRefactor.FAILED` leaves this engine unable to solve
    // until a later call succeeds.
    protected fun refactorize(reason: LpRefactorReason): SimplexBasisRefactor = profiled(SimplexProfilePhase.REFACTOR) {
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

    protected fun invalidateDualCache() {
        dualValuesCached = false
        cachedDualObjective = null
    }

    protected fun invalidateBasisDependentState() {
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
        phaseMonitor.trace?.basisSolve(operation, charge)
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
        phaseMonitor.trace?.basisSolve(operation, charge)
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

    protected fun ftranDense(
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
    protected fun spike(q: Int) {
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
    protected fun spikeDense(q: Int, out: DoubleArray): DoubleArray {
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
        phaseMonitor.trace?.basisSolve(SimplexBasisOperation.WEIGHT_FTRAN, charge)
        dseFtranDensity = pricingSpikeVec.density
        return pricingSpikeVec
    }

    // `basicVar` must already name the new basis, since a rebuild here factorizes it. `withPivotEta` offers
    // `pivotEtaVec`, which a dual pivot has in hand and a primal one does not.
    protected fun foldPivot(r: Int, q: Int, leaving: Int, withPivotEta: Boolean): PivotFold {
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

    protected fun duals(): DoubleArray {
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

    protected fun objectiveCostColumn(): Int =
        objectiveCostColumn ?: numerical.objectiveCostColumn().also { objectiveCostColumn = it }

    protected fun captureBasis(captureEligible: Boolean): Basis = Basis(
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

    protected fun ensureDualPricingWeights() {
        completePendingDualWeights()
        if (!pricingState.weightsValid) {
            if (isAllLogicalBasis()) pricingState.initSteepestEdge() else pricingState.initDevex()
        }
    }

    protected fun installUnscaledFallback(next: LpModel) {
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

    protected fun restoreScaledView(savedNumerical: LpScalingView, savedMatrix: SimplexMatrixView) {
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

    protected fun replaceModel(next: LpModel) {
        dualBoundPresence.adopt(model, next)
        model = next
    }

    protected fun trackedHeadingsConsistent(): Boolean {
        if (basisLifecycle.columns.size != m || basisLifecycle.unitRows.size != m) return false
        if (!basisStatusConsistent(model, basicVar, status)) return false
        return basicVar.indices.all { slot ->
            val column = basisLifecycle.columns[slot]
            val unit = basisLifecycle.unitRows[slot]
            (column >= 0) != (unit >= 0) &&
                (if (column >= 0) column else n + unit) == basicVar[slot]
        }
    }

    protected fun basisStatusConsistent(source: LpModel, headings: IntArray, seats: Array<VarStatus>): Boolean =
        headings.size == source.m && seats.size == source.numVars && headingsMatchStatuses(headings, seats) &&
            seats.indices.all { column ->
                seats[column].fits(source.hasFiniteLower(column), source.hasFiniteUpper(column)) {
                    source.fixed(column)
                }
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

    protected fun refactorAtQualitySafePoint(): SimplexBasisRefactor? {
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

    protected val routineRefactor: Boolean
        get() = when (lastSafePointTrigger) {
            EngineRefactorTrigger.HARD_UPDATE_CAP,
            EngineRefactorTrigger.FILL_GROWTH,
            EngineRefactorTrigger.SOLVE_WORK_GROWTH,
            EngineRefactorTrigger.SYNTHETIC_WORK,
            -> true

            else -> false
        }

    // b − Σ_{j nonbasic at upper} A_j·u_j.
    protected fun adjustedRhs(out: DoubleArray) {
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

    protected fun defaultStatus(column: Int, columnCost: Double = cost(column)): VarStatus = when {
        model.exactState != null && model.fixed(column) -> VarStatus.FIXED

        model.hasFiniteLower(column) && (columnCost >= 0.0 || !model.hasFiniteUpper(column)) -> VarStatus.AT_LOWER

        model.hasFiniteUpper(column) -> VarStatus.AT_UPPER

        else -> VarStatus.FREE
    }

    protected fun repairNonbasicStatuses() {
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

    protected fun dualFeasible(): Boolean =
        checkDualFeasibility(columnProducts(duals()), 0, numVars, terminalPricing = false)

    protected fun checkDualFeasibility(products: DoubleArray, start: Int, end: Int, terminalPricing: Boolean): Boolean {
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

    protected var dualFailureColumn = -1

    protected fun finiteLowerAt(column: Int): Boolean = artificialBounds.finiteLowerAt(model, column)
    protected fun finiteUpperAt(column: Int): Boolean = artificialBounds.finiteUpperAt(model, column)
    protected fun lowerAt(column: Int): Double = artificialBounds.lowerAt(numerical, column)
    protected fun upperAt(column: Int): Double = artificialBounds.upperAt(numerical, column)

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

    protected fun pricingResourceStopped(): Boolean = solveControl.pricingResourceStopped()

    protected fun basicValues(out: DoubleArray): DoubleArray {
        adjustedRhs(basicRhs)
        return ftranDense(basicRhs, out, rhsVec)
    }

    protected fun primalFeasible(beta: DoubleArray): Boolean {
        for (i in 0 until m) {
            val v = basicVar[i]
            if (model.hasFiniteLower(v) && beta[i] < numerical.lowerD(v) - feasibilityTolerance) return false
            if (model.hasFiniteUpper(v) && beta[i] > numerical.upperD(v) + feasibilityTolerance) return false
        }
        return true
    }

    protected val primalOperations: PrimalBasisOperations = object : PrimalBasisOperations {
        override fun basicValues(out: DoubleArray): DoubleArray = this@SimplexBasisKernel.basicValues(out)
        override fun transposeGradient(gradient: DoubleArray, out: DoubleArray) {
            btranDense(gradient, out, dualVec)
        }
        override fun objectiveDuals(): DoubleArray = duals()
        override fun columnProducts(values: DoubleArray): DoubleArray = this@SimplexBasisKernel.columnProducts(values)
        override fun chargeColumn(column: Int) = this@SimplexBasisKernel.chargeColumn(column)
        override fun pivotalRow(row: Int): IndexedVector {
            this@SimplexBasisKernel.pivotalRow(row)
            return pivotEtaVec
        }
        override fun spike(column: Int): IndexedVector {
            this@SimplexBasisKernel.spike(column)
            return spikeVec
        }
        override fun foldPivot(row: Int, entering: Int, leaving: Int, withPivotEta: Boolean): PivotFold {
            pricingState.invalidateWeights()
            return this@SimplexBasisKernel.foldPivot(row, entering, leaving, withPivotEta = withPivotEta).let { fold ->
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

    protected val dualOperations: DualBasisOperations = object : DualBasisOperations {
        override val updateCount: Int get() = solver().updateCount
        override fun basicValues(out: DoubleArray): DoubleArray = this@SimplexBasisKernel.basicValues(out)
        override fun objectiveDuals(): DoubleArray = duals()
        override fun dotColumn(values: DoubleArray, column: Int): Double =
            this@SimplexBasisKernel.dotColumn(values, column)
        override fun columnProducts(values: DoubleArray): DoubleArray = this@SimplexBasisKernel.columnProducts(values)
        override fun chargeColumn(column: Int) = this@SimplexBasisKernel.chargeColumn(column)
        override fun pivotalRow(row: Int): IndexedVector {
            this@SimplexBasisKernel.pivotalRow(row)
            return pivotEtaVec
        }
        override fun weightFtran(pivotRow: IndexedVector): IndexedVector = this@SimplexBasisKernel.weightFtran(pivotRow)
        override fun spike(column: Int): IndexedVector {
            this@SimplexBasisKernel.spike(column)
            return spikeVec
        }
        override fun flipDelta(columns: IntArrayList, count: Int): IndexedVector? =
            this@SimplexBasisKernel.flipDelta(columns, count)
        override fun refactorAtSafePoint(): SimplexBasisRefactor? = refactorAtQualitySafePoint()
        override fun pivotalRowResidualAcceptable(row: Int): Boolean =
            this@SimplexBasisKernel.pivotalRowResidualAcceptable(row)
        override fun recoverNumerically(): SimplexBasisRefactor = refactorize(LpRefactorReason.NUMERICAL_RECOVERY)
        override fun foldPivot(row: Int, entering: Int, leaving: Int): PivotFold =
            this@SimplexBasisKernel.foldPivot(row, entering, leaving, withPivotEta = true)
        override fun columnNnz(column: Int): Int = this@SimplexBasisKernel.columnNnz(column)
        override fun sampleBoundSupport(column: Int, leavingRow: Int, enforced: BooleanArray?): TheoryProbe =
            probeTheorySupport(column, leavingRow, enforced)
    }

    // Building a scaling view is preparation the next solve reports, apart from the iterations its work limit caps.
    protected val pendingNumericalWork = LpWork().apply { add(numerical.metrics.work) }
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

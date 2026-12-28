package com.eignex.klause.simplex.basis

import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.linalg.SparseMatrix
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min

internal data class BasisSolveWork(
    val first: TriangularSolveWork,
    val second: TriangularSolveWork,
    val transformEntries: Long,
    val outputSupport: Int,
)

// Single-threaded owner of source, factors, row transforms and scratch. Caller vectors never become retained buffers.
// Mandatory operations/reports reject close; n and the last refactorization's singular flag remain readable.
// Repair stays within this fixed source identity; partial repair factors remain private.
internal class KotlinBasisSolver private constructor(
    private val ownedSource: BasisSource,
    private val policy: LuPivotPolicy = LuPivotPolicy(),
    private val updateLimit: Int = 50,
    private val fillFactor: Double = 5.0,
    private val densityThreshold: Double = 0.2,
    private val reusePivotOrder: Boolean = true,
    private val denseDimensionLimit: Int = 6,
    private val denseMinimumDensity: Double = 0.5,
    retainedBuilder: BasisFactors? = null,
) : BasisSolver {
    constructor(
        matrix: SparseMatrix,
        policy: LuPivotPolicy = LuPivotPolicy(),
        updateLimit: Int = 50,
        fillFactor: Double = 5.0,
        densityThreshold: Double = 0.2,
        reusePivotOrder: Boolean = true,
        denseDimensionLimit: Int = 6,
        denseMinimumDensity: Double = 0.5,
    ) : this(BasisSource(matrix), policy, updateLimit, fillFactor, densityThreshold, reusePivotOrder,
        denseDimensionLimit, denseMinimumDensity)

    private val sourcePointers = ownedSource.pointers
    private val sourceRows = ownedSource.rows
    private val sourceValues = ownedSource.values
    private val source = ownedSource.matrix
    private val builder = retainedBuilder ?: BasisFactors(source)
    private var denseBuilder: DenseBasisFactors? = null
    override val n = source.rows
    private val solveWorkspace = BasisWorkspace(n)
    private val mapped = BasisWorkspace(n)
    private val retainedSpikeW = BasisWorkspace(n)
    private val reachWorkspace = BasisReachWorkspace(n)
    private val secondWorkspace by lazy(LazyThreadSafetyMode.NONE) { BasisWorkspace(n) }
    private val secondReach by lazy(LazyThreadSafetyMode.NONE) { BasisReachWorkspace(n) }
    private val qualityProduct = DoubleArray(n)
    private var cache: BasisSolveCache? = null
    private var columns = IntArray(0)
    private var unitRows = IntArray(0)
    private var retainedOrder: SymbolicLu? = null
    private var retainedOrderColumns = IntArray(0)
    private var retainedSpikeGeneration = -1L
    private var retainedSpikeVector: IndexedVector? = null
    private var retainedSpikeVersion = -1L
    private var closed = false
    private var repairActive = false
    private var generation = 0L
    override var singular = true
        private set
    var lastSolveWork: BasisSolveWork? = null
        private set
    private val workMeter = BasisWorkMeter()
    private val operationMeter = BasisOperationMeter()
    override val basisWork: BasisWork
        get() {
            requireOpen()
            return workMeter.snapshot()
        }
    override val basisOperationWork: BasisOperationWork
        get() {
            requireOpen()
            return operationMeter.snapshot()
        }

    init {
        require(updateLimit > 0)
        require(denseDimensionLimit in 0..64)
        require(denseMinimumDensity.isFinite() && denseMinimumDensity in 0.0..1.0)
        require(fillFactor.isFinite() && fillFactor >= 1.0)
        require(densityThreshold.isFinite() && densityThreshold in 0.0..1.0)
    }

    override val nnz: Int
        get() {
            requireOpen()
            val current = cache ?: return 0
            return current.factors.lower.nnz + current.ft.upperEntries + current.ft.transformEntries
        }
    override val updateCount: Int
        get() {
            requireOpen()
            return cache?.ft?.updateCount ?: 0
        }
    override val rcond: Double
        get() {
            requireOpen()
            val current = cache ?: return 0.0
            var smallest = Double.POSITIVE_INFINITY
            var largest = 0.0
            for (j in 0 until n) {
                val pivot = abs(current.ft.diagonal[j])
                smallest = min(smallest, pivot)
                largest = max(largest, pivot)
            }
            return if (n == 0) 1.0 else smallest / largest
        }

    override fun refactorize(basicIndex: IntArray): Boolean {
        requireOpen()
        validateBasis(basicIndex)
        operationMeter.attempt(BasisOperationKind.REFACTORIZATION)
        val proposedOrder = retainedOrder.takeIf { reusePivotOrder && shouldReuseOrder(basicIndex) }
        // Invalidate before a numerical attempt: even an exceptional build cannot expose stale factors.
        invalidate()
        val meter = BasisBuildAccumulator(BasisBuildKind.REFACTORIZATION)
        val result = build(basicIndex, proposedOrder)
        meter.add(result.report)
        val report = meter.report(
            result is LuBuildResult.Built,
            result.report.takeIf { result is LuBuildResult.Built },
        )
        workMeter.reset(report)
        if (result !is LuBuildResult.Built) {
            operationMeter.decline(BasisOperationKind.REFACTORIZATION, report.units)
            return false
        }
        operationMeter.success(BasisOperationKind.REFACTORIZATION, report.units)
        install(result, basicIndex, IntArray(n) { -1 })
        return true
    }

    private fun build(basicIndex: IntArray, proposedOrder: SymbolicLu?): LuBuildResult {
        var selectionUnits = 0L
        var entries = 0
        if (n in 1..denseDimensionLimit) {
            for (column in basicIndex) {
                source.forEachInColumn(column) { _, value ->
                    selectionUnits++
                    if (value != 0.0) entries++
                }
            }
        }
        var dense: LuBuildResult.Rejected? = null
        if (policy.maxEntries == Long.MAX_VALUE && policy.maxWork == Long.MAX_VALUE &&
            n in 1..denseDimensionLimit && entries > n && entries.toDouble() >= denseMinimumDensity * n * n) {
            val owner = denseBuilder ?: DenseBasisFactors(source).also {
                denseBuilder = it
                selectionUnits += n.toLong() * n + 3L * n
            }
            val result = owner.build(basicIndex, policy)
            if (result is LuBuildResult.Built) {
                return LuBuildResult.Built(
                    result.factors, result.work, result.report.copy(selectionUnits = selectionUnits),
                )
            }
            dense = result as LuBuildResult.Rejected
        }
        val sparse = builder.build(basicIndex, IntArray(n) { -1 }, policy, proposedOrder)
        val report = sparse.report.copy(denseRejectedWork = dense?.work, selectionUnits = selectionUnits)
        return when (sparse) {
            is LuBuildResult.Built -> LuBuildResult.Built(sparse.factors, sparse.work, report)
            is LuBuildResult.Rejected -> LuBuildResult.Rejected(sparse.reason, sparse.work, report)
        }
    }

    @Suppress("TooGenericExceptionCaught")
    override fun refactorizeRepairing(basicIndex: IntArray, control: BasisRepairControl): BasisRepair? {
        requireOpen()
        validateBasis(basicIndex)
        val requested = basicIndex.copyOf()
        val proposed = retainedOrder.takeIf { reusePivotOrder }
        invalidate()
        repairActive = true
        operationMeter.attempt(BasisOperationKind.REPAIR)
        val attempt = RepairAttempt(control, requested, proposed)
        var successful = false
        var primary: Throwable? = null
        var result: BasisRepair? = null
        try {
            result = attempt.run()
            successful = result != null
        } catch (failure: Throwable) {
            primary = failure
            control.charge(0, complete = false)
        } finally {
            try {
                attempt.close()
            } catch (cleanup: Throwable) {
                successful = false
                control.charge(0, complete = false)
                if (primary != null) primary.addSuppressed(cleanup) else primary = cleanup
            } finally {
                repairActive = false
                if (!successful) invalidate()
                workMeter.reset(if (successful) attempt.report else attempt.builds.report(false))
                when {
                    successful -> operationMeter.success(BasisOperationKind.REPAIR, attempt.repairUnits)
                    control.accountingComplete -> operationMeter.decline(BasisOperationKind.REPAIR, attempt.repairUnits)
                    else -> operationMeter.declineUnknown(BasisOperationKind.REPAIR, attempt.repairUnits)
                }
            }
        }
        primary?.let { throw it }
        return result
    }

    private inner class RepairAttempt(
        private val control: BasisRepairControl,
        private val requested: IntArray,
        private val proposed: SymbolicLu?,
    ) {
        val builds = BasisBuildAccumulator(BasisBuildKind.REPAIR)
        var report: BasisBuildWork? = null
            private set
        var repairUnits = 0L
            private set
        private var scratch: KotlinBasisSolver? = null

        fun run(): BasisRepair? {
            charge(requested.size.toLong())
            if (!control.check()) return null
            val owner = KotlinBasisSolver(source, policy, updateLimit, fillFactor, densityThreshold, reusePivotOrder)
            scratch = owner
            charge(2L * (sourcePointers.size.toLong() + sourceRows.size + sourceValues.size) + 6L * n + 2)
            if (!control.check()) return null
            val repairedColumns = IntArray(n) { -1 }
            val repairedUnits = IntArray(n) { it }
            charge(2L * n)
            val initial = build(owner, repairedColumns, repairedUnits, proposed) ?: return null
            owner.install(initial, repairedColumns, repairedUnits)
            charge(4L * n + cacheCopyUnits(initial.factors))
            val spike = IndexedVector(n)
            charge(3L * n)
            var unitsRemaining = n
            for (requestedSlot in requested.indices) {
                if (unitsRemaining == 0) break
                if (!control.check()) return null
                val entering = requested[requestedSlot]
                if (!scatter(spike, entering)) return null
                if (!control.check()) return null
                if (!solve(owner, spike)) return null
                val candidates = candidates(spike, repairedUnits, requestedSlot) ?: return null
                for (slot in candidates) {
                    if (!control.check()) return null
                    val update = update(owner, slot, entering, spike)
                    if (!control.check()) return null
                    if (update == BasisUpdate.SINGULAR) continue
                    repairedColumns[slot] = entering
                    repairedUnits[slot] = -1
                    unitsRemaining--
                    charge(2)
                    if (update == BasisUpdate.REFACTORIZE) {
                        val rebuilt = build(owner, repairedColumns, repairedUnits, owner.retainedOrder) ?: return null
                        owner.install(rebuilt, repairedColumns, repairedUnits)
                        charge(4L * n + cacheCopyUnits(rebuilt.factors))
                    }
                    break
                }
            }
            val final = build(
                this@KotlinBasisSolver,
                repairedColumns,
                repairedUnits,
                owner.retainedOrder,
            ) ?: return null
            val result = BasisRepair(repairedColumns, repairedUnits)
            val installed = BasisSolveCache(final.factors, densityThreshold, reachWorkspace = reachWorkspace)
            val installedColumns = repairedColumns.copyOf()
            val installedUnits = repairedUnits.copyOf()
            val installedOrder = SymbolicLu(
                final.factors.symbolic.rowOrder.copyOf(),
                final.factors.symbolic.columnOrder.copyOf(),
            )
            charge(6L * n + cacheCopyUnits(final.factors))
            close()
            report = builds.report(true, final.report)
            if (!control.check()) {
                report = builds.report(false)
                return null
            }
            cache = installed
            columns = installedColumns
            unitRows = installedUnits
            retainedOrder = installedOrder
            retainedOrderColumns = installedColumns.copyOf()
            singular = false
            generation++
            return result
        }

        private fun scatter(spike: IndexedVector, entering: Int): Boolean {
            val start = sourcePointers[entering]
            val end = sourcePointers[entering + 1]
            for (at in start until end) {
                if (at % 128 == 0 && !control.check()) return false
                charge(1)
                if (!sourceValues[at].isFinite()) return false
            }
            if (!control.check()) return false
            val previous = spike.count
            spike.scatterColumn(source, entering)
            charge(previous.toLong() + end - start)
            return control.check()
        }

        private fun cacheCopyUnits(factors: LuFactors): Long =
            4L * (n.toLong() + 1) + 2L * (factors.lower.nnz.toLong() + factors.upper.nnz) + 37L * n + 3

        private fun build(
            owner: KotlinBasisSolver,
            columns: IntArray,
            units: IntArray,
            order: SymbolicLu?,
        ): LuBuildResult.Built? {
            if (!control.check()) return null
            val result = owner.builder.build(columns, units, policy, order.takeIf { reusePivotOrder })
            builds.add(result.report)
            charge(result.report.units)
            if (!control.check()) return null
            return result as? LuBuildResult.Built
        }

        private fun candidates(spike: IndexedVector, units: IntArray, requestedSlot: Int): List<Int>? {
            val candidates = mutableListOf<Int>()
            var maximum = 0.0
            for (slot in 0 until n) {
                if (slot % 128 == 0 && !control.check()) return null
                val value = abs(spike[slot])
                charge(1)
                if (!value.isFinite()) return null
                if (units[slot] >= 0 && value > 0.0 && value >= policy.absoluteTolerance) {
                    candidates.add(slot)
                    maximum = max(maximum, value)
                }
            }
            if (!control.check()) return null
            var comparisons = 0
            try {
                candidates.sortWith { left, right ->
                    charge(1)
                    if (++comparisons % 128 == 0 && !control.check()) throw RepairStopped()
                    val magnitude = abs(spike[right]).compareTo(abs(spike[left]))
                    if (magnitude != 0) {
                        magnitude
                    } else {
                        ((left - requestedSlot + n) % n).compareTo((right - requestedSlot + n) % n)
                    }
                }
            } catch (_: RepairStopped) {
                return null
            }
            var retained = 0
            for (slot in candidates) {
                if (retained % 128 == 0 && !control.check()) return null
                charge(1)
                if (abs(spike[slot]) < policy.relativeThreshold * maximum) break
                retained++
            }
            return candidates.subList(0, retained)
        }

        @Suppress("TooGenericExceptionCaught")
        private fun solve(owner: KotlinBasisSolver, spike: IndexedVector): Boolean {
            operationMeter.attempt(BasisOperationKind.FTRAN)
            val before = owner.basisOperationWork
            var successful = false
            try {
                owner.ftran(spike, 0.0)
                successful = true
            } finally {
                recordKernel(before, owner.basisOperationWork, BasisOperationKind.FTRAN, successful)
            }
            return control.check()
        }

        private fun update(owner: KotlinBasisSolver, slot: Int, entering: Int, spike: IndexedVector): BasisUpdate {
            operationMeter.attempt(BasisOperationKind.UPDATE)
            val before = owner.basisOperationWork
            var successful = false
            try {
                return owner.update(slot, entering, spike, spike).also { successful = it != BasisUpdate.SINGULAR }
            } finally {
                recordKernel(before, owner.basisOperationWork, BasisOperationKind.UPDATE, successful)
            }
        }

        private fun recordKernel(
            before: BasisOperationWork,
            after: BasisOperationWork,
            kind: BasisOperationKind,
            successful: Boolean,
        ) {
            val monotonic = after.units >= before.units
            val units = if (monotonic) after.units - before.units else 0
            val complete = monotonic && !before.saturated && !after.saturated && before.complete && after.complete
            control.chargeReported(units, complete)
            when {
                successful && complete -> operationMeter.success(kind, units)
                complete -> operationMeter.decline(kind, units)
                else -> operationMeter.declineUnknown(kind, units)
            }
        }

        private fun charge(units: Long) {
            repairUnits = saturatedAdd(repairUnits, units)
            control.chargeReported(units)
        }

        fun close() {
            val owner = scratch ?: return
            scratch = null
            val entries = owner.solveWorkspace.count.toLong() + owner.mapped.count
            owner.close()
            charge(entries)
        }
    }

    private class RepairStopped : RuntimeException()

    override fun ftran(x: IndexedVector, expectedDensity: Double) =
        solve(x, expectedDensity, transpose = false, retainIntermediate = x.retainForUpdate)

    override fun btran(x: IndexedVector, expectedDensity: Double) = solve(x, expectedDensity, transpose = true)

    // The flip density hint normally depends on the completed spike. Keep the unmodified RHS
    // until join so a missed prediction can use exactly the serial triangular traversal.
    fun pairedFtran(
        scope: ExecutionScope,
        spike: IndexedVector,
        density: Double,
        flip: IndexedVector,
    ): Long {
        requireOpen()
        require(spike !== flip && !flip.retainForUpdate && flip.size == n && flip.count > 0)
        val current = checkNotNull(cache)
        val scratch = secondWorkspace
        val reader = current.reader(densityThreshold, secondReach)
        val hint = max(density, flip.density)
        var result: BasisSolveWork? = null
        var declined: BasisArithmeticException? = null
        scope.forkJoin(2) { lane ->
            try {
                if (lane == 0) ftran(spike, density) else result = reader.forward(scratch, flip, hint)
            } catch (failure: BasisArithmeticException) {
                // A numerical decline is recoverable by the simplex, not a scope failure.
                if (lane == 0) declined = failure
            }
        }
        declined?.let { throw it }
        val spikeUnits = checkNotNull(lastSolveWork).units
        val actual = max(spike.density, flip.density)
        val completed = result
        if (completed == null || (hint <= densityThreshold) != (actual <= densityThreshold)) {
            ftran(flip, actual)
        } else {
            recordSolveAttempt(false)
            scratch.write(flip, current.factors.symbolic.columnOrder)
            val measured = completed.copy(outputSupport = flip.count)
            lastSolveWork = measured
            recordSolveSuccess(false, measured.units)
        }
        return spikeUnits
    }

    @Suppress("LongMethod", "CyclomaticComplexMethod")
    private fun solve(
        x: IndexedVector,
        expectedDensity: Double,
        transpose: Boolean,
        retainIntermediate: Boolean = false,
    ) {
        requireOpen()
        val current = checkNotNull(cache) { "basis has no usable factors" }
        require(x.size == n)
        require(expectedDensity.isFinite() && expectedDensity in 0.0..1.0)
        lastSolveWork = null
        if (retainIntermediate) clearRetainedSpike()
        recordSolveAttempt(transpose)
        if (x.count == 0) {
            val empty = TriangularSolveWork(true, 0, 0L, 0, 0L)
            lastSolveWork = BasisSolveWork(empty, empty, 0L, 0)
            recordSolveSuccess(transpose, 0L)
            return
        }
        var successful = false
        var completedUnits = 0L
        var activeSolve: HyperSparseSolve? = null
        var transformStarted = false
        try {
            val symbolic = current.factors.symbolic
            val initial = if (transpose) current.upperTranspose else current.lower
            val closing = if (transpose) current.lowerTranspose else current.upper
            solveWorkspace.load(x, if (transpose) symbolic.columnPosition else symbolic.rowPosition)
            activeSolve = initial
            val first = initial.solve(solveWorkspace, expectedDensity)
            completedUnits = saturatedAdd(completedUnits, first.units)
            activeSolve = null
            transformStarted = true
            val transformEntries =
                if (transpose) current.ft.backward(solveWorkspace) else current.ft.forward(solveWorkspace)
            completedUnits = saturatedAdd(completedUnits, transformEntries)
            transformStarted = false
            if (retainIntermediate) retainedSpikeW.copyFrom(solveWorkspace)
            activeSolve = closing
            val second = closing.solve(solveWorkspace, expectedDensity)
            completedUnits = saturatedAdd(completedUnits, second.units)
            activeSolve = null
            solveWorkspace.write(x, if (transpose) symbolic.rowOrder else symbolic.columnOrder)
            if (retainIntermediate) {
                retainedSpikeGeneration = generation
                retainedSpikeVector = x
                retainedSpikeVersion = x.version
            }
            lastSolveWork = BasisSolveWork(first, second, transformEntries, x.count)
            recordSolveSuccess(transpose, checkNotNull(lastSolveWork).units)
            successful = true
        } finally {
            if (!successful) {
                if (retainIntermediate) clearRetainedSpike()
                val triangularUnits = activeSolve?.lastWork?.units ?: 0
                val transformUnits = if (transformStarted) current.ft.lastSolveEntries else 0
                workMeter.solveDecline(
                    transpose,
                    saturatedAdd(completedUnits, saturatedAdd(triangularUnits, transformUnits)),
                )
                operationMeter.declineUnknown(
                    if (transpose) BasisOperationKind.BTRAN else BasisOperationKind.FTRAN,
                    saturatedAdd(completedUnits, saturatedAdd(triangularUnits, transformUnits)),
                )
            }
        }
    }

    override fun update(pivotRow: Int, entering: Int, spike: IndexedVector, pivotEta: IndexedVector?): BasisUpdate {
        requireOpen()
        require(pivotRow in 0 until n && entering in 0 until source.cols)
        require(spike.size == n && (pivotEta == null || pivotEta.size == n))
        workMeter.updateAttempt()
        operationMeter.attempt(BasisOperationKind.UPDATE)
        val current = cache ?: return declineUpdate(1)
        val pivot = spike[pivotRow]
        if (!pivot.isFinite() || pivot == 0.0 || abs(pivot) < policy.absoluteTolerance) return declineUpdate(1)
        var usable = (1.0 / pivot).isFinite()
        spike.forEachStored { _, value ->
            if (!value.isFinite()) usable = false
            if (value != 0.0) {
                val ratio = value / pivot
                if (!ratio.isFinite() || ratio == 0.0) usable = false
            }
        }
        val validationUnits = saturatedAdd(1, spike.count.toLong())
        if (!usable) return declineUpdate(validationUnits)
        val reusePrecomputed = retainedSpikeGeneration == generation &&
            retainedSpikeVector === spike &&
            retainedSpikeVersion == spike.version
        val pivotLabel = current.factors.symbolic.columnPosition[pivotRow]
        val updated = try {
            if (reusePrecomputed) {
                current.ft.updateWithPrecomputedColumn(pivotLabel, retainedSpikeW, policy.absoluteTolerance)
            } else {
                mapped.load(spike, current.factors.symbolic.columnPosition)
                current.ft.update(pivotLabel, mapped, policy.absoluteTolerance)
            }
        } catch (failure: BasisArithmeticException) {
            clearRetainedSpike()
            val units = saturatedAdd(validationUnits, current.ft.lastUpdateWork?.units ?: 0)
            workMeter.updateDecline(units)
            operationMeter.declineUnknown(BasisOperationKind.UPDATE, units)
            throw failure
        }
        clearRetainedSpike()
        if (!updated) {
            val attemptedUnits = current.ft.lastUpdateWork?.units ?: 0
            return declineUpdate(saturatedAdd(validationUnits, attemptedUnits))
        }
        columns[pivotRow] = entering
        unitRows[pivotRow] = -1
        generation++
        val updateUnits = saturatedAdd(validationUnits, checkNotNull(current.ft.lastUpdateWork).units)
        workMeter.updateSuccess(updateUnits)
        operationMeter.success(BasisOperationKind.UPDATE, updateUnits)
        return if (current.ft.updateCount >= updateLimit || current.ft.fillAdvice(fillFactor)) {
            BasisUpdate.REFACTORIZE
        } else {
            BasisUpdate.APPLIED
        }
    }

    internal val lastUpdateWork: ForrestTomlinWork? get() = cache?.ft?.lastUpdateWork

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    override fun solveQuality(rhs: DoubleArray, solution: IndexedVector, transpose: Boolean): BasisSolveQuality {
        requireOpen()
        checkNotNull(cache) { "basis has no usable factors" }
        require(rhs.size == n && solution.size == n)
        val product = qualityProduct
        product.fill(0.0)
        if (transpose) {
            if (solution.count > 0) {
                for (j in 0 until n) {
                    val unitRow = unitRows[j]
                    if (unitRow >= 0) {
                        product[j] = solution[unitRow]
                    } else {
                        product[j] = solution.dot(source, columns[j])
                    }
                }
            }
        } else {
            solution.forEachStored { j, xj ->
                if (!xj.isFinite()) {
                    return BasisSolveQuality(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
                }
                if (xj != 0.0) {
                    val unitRow = unitRows[j]
                    if (unitRow >= 0) {
                        product[unitRow] += xj
                    } else {
                        source.axpyColumn(xj, columns[j], product)
                    }
                }
            }
        }
        var residual = 0.0
        var scale = 1.0
        for (i in 0 until n) {
            if (!product[i].isFinite() || !rhs[i].isFinite() || !solution[i].isFinite()) {
                return BasisSolveQuality(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
            }
            residual = max(residual, abs(product[i] - rhs[i]))
            scale = max(scale, max(abs(product[i]), abs(rhs[i])))
        }
        return BasisSolveQuality(residual, residual / scale)
    }

    override val factorCopy: BasisFactorCopy?
        get() = cache?.takeIf { !closed && !singular && !repairActive }?.let { FactorCopy(it, generation) }

    private inner class FactorCopy(private val observed: BasisSolveCache, private val version: Long) : BasisFactorCopy {
        override val dimension: Int = n
        override val entries: Long = observed.factors.lower.nnz.toLong() +
            observed.ft.upperEntries + observed.ft.transformEntries
        override val additionalWork: Long = 56L * n +
            2L * (observed.factors.lower.nnz.toLong() + observed.factors.upper.nnz) +
            4L * observed.ft.updateCount + 64L

        override fun create(
            columns: IntArray,
            unitRows: IntArray,
            policy: LuPivotPolicy,
            work: Long,
        ): BasisSolver? {
            fun valid(): Boolean = !policy.cancelled() && !closed && !singular && !repairActive &&
                generation == version && cache === observed
            if (work < additionalWork || policy.maxEntries < entries || !valid()) return null
            if (!columns.contentEquals(this@KotlinBasisSolver.columns) ||
                !unitRows.contentEquals(this@KotlinBasisSolver.unitRows)
            ) return null
            val copied = KotlinBasisSolver(ownedSource,
                this@KotlinBasisSolver.policy.copy(
                    maxEntries = minOf(this@KotlinBasisSolver.policy.maxEntries, policy.maxEntries),
                    maxWork = minOf(this@KotlinBasisSolver.policy.maxWork, policy.maxWork),
                    cancelled = policy.cancelled),
                updateLimit, fillFactor, densityThreshold, reusePivotOrder, denseDimensionLimit, denseMinimumDensity,
                retainedBuilder = builder.fork())
            var published = false
            try {
                val factors = observed.factors
                val ft = observed.ft.fork { !valid() } ?: return null
                copied.cache = BasisSolveCache(factors, densityThreshold, ft, copied.reachWorkspace)
                copied.columns = this@KotlinBasisSolver.columns.copyOf()
                copied.unitRows = this@KotlinBasisSolver.unitRows.copyOf()
                copied.retainedOrder = factors.symbolic
                copied.retainedOrderColumns = this@KotlinBasisSolver.retainedOrderColumns.copyOf()
                copied.singular = false
                if (!valid()) return null
                published = true
                return copied
            } finally {
                if (!published) copied.close()
            }
        }
    }

    override fun ordering(): BasisOrdering? {
        check(!repairActive) { "basis repair is active" }
        if (closed || singular) return null
        val current = cache ?: return null
        // FT transforms change the source elimination problem; their triangular labels are not LU pivots.
        if (current.ft.updateCount != 0 || !columns.contentEquals(current.factors.basisColumns) ||
            !unitRows.contentEquals(current.factors.basisUnitRows)
        ) {
            return null
        }
        return BasisOrdering(
            columns,
            unitRows,
            current.factors.symbolic.rowOrder,
            current.factors.symbolic.columnOrder,
        )
    }

    override fun close() {
        check(!repairActive) { "basis repair is active" }
        if (closed) return
        closed = true
        generation++
        denseBuilder = null
        cache = null
        columns = IntArray(0)
        unitRows = IntArray(0)
        retainedOrder = null
        retainedOrderColumns = IntArray(0)
        clearRetainedSpike()
        solveWorkspace.clear()
        mapped.clear()
        lastSolveWork = null
        workMeter.reset(null)
    }

    private fun validateBasis(basicIndex: IntArray) =
        require(basicIndex.size == n && basicIndex.all { it in 0 until source.cols })

    private fun shouldReuseOrder(basicIndex: IntArray): Boolean {
        if (n < REUSED_ORDER_MIN_BASIS_DIM || retainedOrderColumns.size != n) return true
        // After more than a handful of basis column swaps on a non-tiny basis, replaying the exact prior
        // pivot sequence almost always fails mid-elimination and doubles refactorization cost.
        var changed = 0
        for (i in 0 until n) {
            if (basicIndex[i] != retainedOrderColumns[i] && ++changed > MAX_REUSED_ORDER_COLUMN_CHANGES) {
                return false
            }
        }
        return true
    }

    private fun clearRetainedSpike() {
        retainedSpikeGeneration = -1L
        retainedSpikeVector = null
        retainedSpikeVersion = -1L
        retainedSpikeW.clear()
    }

    private fun invalidate() {
        generation++
        cache = null
        singular = true
        columns = IntArray(0)
        unitRows = IntArray(0)
        clearRetainedSpike()
        lastSolveWork = null
        workMeter.reset(null)
    }

    private fun install(result: LuBuildResult.Built, columns: IntArray, unitRows: IntArray) {
        cache = BasisSolveCache(result.factors, densityThreshold, reachWorkspace = reachWorkspace)
        this.columns = columns.copyOf()
        this.unitRows = unitRows.copyOf()
        retainedOrder = SymbolicLu(
            result.factors.symbolic.rowOrder.copyOf(),
            result.factors.symbolic.columnOrder.copyOf(),
        )
        retainedOrderColumns = this.columns.copyOf()
        singular = false
        generation++
    }

    private fun recordSolveAttempt(transpose: Boolean) {
        workMeter.solveAttempt(transpose)
        operationMeter.attempt(if (transpose) BasisOperationKind.BTRAN else BasisOperationKind.FTRAN)
    }

    private fun recordSolveSuccess(transpose: Boolean, units: Long) {
        workMeter.solveSuccess(transpose, units)
        operationMeter.success(if (transpose) BasisOperationKind.BTRAN else BasisOperationKind.FTRAN, units)
    }

    private fun declineUpdate(units: Long): BasisUpdate {
        workMeter.updateDecline(units)
        operationMeter.decline(BasisOperationKind.UPDATE, units)
        return BasisUpdate.SINGULAR
    }

    private fun requireOpen() {
        check(!closed) { "basis solver is closed" }
        check(!repairActive) { "basis repair is active" }
    }
}

internal class BasisSolveCache(
    val factors: LuFactors,
    threshold: Double,
    val ft: ForrestTomlinFactors = ForrestTomlinFactors(factors),
    reachWorkspace: BasisReachWorkspace = BasisReachWorkspace(factors.lower.rows),
) {
    val lower = HyperSparseSolve(factors.lower, lower = true, unitDiagonal = true, threshold, reachWorkspace)
    val upper = HyperSparseSolve(ft.upper, lower = false, unitDiagonal = false, threshold, reachWorkspace)
    val lowerTranspose = HyperSparseSolve(factors.lowerTranspose, lower = false, unitDiagonal = true, threshold,
        reachWorkspace)
    val upperTranspose = HyperSparseSolve(ft.transpose, lower = true, unitDiagonal = false, threshold, reachWorkspace)

    private var second: ForwardReader? = null

    fun reader(threshold: Double, reach: BasisReachWorkspace): ForwardReader =
        second ?: ForwardReader(this, threshold, reach).also { second = it }
}

internal class ForwardReader(private val cache: BasisSolveCache, threshold: Double, reach: BasisReachWorkspace) {
    private val lower = HyperSparseSolve(cache.factors.lower, true, true, threshold, reach)
    private val upper = HyperSparseSolve(cache.ft.upper, false, false, threshold, reach)

    fun forward(work: BasisWorkspace, rhs: IndexedVector, density: Double): BasisSolveWork {
        work.load(rhs, cache.factors.symbolic.rowPosition)
        val first = lower.solve(work, density)
        val entries = cache.ft.forwardReadOnly(work)
        val second = upper.solve(work, density)
        work.requireFinite()
        return BasisSolveWork(first, second, entries, 0)
    }
}

package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.ceil
import kotlin.math.ulp

private const val CHECKPOINT_BYTES_PER_WORK = 16L

internal data class LpDirectionalGain(val down: Double, val up: Double)

internal data class LpProbeBranch(val column: Int, val split: Long, val upper: Boolean)

internal class LpPaidBranchBound(
    val branch: LpProbeBranch,
    private val source: ExactLpModel,
    val bound: CertifiedLpBound,
) {
    fun match(current: ExactLpModel, stop: ExecutionControl, pay: (Long) -> Boolean): Boolean {
        if (source.n != current.n || source.m != current.m || stop()) return false
        val work = source.numVars.toLong() * 4L + source.m * 2L +
            (0 until source.n).sumOf { source.columnEntries(it).size.toLong() }
        return pay(work) && current.sameAuthority(source) && !stop()
    }
}

internal class LpProbeGainSample(val candidate: Int, val gain: LpDirectionalGain, val checked: Boolean)

internal class LpProbeFirstChild(val candidate: Int, val upper: Boolean, val gain: Double)

internal data class LpDirectionalValues(val down: Double, val up: Double)

internal data class LpProbeSource(val model: LpModel, val basis: Basis)

internal enum class LpProbeDecline {
    CANCELLED,
    ALLOWANCE,
    OWNER,
    BUSY,
    STALE_POINT,
    NO_OPTIMUM,
    NO_POINT,
    SPLIT,
    CHILD,
}

internal enum class LpProbeChildFailure { RESULT, OBJECTIVE, GAIN, NEGATIVE_GAIN }

internal enum class LpProbeReuse { INDEPENDENT, IDENTITY, SCALED }

internal enum class LpProbePreparationStop { WORKSPACE, SCALARS, FACTORS }

internal data class LpProbePreflight(
    val workspaceWork: Long,
    val scalarWork: Long,
    val offeredWork: Long,
    val reuse: LpProbeReuse,
    val ownerReused: Boolean,
    val stop: LpProbePreparationStop?,
    val factorCopyWork: Long = 0L,
    val factorCopyEntries: Long = 0L,
    val sourceCopyWorkSaved: Long = 0L,
    val parentValueWork: Long = 0L,
    val siblingProjectionFloor: Long = 0L,
    val remainingChildren: Int = 0,
    val upper: Boolean = false,
    val checkpointAdmissionWork: Long = 0L,
)

internal data class LpProbeNumerical(
    val workAllowance: Long,
    val entryLimit: Long,
    val termination: LpFloatTermination?,
    val pivots: Int,
    val basisBuildWork: Long,
    val basisBuildDeclines: Long,
    val factorEntriesBuilt: Long,
    val orderHint: Boolean = false,
    val lastBuildOrderReused: Long = 0L,
    val lastBuildOrderFallbacks: Long = 0L,
    val factorCopy: Boolean = false,
    val copiedFactorEntries: Long = 0L,
    val parentValues: Boolean = false,
    val basisSolveWork: Map<SimplexBasisOperation, Long> = emptyMap(),
    val parentPrices: Boolean = false,
    val pricingWork: LpProbePricingWork,
)

internal data class LpProbePricingWork(
    val storageRequested: Long,
    val storagePaid: Long,
    val enteringFtranRequested: Long,
    val storagePivot: Int?,
    val refusedWork: Long,
    val refusedBasisOperation: SimplexBasisOperation?,
    val fundedPivotalWork: Long,
    val fundedEnteringWork: Long,
    val dualLoopWork: Long,
    val beforeSpikeWork: Long,
    val checkpointStoppedWork: Long,
    val checkpointSnapshotWork: Long,
)

internal data class LpProbeParentValues(
    val cacheAvailable: Boolean,
    val basicCandidates: Int,
    val pricedCandidates: Int,
    val displacedCandidates: Int,
    val pricedBasics: Int,
    val basisSolveWork: Long,
    val captureWork: Long,
)

internal class LpProbeCheckpointReceipt(
    val outcome: String, val work: Long, val integerTrace: IntegerCheckpointTrace? = null,
    val basisWork: Long = 0L,
    val reconstruction: ReconstructionMetrics? = null,
    val checkedMinimizingBound: BigFraction? = null,
    val portableBound: LpPaidBranchBound? = null,
)

internal data class LpProbeMetrics(
    val preparationWork: Long,
    val solveWork: Long,
    val completed: Int,
    val decline: LpProbeDecline? = null,
    val preflight: LpProbePreflight? = null,
    val numerical: LpProbeNumerical? = null,
    val gainSample: LpProbeGainSample? = null,
    val checkpointWork: Long = 0L,
    val checkpointGain: Boolean = false,
    val fixedPointCheckpoint: LpProbeCheckpointReceipt? = null,
    val rationalCheckpoint: LpProbeCheckpointReceipt? = null,
    val checkpointTarget: Long = 0L,
    val childFailure: LpProbeChildFailure? = null,
    val rejectedGainUlps: Long = 0L,
    val roundoffGain: Boolean = false,
    val firstChild: LpProbeFirstChild? = null,
    val allocationMeasuredWork: Long = 0L,
    val measuredAllocation: Long = 0L,
    val parentValues: LpProbeParentValues? = null,
) {
    val work: Long get() = preparationWork + minOf(solveWork, Long.MAX_VALUE - preparationWork)
}

internal interface LpDirectionalProbeSolver {
    fun directionalGains(
        pointModel: LpModel,
        columns: IntArray,
        splits: LongArray,
        allowance: Long,
        token: ExecutionControl,
        roundoffUlps: Int = 0,
        checkedReference: BigFraction? = null,
        observe: (LpProbeMetrics) -> Unit,
    ): List<LpDirectionalGain>?

    fun directionalGain(
        pointModel: LpModel,
        branch: LpProbeBranch,
        allowance: Long,
        token: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
    ): Double?
}

internal interface LpDirectionalValueSolver {
    fun directionalValues(
        source: LpProbeSource,
        columns: IntArray,
        splits: LongArray,
        allowance: Long,
        token: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
    ): List<LpDirectionalValues>?
}

internal class LpDirectionalProbes(
    private val state: LpExactState,
    private val warm: Basis,
    private val parentObjective: Double? = null,
    private val sourceView: LpScalingView? = null,
    private val orderPreparation: Long = 0L,
    private val factorPreparation: Long = 0L,
    private val factorEntries: Long = 0L,
    private val factorEntryLimit: Long = Long.MAX_VALUE,
    private val sharedBasisSource: Boolean = false,
    private val parentValuePreparation: Long = 0L,
    private val preferUp: BooleanArray? = null,
    private val factory: (LpModel, Long, Long, LpScalingView?) -> RevisedSimplex,
) {
    init {
        require(sourceView == null || sourceView.source.exactState === state)
        require(orderPreparation >= 0L)
        require(factorPreparation >= 0L && factorEntries >= 0L && factorEntryLimit >= 0L)
        require(!sharedBasisSource || (sourceView != null && factorPreparation > 0L))
        require(parentValuePreparation >= 0L && (parentValuePreparation == 0L || factorPreparation > 0L))
    }

    fun run(
        columns: IntArray,
        splits: LongArray,
        allowance: Long,
        token: ExecutionControl,
        roundoffUlps: Int = 0,
        checkedReference: BigFraction? = null,
        observe: (LpProbeMetrics) -> Unit,
    ): List<LpDirectionalGain>? {
        val reference = parentObjective ?: run {
            observe(LpProbeMetrics(0L, 0L, 0, LpProbeDecline.NO_OPTIMUM))
            return null
        }
        require(roundoffUlps >= 0)
        return queryPairs(columns, splits, allowance, token, observe, ResultMapping(
            value = { objective ->
                val gain = objective - reference
                if (!gain.isFinite()) null
                else if (gain >= 0.0) gain
                else if (roundoffUlps == 0) null
                else {
                    val roundoff = roundoffUlps * maxOf(reference.ulp, objective.ulp)
                    // A conservative reference score uses the full allowance.
                    roundoff.takeIf { -gain <= it }
                }
            },
            pair = ::LpDirectionalGain,
            gainSample = { index, gain -> LpProbeGainSample(index, gain, checkedReference != null) },
            reportFirstChild = roundoffUlps == 0, checkedReference = checkedReference))
    }

    fun runSide(
        branch: LpProbeBranch,
        allowance: Long,
        token: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
    ): Double? {
        val reference = parentObjective ?: run {
            observe(LpProbeMetrics(0L, 0L, 0, LpProbeDecline.NO_OPTIMUM))
            return null
        }
        return query(intArrayOf(branch.column), longArrayOf(branch.split), allowance, token, observe,
            children = 1) { budget ->
            val endpoint = if (branch.upper) branch.split else branch.split + 1L
            val gain = childValue(branch.column, endpoint, branch.upper, budget, token, reference) { objective ->
                (objective - reference).takeIf { it.isFinite() && it >= 0.0 }
            } ?: return@query null
            budget.publish(observe)
            gain
        }
    }

    fun runValues(
        columns: IntArray,
        splits: LongArray,
        allowance: Long,
        token: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
    ): List<LpDirectionalValues>? = queryPairs(columns, splits, allowance, token, observe,
        ResultMapping(value = { objective -> objective.takeIf { it.isFinite() } }, pair = ::LpDirectionalValues))

    private class ResultMapping<T>(
        val value: (Double) -> Double?,
        val pair: (Double, Double) -> T,
        val gainSample: ((Int, T) -> LpProbeGainSample)? = null,
        val checkedReference: BigFraction? = null,
        val reportFirstChild: Boolean = false,
    )

    private fun <T> queryPairs(
        columns: IntArray,
        splits: LongArray,
        allowance: Long,
        token: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
        mapping: ResultMapping<T>,
    ): List<T>? = query(columns, splits, allowance, token, observe, children = 2 * columns.size) { budget ->
        val results = ArrayList<T>(columns.size)
        for (index in columns.indices) {
            val downFirst = preferUp?.get(index) != true
            val floor = splits[index]
            val ceil = floor + 1L
            val checkpoint = parentObjective.takeIf {
                mapping.reportFirstChild && index == 0 && (columns.size == 2 || mapping.checkedReference != null)
            }
            val first = childValue(columns[index], if (downFirst) floor else ceil,
                downFirst, budget, token, checkpointReference = checkpoint, checkedReference = mapping.checkedReference,
                value = mapping.value)
                ?: return@query null
            budget.publish(observe)
            if (mapping.reportFirstChild) budget.rememberFirstChild(index, downFirst, first)
            val second = childValue(columns[index], if (downFirst) ceil else floor,
                !downFirst, budget, token, checkedReference = mapping.checkedReference, value = mapping.value)
                ?: return@query null
            budget.clearFirstChild()
            val pair = if (downFirst) mapping.pair(first, second) else mapping.pair(second, first)
            budget.publish(observe, mapping.gainSample?.invoke(index, pair))
            results.add(pair)
        }
        results
    }

    private fun <T> query(
        columns: IntArray,
        splits: LongArray,
        allowance: Long,
        token: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
        children: Int,
        solve: (ProbeSession) -> T?,
    ): T? {
        val decline = when {
            token() -> LpProbeDecline.CANCELLED
            allowance <= 0L -> LpProbeDecline.ALLOWANCE
            columns.isEmpty() || columns.size > 2 || columns.size != splits.size ||
                columns.any { it !in 0 until state.model.n } || splits.any { it == Long.MAX_VALUE } ||
                (columns.size == 2 && columns[0] == columns[1]) -> LpProbeDecline.SPLIT
            else -> null
        }
        if (decline != null) {
            observe(LpProbeMetrics(0L, 0L, 0, decline))
            return null
        }
        val budget = ProbeSession(allowance, children, recordAllocation = parentObjective != null)
        try {
            budget.use {
                val result = solve(budget) ?: return null
                if (token()) {
                    budget.decline = LpProbeDecline.CANCELLED
                    return null
                }
                return result
            }
        } catch (_: LpProjectionStop) {
            budget.decline = if (token()) LpProbeDecline.CANCELLED else LpProbeDecline.ALLOWANCE
            return null
        } catch (_: BasisArithmeticException) {
            budget.decline = LpProbeDecline.CHILD
            return null
        } catch (_: ArithmeticException) {
            budget.decline = LpProbeDecline.CHILD
            return null
        } finally {
            budget.publish(observe)
        }
    }

    private fun childValue(
        column: Int,
        endpoint: Long,
        upper: Boolean,
        budget: ProbeSession,
        token: ExecutionControl,
        checkpointReference: Double? = null,
        checkedReference: BigFraction? = null,
        value: (Double) -> Double?,
    ): Double? {
        if (token()) return budget.stop(LpProbeDecline.CANCELLED)
        if (budget.remaining() <= 0L) return budget.stop(LpProbeDecline.ALLOWANCE)
        val available = budget.remaining()
        val projection = LpProjectionMeter(available,
            if (available > Long.MAX_VALUE / 16L) Long.MAX_VALUE else available * 16L, token)
        val child: LpModel?
        try {
            child = state.probeBound(column, upper, endpoint, projection)?.ownerWorkingModel(projection)
        } finally {
            budget.prepareMetered(projection.work, projection.allocation)
        }
        child ?: return budget.stop(LpProbeDecline.CHILD)
        val provedBranch = if (checkedReference == null) null else
            LpProbeBranch(column, if (upper) endpoint else endpoint - 1L, upper)
        val reusable = sourceView != null
        val existing = budget.owner
        val matrixEntries = (child.doubleView?.colPtr ?: child.csc.colPtr)[child.n].toLong() + child.m
        val sourceCopyWork = if (existing == null && reusable) 4L * matrixEntries else 0L
        val savedSourceWork = if (sharedBasisSource) sourceCopyWork else 0L
        // Retained private source snapshots eliminate both coefficient copies; scratch stays private and prepaid.
        val workspace = if (existing == null) {
            16L * child.numVars + 40L * child.m + 64L + orderPreparation + factorPreparation + parentValuePreparation +
                sourceCopyWork - savedSourceWork
        } else 0L
        val scaling = when {
            sourceView != null -> sourceView.refreshWorkBound(child)
            else -> LpScalingView.constructionWorkBound(child)
        }
        val preparationStop = when {
            workspace >= budget.remaining() -> LpProbePreparationStop.WORKSPACE
            scaling >= budget.remaining() - workspace -> LpProbePreparationStop.SCALARS
            existing == null && (factorEntries > factorEntryLimit ||
                factorEntries >= budget.remaining() - workspace - scaling) -> LpProbePreparationStop.FACTORS
            else -> null
        }
        val reuse = when {
            sourceView == null -> LpProbeReuse.INDEPENDENT
            sourceView.applied -> LpProbeReuse.SCALED
            else -> LpProbeReuse.IDENTITY
        }
        budget.preflight = LpProbePreflight(workspace, scaling, budget.remaining(), reuse,
            existing != null, preparationStop, if (existing == null) factorPreparation else 0L,
            if (existing == null) factorEntries else 0L, savedSourceWork,
            if (existing == null) parentValuePreparation else 0L,
            state.minimumProbeBoundWork(), budget.remainingChildren, upper,
            checkpointAdmissionWork = if (checkpointReference == null) 0L else matrixEntries + child.numVars)
        if (preparationStop != null) {
            budget.decline = LpProbeDecline.ALLOWANCE
            return null
        }
        budget.prepare(workspace)
        budget.prepare(scaling)
        val offered = budget.remaining()
        if (offered <= 0L) return budget.stop(LpProbeDecline.ALLOWANCE)
        val entries = if (existing == null) minOf(factorEntryLimit,
            maxOf(factorEntries, (offered + orderPreparation + factorPreparation) / budget.remainingChildren / 4L))
        else budget.entryLimit
        // Keep capacity for retiring factors after a stopped or cancelled solve.
        val availableSolve = offered - entries
        // A checkpoint needs room for both the transpose solve and a separate exact check.
        val fixedUnits = checkpointReference != null &&
            checkNotNull(child.exactState).model.objective.fixedCheckpointUnits
        val certifyReserve = if (checkpointReference == null) 0L
        else checkpointReserve(child, matrixEntries, availableSolve, fixedUnits, budget.remainingChildren > 1)
        val solveGrant = availableSolve - certifyReserve
        val checkpoint = if (certifyReserve > 0L) {
            val snapshot = if (fixedUnits) maxOf(solveGrant / 8L, matrixEntries + 2L * child.m) else solveGrant / 8L
            (solveGrant - maxOf(1L, snapshot)).coerceAtLeast(0L)
        } else 0L
        if (entries <= 0L || solveGrant <= 0L) return budget.stop(LpProbeDecline.ALLOWANCE)
        if (token()) return budget.stop(LpProbeDecline.CANCELLED)
        val solver = if (existing != null) {
            if (!existing.adoptProbe(child, requireNotNull(sourceView), token)) {
                return budget.stop(if (token()) LpProbeDecline.CANCELLED else LpProbeDecline.CHILD)
            }
            existing
        } else {
            val view = sourceView?.refresh(child)
            if (reusable && view == null) return budget.stop(LpProbeDecline.CHILD)
            factory(child, solveGrant, entries, view).also {
                if (reusable) {
                    budget.owner = it
                    budget.entryLimit = entries
                }
            }
        }
        solver.boundProbeWork(solveGrant, checkpoint, keepPaidPrices = checkedReference != null)
        budget.checkpointTarget = checkpoint
        var recorded = false
        try {
            try {
                val result = if (existing == null) solver.solve(warm)
                else solver.resolveBounds(LpFloatAllowance(solveGrant, 0))
                budget.record(solver, scaling, entries, solveGrant, existing == null)
                recorded = true
                if (result?.optimal != true && checkpointReference != null && !token()) {
                    val duals = solver.takeProbeCheckpoint(child)
                    if (duals != null) {
                        return checkedCheckpointGain(child, duals, checkpointReference, checkedReference, budget, token,
                            provedBranch = provedBranch)
                    }
                }
                if (result == null || !result.optimal || token()) {
                    budget.childFailure = LpProbeChildFailure.RESULT
                    return budget.stop(when {
                        token() -> LpProbeDecline.CANCELLED
                        solver.lastTermination == LpFloatTermination.WORK -> LpProbeDecline.ALLOWANCE
                        else -> LpProbeDecline.CHILD
                    })
                }
                if (checkedReference != null) {
                    if (result.exactState !== child.exactState) return budget.stop(LpProbeDecline.CHILD)
                    return checkedCheckpointGain(child, result.duals, checkNotNull(parentObjective), checkedReference,
                        budget, token, basis = result.basis, provedBranch = provedBranch)
                }
                val scan = solver.probeObjectiveReadWork()
                if (scan > budget.remaining()) return budget.stop(LpProbeDecline.ALLOWANCE)
                budget.prepare(scan)
                val objective = solver.probeObjective(token) ?: run {
                    budget.childFailure = LpProbeChildFailure.OBJECTIVE
                    return budget.stop(if (token()) LpProbeDecline.CANCELLED else LpProbeDecline.CHILD)
                }
                if (budget.overspent()) return budget.stop(LpProbeDecline.ALLOWANCE)
                if (token()) return budget.stop(LpProbeDecline.CANCELLED)
                val estimate = value(objective) ?: run {
                    budget.childFailure = LpProbeChildFailure.GAIN
                    val reference = parentObjective
                    if (reference != null && objective < reference && (reference - objective).isFinite()) {
                        budget.childFailure = LpProbeChildFailure.NEGATIVE_GAIN
                        budget.rejectedGainUlps =
                            ceil((reference - objective) / maxOf(reference.ulp, objective.ulp)).toLong()
                    }
                    return budget.stop(LpProbeDecline.CHILD)
                }
                budget.roundoffGain = parentObjective?.let { objective < it } == true
                budget.completed++
                return estimate
            } finally {
                if (!recorded) budget.record(solver, scaling, entries, solveGrant, existing == null)
            }
        } finally {
            if (!reusable) solver.close()
        }
    }

    private fun checkpointReserve(
        child: LpModel, matrixEntries: Long, available: Long, fixedUnits: Boolean, paired: Boolean,
    ): Long {
        val minimum = matrixEntries + child.numVars
        val snapshot = if (fixedUnits) matrixEntries + 2L * child.m else 1L
        val share = if (paired && available - minimum > snapshot) maxOf(available / 4L, minimum)
        else available / 4L
        if (share < minimum) return 0L
        if (!fixedUnits) return share
        // The linear scan includes admission, rounded multipliers, RHS, columns, and nonzeros.
        val scan = 10L + 6L * child.n + 19L * child.m + 4L * matrixEntries
        return minOf(share, scan + 256L)
    }

    private val ExactLpObjective.fixedCheckpointUnits: Boolean
        get() = scale.value == BigFraction.ONE && externalConstant.value.isZero

    private fun checkedCheckpointGain(
        child: LpModel,
        duals: DoubleArray,
        parentObjective: Double,
        checkedReference: BigFraction?,
        budget: ProbeSession,
        token: ExecutionControl,
        basis: Basis? = null,
        provedBranch: LpProbeBranch? = null,
    ): Double? {
        val model = checkNotNull(child.exactState).model
        val objective = model.objective
        val rationalFirst = if (basis == null) checkedReference != null
        else objective.fixedCheckpointUnits && hasOpenBasicColumn(model, basis, budget)
        val remaining = budget.remaining()
        val defaults = ReconstructionLimits()
        val allowance = CheckpointAllowance(defaults.copy(
            maxWork = minOf(defaults.maxWork, remaining),
            maxAllocation = minOf(remaining, defaults.maxAllocation / CHECKPOINT_BYTES_PER_WORK) *
                CHECKPOINT_BYTES_PER_WORK,
        ), budget)
        fun fixedGain(): Double? {
            if (!objective.fixedCheckpointUnits || !allowance.available(token)) return null
            val trace = IntegerCheckpointTrace()
            val checked = certifyLpIntegerCheckpointBound(child, duals, allowance.limits, token, trace)
            return allowance.gain(objective, checked.bound?.value, checked.metrics, parentObjective,
                checkedReference, token).also {
                budget.fixedPointCheckpoint = LpProbeCheckpointReceipt(it.receipt.outcome, it.receipt.work, trace,
                    checkedMinimizingBound = it.receipt.checkedMinimizingBound)
            }.gain
        }
        fun rationalGain(): Double? {
            if (!allowance.available(token)) return null
            val checked = if (checkedReference != null) {
                checkLpProbeBound(child, duals, allowance.limits, token, basis, budget.exactMatrix)
            } else {
                val certificate = certifyLpBoundOnly(child, duals, allowance.limits, token)
                CheckedLpProbeBound(certificate.bound?.value, certificate.metrics)
            }
            return allowance.gain(objective, checked.value, checked.metrics, parentObjective, checkedReference, token)
                .also {
                    val receipt = it.receipt
                    val retained = if (provedBranch != null && it.gain != null) {
                        allowance.retainCheckedBound(provedBranch, model, checked, token)
                    } else null
                    budget.rationalCheckpoint = if (checkedReference == null) receipt else
                        LpProbeCheckpointReceipt(receipt.outcome, receipt.work, basisWork = receipt.basisWork,
                            reconstruction = checked.metrics, checkedMinimizingBound = receipt.checkedMinimizingBound,
                            portableBound = retained)
                }.gain
        }
        val gain = if (rationalFirst) rationalGain() ?: fixedGain() else fixedGain() ?: rationalGain()
        if (token()) return budget.stop(LpProbeDecline.CANCELLED)
        if (gain == null || budget.overspent()) return budget.stop(LpProbeDecline.ALLOWANCE)
        budget.completed++
        budget.checkpointGain = true
        return gain
    }

    private fun hasOpenBasicColumn(model: ExactLpModel, basis: Basis, budget: ProbeSession): Boolean {
        for (column in 0 until model.n) {
            if (budget.remaining() <= 0L) return false
            budget.prepare(1L)
            if (basis.status[column] != VarStatus.BASIC) continue
            val bounds = model.effectiveBounds(column)
            if (bounds.lower == null || bounds.upper == null) return true
        }
        return false
    }

    private class CheckpointAttempt(val receipt: LpProbeCheckpointReceipt, val gain: Double? = null)

    private class CheckpointAllowance(var limits: ReconstructionLimits, private val budget: ProbeSession) {
        private fun charge(work: Long, allocation: Long) {
            budget.checkpoint(work, allocation)
            limits = limits.copy(maxWork = limits.maxWork - work, maxAllocation = limits.maxAllocation - allocation)
        }

        fun available(token: ExecutionControl): Boolean = limits.maxWork > 0L && limits.maxAllocation > 0L && !token()

        fun retainCheckedBound(
            branch: LpProbeBranch, source: ExactLpModel, checked: CheckedLpProbeBound, token: ExecutionControl,
        ): LpPaidBranchBound? {
            val value = checked.value ?: return null
            val multipliers = checked.multipliers ?: return null
            val work = 1L + multipliers.size
            val bytes = 128L + 8L * multipliers.size
            if (work > limits.maxWork || bytes > limits.maxAllocation || token()) return null
            charge(work, bytes)
            return LpPaidBranchBound(branch, source, CertifiedLpBound(value, dualMultipliers = multipliers))
        }

        fun gain(
            objective: ExactLpObjective,
            bound: BigFraction?,
            metrics: ReconstructionMetrics,
            parentObjective: Double,
            checkedReference: BigFraction?,
            token: ExecutionControl,
        ): CheckpointAttempt {
            val work = metrics.work
            charge(work, metrics.allocation)
            if (bound == null) return CheckpointAttempt(
                LpProbeCheckpointReceipt(metrics.decline?.name ?: "NO_BOUND", work, basisWork = metrics.basisWork),
            )
            val meter = RefinementMeter(LpRefinementLimits(
                maxWork = limits.maxWork,
                maxAllocation = limits.maxAllocation,
                maxBits = limits.maxBits,
            ), LpRefinementCache(), token)
            return try {
                meter.poll()
                meter.charge(8L, 1024L)
                val parent = checkedReference ?: run {
                    val constant = meter.add(
                        meter.divide(objective.constant.value, objective.scale.value), objective.externalConstant.value,
                    )
                    meter.add(constant, checkNotNull(BigFraction.ofDouble(parentObjective)))
                }
                val difference = meter.add(bound, parent.negated())
                val gain = difference.lowerBoundDouble(meter::pointCompare)?.takeIf { it > 0.0 }
                val outcome = if (gain == null) "NO_POSITIVE_GAIN" else "ACCEPTED"
                val receipt = LpProbeCheckpointReceipt(outcome, work + meter.spentWork,
                    basisWork = metrics.basisWork,
                    checkedMinimizingBound = bound.takeIf { checkedReference != null && gain != null })
                CheckpointAttempt(receipt, gain)
            } catch (stop: RefinementStop) {
                CheckpointAttempt(LpProbeCheckpointReceipt("PROJECTION_" + stop.reason.name, work + meter.spentWork))
            } finally {
                charge(meter.spentWork, limits.maxAllocation - meter.remainingAllocation)
            }
        }
    }

    private class ProbeSession(
        private val allowance: Long,
        private val queries: Int,
        private val recordAllocation: Boolean,
    ) : AutoCloseable {
        private var preparation = 0L
        private var solving = 0L
        private var reportedPreparation = 0L
        private var reportedSolving = 0L
        private var reportedCompleted = 0
        private var allocationMeasuredWork = 0L
        private var measuredAllocation = 0L
        val exactMatrix by lazy { ProbeReconstructionMatrix() }
        var owner: RevisedSimplex? = null
        var entryLimit = 0L
        var completed = 0
        private var checkpointWork = 0L
        var checkpointGain = false
        var fixedPointCheckpoint: LpProbeCheckpointReceipt? = null
        var rationalCheckpoint: LpProbeCheckpointReceipt? = null
        var checkpointTarget = 0L
        var childFailure: LpProbeChildFailure? = null
        var rejectedGainUlps = 0L
        var roundoffGain = false
        private var firstChildCandidate = -1
        private var firstChildUpper = false
        private var firstChildGain = 0.0
        var decline: LpProbeDecline? = null
        var preflight: LpProbePreflight? = null
        var numerical: LpProbeNumerical? = null
        val remainingChildren: Int get() = queries - completed

        fun remaining(): Long = if (preparation >= allowance || solving >= allowance - preparation) 0L
        else allowance - preparation - solving

        fun overspent(): Boolean = preparation > allowance || solving > allowance - preparation

        fun prepare(work: Long) {
            preparation += minOf(work, Long.MAX_VALUE - preparation)
        }

        fun prepareMetered(work: Long, bytes: Long) {
            prepare(work)
            if (!recordAllocation) return
            allocationMeasuredWork += minOf(work, Long.MAX_VALUE - allocationMeasuredWork)
            measuredAllocation += minOf(bytes, Long.MAX_VALUE - measuredAllocation)
        }

        fun checkpoint(work: Long, bytes: Long) {
            prepareMetered(work, bytes)
            checkpointWork += work
        }

        fun record(solver: RevisedSimplex, scaling: Long, entries: Long, grant: Long, initial: Boolean) {
            val metrics = solver.lastMetrics
            val build = if (metrics.basisBuildWork > 0L) solver.probeBasisBuild() else null
            numerical = LpProbeNumerical(grant, entries, solver.lastTermination, metrics.pivots,
                metrics.basisBuildWork, metrics.basisBuildDeclines, metrics.factorEntriesBuilt,
                initial && solver.hasInitialOrder, build?.reusedOrders ?: 0L, build?.fallbacks ?: 0L,
                initial && solver.hasImportedFactors, if (initial) solver.importedFactorEntries else 0L,
                initial && solver.hasImportedParentValues, solver.progressTrace?.basisWork.orEmpty(),
                initial && solver.hasImportedParentPrices, solver.probePricingWork())
            val construction = maxOf(metrics.preparationOps, solver.scalingMetrics.work)
            if (construction <= scaling) preparation -= scaling - construction
            else prepare(construction - scaling)
            prepare(if (metrics.basisBuildUnmeasured > 0L) entries else minOf(entries, metrics.factorEntriesBuilt))
            solving += minOf(metrics.workOps, Long.MAX_VALUE - solving)
        }

        fun stop(reason: LpProbeDecline): Double? {
            decline = reason
            return null
        }

        fun rememberFirstChild(candidate: Int, upper: Boolean, gain: Double) {
            firstChildCandidate = candidate
            firstChildUpper = upper
            firstChildGain = gain
        }

        fun clearFirstChild() {
            firstChildCandidate = -1
        }

        fun publish(observe: (LpProbeMetrics) -> Unit, gainSample: LpProbeGainSample? = null) {
            val firstChild = if (decline == LpProbeDecline.ALLOWANCE && firstChildCandidate >= 0)
                LpProbeFirstChild(firstChildCandidate, firstChildUpper, firstChildGain) else null
            val metrics = LpProbeMetrics(preparation - reportedPreparation, solving - reportedSolving,
                completed - reportedCompleted, decline, preflight, numerical, gainSample,
                checkpointWork, checkpointGain, fixedPointCheckpoint, rationalCheckpoint, checkpointTarget,
                childFailure, rejectedGainUlps, roundoffGain, firstChild, allocationMeasuredWork, measuredAllocation)
            preflight = null
            numerical = null
            checkpointWork = 0L
            checkpointGain = false
            fixedPointCheckpoint = null
            rationalCheckpoint = null
            checkpointTarget = 0L
            childFailure = null
            rejectedGainUlps = 0L
            roundoffGain = false
            allocationMeasuredWork = 0L
            measuredAllocation = 0L
            if (decline != null) clearFirstChild()
            reportedPreparation = preparation
            reportedSolving = solving
            reportedCompleted = completed
            observe(metrics)
        }

        override fun close() {
            val held = owner
            owner = null
            held?.close()
        }
    }
}

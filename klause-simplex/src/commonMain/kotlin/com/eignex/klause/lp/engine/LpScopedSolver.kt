package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisOperationWork
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCursor
import com.eignex.klause.util.WorkStep
import com.eignex.klause.util.includingStop
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.runFinally
import com.eignex.klause.util.suppressing
import com.eignex.klause.util.workScheduled
import com.eignex.util.numbers.saturatedAdd

@InternalKlauseApi
interface LpScopedExactAttachment {
    fun onClearResult()
    fun onClose()
}

@Suppress("TooGenericExceptionCaught") // Ownership boundaries preserve arbitrary primary and cleanup failures.
@InternalKlauseApi
class LpScopedSolver(
    initial: LpExactState,
    val cancellation: ExecutionControl = ExecutionControl.Never,
    val context: LpFloatSolveContext = LpFloatSolveContext.Production,
    val refactorUpdateLimit: Int = context.tuning.defaultRefactorUpdateLimit,
    var iterationLimit: Int = 0,
    var workLimit: Long = 0L,
    val trackDegeneracy: Boolean = false,
    val maxRetainedRows: Int = Int.MAX_VALUE,
    val pricing: LpPricingOptions = LpPricingOptions(),
    val componentSplit: Boolean = false,
    val componentAdmission: LpComponentAdmission? = null,
    val monolithicPreparationWork: Long? = null,
    // Bounds each solve of the ordinary owner; null leaves it what its construction did not spend.
    val solveWorkLimit: Long? = null,
    private var preparationAllocationLimit: Long = Long.MAX_VALUE,
    private val structuralPreparationAllowance: (() -> Long?)? = null,
) : AutoCloseable {
    var exactAttachment: LpScopedExactAttachment? = null
    private var trail = LpBoundTrail(initial)
    private var solver: RetainedLpSolver? = null
    private var declinedComponentMatrix: ExactLpModel? = null
    private class PendingFloat(val cursor: WorkCursor<FloatLpResult?>, var allowance: LpFloatAllowance?) {
        var reported = LpSolveMetrics()
    }
    private var pendingFloat: PendingFloat? = null
    private var floatInvocation: ExecutionControl = ExecutionControl.Never
    private val floatInvocationToken = object : ExecutionControl() {
        override fun isCancelled(): Boolean = floatInvocation()
        override fun deadline() = floatInvocation.deadline()
        override val accounting get() = floatInvocation.accounting
        override val admission get() = admissionFrom(floatInvocation)
        override val workScheduled: Boolean get() = floatInvocation.workScheduled()
    }
    val floatPaused: Boolean get() = pendingFloat != null
    val hasRetainedFactors: Boolean get() = !closed && pendingFloat == null && solver?.hasRetainedFactors == true
    val pendingFloatWork: Long
        get() = pendingFloat?.let { pending ->
            ((solver as? ResumableLpSolver)?.currentWork ?: 0L) - pending.reported.workOps
        }?.coerceAtLeast(0L) ?: 0L
    val floatFundingStopped: Boolean get() = floatPaused &&
        (lastFloatTermination == LpFloatTermination.WORK || lastFloatTermination == LpFloatTermination.PIVOTS)

    // Whether the last float solve left factors the next one can start from.
    val lastFloatKeptFactors: Boolean get() = when (lastFloatTermination) {
        LpFloatTermination.OPTIMAL_CANDIDATE, LpFloatTermination.INFEASIBLE_CANDIDATE -> true
        LpFloatTermination.PIVOTS, LpFloatTermination.WORK -> hasRetainedFactors
        else -> false
    }

    var closed = false
        private set
    var workingActive = false
    private var editAttempts = 0L
    private var editSuccesses = 0L
    private var preparationAttempts = 0L
    private var preparationSuccesses = 0L
    var preparationWork = 0L
        private set
    private var preparationWorkLimit = Long.MAX_VALUE
    private var preparationAllocation = 0L
    private var preparationRefactorizations = 0L
    private var createdOwners = 0L
    private var closedOwners = 0L
    private var peakOwners = 0L
    private var appendBasisWork = 0L
    private var appendUnknownWork = 0L
    private var reservedConstructionWork = 0L
    private var constructionWork = 0L
    private var componentScalarStages = 0L
    private var componentScalarCopies = 0L
    private var componentScalarAdoptions = 0L
    private var componentRowStages = 0L
    private var componentJoinStages = 0L
    private var pendingAppendSolveWork: Long? = null
    private var pendingAppendSolveWorkComplete = false
    private var pendingAppendSolve = false
    private var pendingAppendSolveOwner: RetainedLpSolver? = null

    val state: LpExactState get() = trail.state
    val componentOwnerIdentity: Any? get() = (solver as? ComponentLpSolver)?.identity
    var lastMetrics: LpSolveMetrics = LpSolveMetrics()
    var lastFloatTermination: LpFloatTermination? = null
    val metrics: LpScopedMetrics get() = LpScopedMetrics(
        editAttempts, editSuccesses, preparationAttempts, preparationSuccesses,
        preparationWork, preparationRefactorizations, createdOwners, closedOwners, peakOwners,
        state.rows.size, state.rows.activeCount,
        appendBasisWork, appendUnknownWork, reservedConstructionWork, constructionWork,
        componentScalarStages, componentRowStages, componentJoinStages, componentScalarCopies,
        preparationAllocation, componentScalarAdoptions,
    )

    init {
        require(maxRetainedRows >= 0 && refactorUpdateLimit > 0 && iterationLimit >= 0 && workLimit >= 0L)
        require(monolithicPreparationWork == null || monolithicPreparationWork >= 0L)
        require(solveWorkLimit == null || solveWorkLimit > 0L)
    }

    fun prepare(token: ExecutionControl = cancellation): Boolean = prepare(token, null)

    fun prepare(token: ExecutionControl, workAllowance: Long?): Boolean {
        requireAvailable()
        if (closed || token() || state.model.m > maxRetainedRows) return false
        if (solver != null) return true
        if (workAllowance != null && workAllowance <= 0L) return false
        val componentBudget = preparationCeiling(workLimit, workAllowance)
        val ordinaryBudget = preparationCeiling(monolithicPreparationWork ?: workLimit, workAllowance)
        solver = prepared(state, token, workBudget = componentBudget, ordinaryBudget = ordinaryBudget)?.first
            ?: return false
        return true
    }

    fun preparationCeiling(limit: Long, offered: Long? = null): Long =
        minOf(if (limit == 0L) Long.MAX_VALUE else limit, offered ?: Long.MAX_VALUE)

    fun pausedDualProposal(token: ExecutionControl): DoubleArray? {
        requireAvailable()
        val pending = pendingFloat ?: return null
        if (closed || pending.cursor.isAdvancing || token()) return null
        return solver?.pausedDualProposal(token)
    }

    fun push(token: ExecutionControl = cancellation): Boolean = edit(token) { it.push(token) }

    fun pushToDepth(targetDepth: Int, token: ExecutionControl, onPush: (requiresSnapshot: Boolean) -> Unit): Boolean {
        val depth = state.depth
        if (targetDepth <= depth) return targetDepth == depth
        val added = targetDepth - depth
        if (added == 1 || preparationRestricted) {
            while (state.depth < targetDepth) {
                onPush(true)
                if (!push(token)) return false
            }
            return true
        }
        // Empty scopes all retain the same assertion prefix and numerical model.
        onPush(true)
        var additionalAttempts = 0L
        return try {
            val advanced = edit(token) { trail ->
                trail.pushToDepth(targetDepth, token) {
                    onPush(false)
                    additionalAttempts++
                }
            }
            if (advanced) editSuccesses += additionalAttempts
            advanced
        } finally {
            editAttempts += additionalAttempts
        }
    }

    fun assertBound(
        column: Int,
        upper: Boolean,
        side: ExactLpSide,
        witness: Long,
        token: ExecutionControl = cancellation,
    ): Boolean = edit(token) { it.assertBound(column, upper, side, witness, token) }

    @Suppress("TooGenericExceptionCaught") // Numerical refresh can retire factors before a cleanup failure.
    fun assertBounds(assertions: List<LpBoundAssertion>, token: ExecutionControl = cancellation): LpBoundBatchResult {
        requireAvailable()
        if (closed || token()) return LpBoundBatchResult.Declined(0)
        val next = LpBoundTrail(state)
        val result = next.assertBounds(assertions, token)
        editAttempts += result.count
        if (result is LpBoundBatchResult.Declined || next.state === state) return result
        discardFloatProgress()
        try {
            if (!adoptNumerical(next.state, token)) return LpBoundBatchResult.Declined(result.count)
        } catch (primary: Throwable) {
            primary.suppressing { close() }
            throw primary
        }
        publish(next)
        editSuccesses += result.count - 1L
        return result
    }

    fun pop(targetDepth: Int, token: ExecutionControl = cancellation): Boolean =
        edit(token) { it.pop(targetDepth, token) }

    fun resetRoot(token: ExecutionControl = cancellation): Boolean = edit(token) { it.resetRoot(token) }

    fun resetRoot(initial: LpExactState, token: ExecutionControl = cancellation): Boolean {
        requireAvailable()
        if (initial.depth != 0) return false
        return adopt(initial, token)
    }

    fun adopt(initial: LpExactState, token: ExecutionControl = cancellation): Boolean {
        requireAvailable()
        editAttempts++
        if (closed || token() || !state.sameMatrix(initial)) return false
        if (initial === state && pendingFloat != null) {
            editSuccesses++
            return true
        }
        if (initial !== state) discardFloatProgress()
        if (!adoptNumerical(initial, token)) return false
        publish(LpBoundTrail(initial))
        return true
    }

    fun replaceObjective(objective: ExactLpObjective, token: ExecutionControl = cancellation): Boolean =
        edit(token) { it.replaceObjective(objective, token) }

    fun recenter(origins: List<ExactLpNumber>, token: ExecutionControl = cancellation): Boolean =
        edit(token) { it.recenter(origins, token) }

    fun append(row: LpScopedRow, scoped: Boolean, token: ExecutionControl = cancellation): Boolean = edit(token, true) {
        state.model.m < maxRetainedRows && it.append(row, scoped, token)
    }

    fun append(
        columns: List<LpStructuralColumn>,
        rows: List<LpScopedRow>,
        scoped: Boolean,
        token: ExecutionControl = cancellation,
        permanentRows: Set<Long> = emptySet(),
    ): Boolean = edit(token, true) {
        rows.size <= maxRetainedRows - state.model.m && it.append(columns, rows, scoped, token, permanentRows)
    }

    fun deactivate(id: Long, token: ExecutionControl = cancellation): Boolean = edit(token) { it.deactivate(id, token) }

    fun suspend(ids: Set<Long>, token: ExecutionControl = cancellation): Boolean =
        edit(token) { it.suspend(ids, token) }

    fun replaceRows(
        retired: Set<Long>,
        columns: List<LpStructuralColumn>,
        rows: List<LpScopedRow>,
        scoped: Boolean,
        token: ExecutionControl = cancellation,
        permanentRows: Set<Long> = emptySet(),
        objective: ExactLpObjective? = null,
        assertions: List<LpBoundAssertion> = emptyList(),
    ): Boolean = edit(token, rows.isNotEmpty() || columns.isNotEmpty()) {
        if (rows.size > maxRetainedRows - state.model.m) return@edit false
        it.replaceRows(retired, columns, rows, scoped, token, permanentRows, objective, assertions)
    }

    fun compact(token: ExecutionControl = cancellation): Boolean = compact(LpLayoutRemap(state.model.n,
        state.rows), token)

    fun compact(remap: LpLayoutRemap, token: ExecutionControl = cancellation): Boolean =
        edit(token, compaction = remap) { it.compact(remap, token) }

    val basisLifecycleWork: BasisOperationWork? get() = (solver as? PersistentLpSolver)?.basisLifecycleWork

    fun liveTableauRowSource(basis: Basis): TableauRowSource? {
        if (closed || workingActive || pendingFloat != null) return null
        return (solver as? TableauCutSolver)?.liveTableauRowSource(basis)
    }

    fun directionalCosts(
        pointModel: LpModel,
        columns: IntArray,
        allowance: Long,
        token: ExecutionControl,
        charge: (Long) -> Unit,
    ): List<LpDirectionalCost?>? {
        if (closed || workingActive || pendingFloat != null || state !== pointModel.exactState || token()) return null
        return (solver as? LpDirectionalCostSolver)?.directionalCosts(pointModel, columns, allowance, token, charge)
    }

    fun numericalDirectionalBounds(
        point: LpModel, column: Int, split: Long, allowance: Long, minimumGain: Double?,
        token: ExecutionControl, directions: LpProbeDirections, retainDeductions: Boolean,
        observe: (LpProbeMetrics) -> Unit,
    ): LpNumericalDirectionalBounds? {
        val current = solver as? LpDirectionalBoundSolver ?: return null
        fun currentPoint(): Boolean = context.numericalDeductions && !closed && !workingActive &&
            pendingFloat == null && current === solver && state === point.exactState && !token()
        if (!currentPoint()) return null
        return current.numericalDirectionalBounds(
            point, column, split, allowance, minimumGain, token, directions, retainDeductions, observe,
        )?.takeIf { currentPoint() }
    }

    // Whether the ray of the last infeasible float solve refutes the current rows and bounds beyond the rounding its
    // terms carry (and any per-row feasibility slack). The simplex stops under scaled tolerances, which widely ranged
    // coefficients can defeat.
    fun floatRayRefutes(token: ExecutionControl = cancellation, rowSlack: DoubleArray? = null): Boolean {
        requireAvailable()
        val ray = solver?.infeasibleRay ?: return false
        val model = state.ownerWorkingModel() ?: return false
        return floatRayRefutes(model, ray, token, rowSlack, context.feasibilityTolerance)
    }

    fun discardRetainedBasis() {
        if (!closed && pendingFloat == null) solver?.discardRetainedBasis()
    }

    fun solveFloat(
        warm: Basis? = null,
        token: ExecutionControl = cancellation,
        allowance: LpFloatAllowance? = null,
    ): Pair<LpSolver, FloatLpResult?>? {
        require(warm == null || allowance == null) { "an explicit allowance requires retained factors" }
        return solveFloatQuery(warm, token, allowance)
    }

    fun solveRefinementFloat(
        warm: Basis?,
        token: ExecutionControl,
        allowance: LpFloatAllowance,
    ): Pair<LpSolver, FloatLpResult?>? = solveFloatQuery(warm, token, allowance)

    private fun solveFloatQuery(
        warm: Basis?,
        token: ExecutionControl,
        allowance: LpFloatAllowance?,
    ): Pair<LpSolver, FloatLpResult?>? {
        requireAvailable()
        discardFloatProgress()
        exactAttachment?.onClearResult()
        lastMetrics = LpSolveMetrics()
        lastFloatTermination = null
        if (!prepare(token)) return null
        val current = requireNotNull(solver)
        var solveStarted = false
        val result = try {
            runFinally({ recordPendingAppendSolve(current) }) {
                runFinally({ if (solveStarted) lastMetrics = current.lastMetrics }) {
                    if (!adoptPrepared(current, state, token)) return null
                    solveStarted = true
                    val queryAllowance = allowance ?: if (current is ComponentLpSolver) {
                        LpFloatAllowance(workLimit, iterationLimit)
                    } else null
                    observeFloatQuery(current, queryAllowance, token)
                    when {
                        warm == null || current is ComponentLpSolver -> current.resolveBounds(queryAllowance)
                        allowance != null && current is PersistentLpSolver ->
                            current.withFloatAllowance(allowance) { current.solve(warm) }
                        else -> current.solve(warm)
                    }.also {
                        lastFloatTermination = current.lastTermination
                    }
                }
            }
        } catch (primary: Throwable) {
            lastFloatTermination = null
            throw primary
        }
        if (token()) {
            lastFloatTermination = LpFloatTermination.CANCELLED
            return null
        }
        return current to result
    }

    fun advanceFloat(
        quantum: Long,
        allowance: LpFloatAllowance?,
        token: ExecutionControl = cancellation,
        retainFundingStop: Boolean = false,
        warm: Basis? = null,
        shouldPause: () -> Boolean = { false },
    ): Pair<LpSolver, FloatLpResult?>? {
        requireAvailable()
        require(quantum >= 0L && (allowance == null || !retainFundingStop || allowance.work > 0L))
        floatInvocation = token
        exactAttachment?.onClearResult()
        lastMetrics = LpSolveMetrics()
        lastFloatTermination = null
        if (closed || token() || cancellation()) {
            discardFloatProgress()
            return null
        }
        if (retainFundingStop && allowance != null) {
            if (workLimit > 0L) workLimit = maxOf(workLimit, allowance.work)
            if (iterationLimit > 0) iterationLimit = maxOf(iterationLimit, allowance.iterations)
        }
        if (!prepare(token)) {
            discardFloatProgress()
            return null
        }
        val current = requireNotNull(solver)
        if (current !is ResumableLpSolver) {
            val active = token.includingStop(ExecutionControl { shouldPause() })
            val limit = allowance?.let {
                if (quantum > 0L) {
                    it.copy(work = if (it.work > 0L) minOf(quantum, it.work) else quantum)
                } else it
            }
            return solveFloatQuery(warm = warm, token = active, allowance = limit)
        }
        var pending = pendingFloat
        if (retainFundingStop && allowance != null && pending != null && pending.allowance != allowance) {
            if (!current.promoteSolve(allowance)) {
                discardFloatProgress()
                return advanceFloat(quantum, allowance, token, retainFundingStop, warm, shouldPause)
            }
            pending.allowance = allowance
        }
        if (pending == null) {
            if (!adoptPrepared(current, state, floatInvocationToken)) {
                if (solver === current) {
                    solver = null
                    closeOwner(current)
                }
                return null
            }
            observeFloatQuery(current, allowance, token)
            pending = PendingFloat(current.openSolve(allowance, retainFundingStop, warm), allowance)
            pendingFloat = pending
        }
        try {
            val step = pending.cursor.advance(quantum, shouldPause)
            val actual = current.lastMetrics
            lastMetrics = actual - pending.reported
            pending.reported = actual
            if (step is WorkStep.Paused) {
                lastFloatTermination = current.lastTermination
                if (token() || cancellation()) discardFloatProgress()
                return null
            }
            pendingFloat = null
            pending.cursor.close()
            lastFloatTermination = current.lastTermination
            recordPendingAppendSolve(current)
            if (token() || cancellation()) {
                lastFloatTermination = LpFloatTermination.CANCELLED
                return null
            }
            return current to (step as WorkStep.Completed<FloatLpResult?>).value
        } catch (primary: Throwable) {
            primary.suppressing { discardFloatProgress() }
            throw primary
        }
    }

    private fun observeFloatQuery(
        current: RetainedLpSolver,
        allowance: LpFloatAllowance?,
        token: ExecutionControl,
    ) {
        val observer = context.onQuery ?: return
        val model = state.ownerWorkingModel(LpProjectionMeter(cancellation = token)) ?: return
        val query = LpQueryObservation(
            model,
            allowance?.work ?: workLimit,
            if (current is ComponentLpSolverCapability) componentPricing() else pricing,
            if (componentAdmission == null) componentSplit else current is ComponentLpSolverCapability,
        )
        try {
            observer(query)
        } finally {
            query.release()
        }
    }

    fun discardFloatProgress() {
        val pending = pendingFloat ?: return
        pendingFloat = null
        val current = solver
        solver = null
        runFinally({ if (current != null) closeOwner(current) }) {
            pending.cursor.close()
            if (current != null) recordPendingAppendSolve(current)
        }
    }

    private inline fun edit(
        token: ExecutionControl,
        append: Boolean = false,
        compaction: LpLayoutRemap? = null,
        change: (LpBoundTrail) -> Boolean,
    ): Boolean {
        requireAvailable()
        editAttempts++
        if (closed || token.admission?.exhausted == true || token.pollStop()) return false
        val next = LpBoundTrail(state)
        if (!change(next)) return false
        if (next.state === state) {
            editSuccesses++
            return true
        }
        discardFloatProgress()
        if (next.state.matrixRevision != state.matrixRevision) {
            return replace(next, token, append, compaction)
        }
        if (!adoptNumerical(next.state, token)) return false
        publish(next)
        return true
    }

    private fun adoptNumerical(next: LpExactState, token: ExecutionControl): Boolean {
        val current = solver ?: return !token.pollStop()
        if (next !== state && preparationRestricted) {
            val projection = LpProjectionMeter(
                workLimit = (preparationWorkLimit - preparationWork).coerceAtLeast(0L),
                allocationLimit = (preparationAllocationLimit - preparationAllocation).coerceAtLeast(0L),
                cancellation = token,
            )
            var constructionBound = 0L
            try {
                val model = next.ownerWorkingModel(projection) ?: return false
                projection.reserveVectors(next.model)
                val bound = LpScalingView.constructionWorkBound(model)
                projection.reserve(bound, 0L, matrix = true)
                // A component has no composite pending refresh receipt. Keep its reserved construction charge.
                if (current is PersistentLpSolver) constructionBound = bound
                return adoptPrepared(current, next, token, projection)
            } catch (_: LpProjectionStop) {
                return false
            } finally {
                preparationWork = saturatedAdd(preparationWork, projection.work)
                preparationAllocation = saturatedAdd(preparationAllocation, projection.allocation)
                reservedConstructionWork = saturatedAdd(reservedConstructionWork, constructionBound)
                constructionWork = saturatedAdd(constructionWork,
                    (current as? PersistentLpSolver)?.takePendingPreparationWork() ?: 0L)
            }
        }
        if (next.canProjectWorkingModel(token)) return adoptPrepared(current, next, token)
        if (token.pollStop()) return false
        retireNumerical()
        return !token.pollStop()
    }

    private fun adoptPrepared(
        current: RetainedLpSolver,
        next: LpExactState,
        token: ExecutionControl,
        projection: LpProjectionMeter? = null,
    ): Boolean =
        try {
            if (current is ComponentLpSolver) current.adopt(next, token, projection) else current.adopt(next, token)
        } finally {
            if (current is ComponentLpSolver && current.isClosed) retireNumerical()
        }

    private fun retireNumerical() {
        val current = solver ?: return
        recordPendingAppendSolve(current)
        solver = null
        closeOwner(current)
    }

    fun requireAvailable() {
        check(!workingActive) { "source owner is suspended by a working scope" }
    }

    fun restrictPreparation(work: Long, allocation: Long) {
        preparationWorkLimit = minOf(preparationWorkLimit, saturatedAdd(preparationWork, work))
        preparationAllocationLimit = minOf(
            preparationAllocationLimit,
            saturatedAdd(preparationAllocation, allocation),
        )
    }

    fun <T> withinPreparation(work: Long, allocation: Long, block: () -> T): T {
        val savedWork = preparationWorkLimit
        val savedAllocation = preparationAllocationLimit
        restrictPreparation(work, allocation)
        return try {
            block()
        } finally {
            preparationWorkLimit = savedWork
            preparationAllocationLimit = savedAllocation
        }
    }

    private val preparationRestricted: Boolean
        get() = preparationAllocationLimit != Long.MAX_VALUE || preparationWorkLimit != Long.MAX_VALUE

    // The caller supplies the objective-independent region; root depth alone is not provenance.
    fun replaceObjective(
        objective: ExactLpObjective,
        baseRegion: LpExactState,
        token: ExecutionControl = cancellation,
    ): Boolean {
        requireAvailable()
        if (closed || token() || baseRegion.depth != 0) return false
        val next = LpBoundTrail(baseRegion)
        if (!next.replaceObjective(objective, token)) return false
        if (state.sameMatrix(next.state)) return resetRoot(next.state, token)
        discardFloatProgress()
        editAttempts++
        val replacement = prepared(next.state, token, allowComponents = false) ?: return false
        return install(replacement.first, next) {
            if (token()) return@install false
            retirePendingAppendSolve()
            true
        }
    }

    // Publishes `next` under its new numerical owner, which is closed unless `admit` accepts it.
    private inline fun install(replacement: RetainedLpSolver, next: LpBoundTrail, admit: () -> Boolean): Boolean {
        var published = false
        return runFinally({ if (!published) closeOwner(replacement) }) {
            if (!admit()) return false
            val old = solver
            solver = replacement
            publish(next)
            published = true
            if (old != null) closeOwner(old)
            true
        }
    }

    private fun publish(next: LpBoundTrail) {
        trail = next
        exactAttachment?.onClearResult()
        lastMetrics = LpSolveMetrics()
        editSuccesses++
    }

    private fun replace(
        next: LpBoundTrail,
        token: ExecutionControl,
        append: Boolean,
        compaction: LpLayoutRemap? = null,
    ): Boolean {
        val liveGrant = structuralPreparationAllowance?.invoke()?.coerceAtLeast(0L)
        val ownedGrant = if (preparationWorkLimit == Long.MAX_VALUE) Long.MAX_VALUE
        else (preparationWorkLimit - preparationWork).coerceAtLeast(0L)
        val preparationGrant = minOf(liveGrant ?: Long.MAX_VALUE, ownedGrant)
        if (preparationGrant == 0L) return false
        if (preparationGrant == Long.MAX_VALUE && !next.state.canProjectWorkingModel(token)) {
            if (token()) return false
            retireNumerical()
            if (token()) return false
            publish(next)
            return true
        }
        var replacementWorkLimit = preparationCeiling(workLimit, preparationGrant)
        var ordinaryWorkLimit = preparationCeiling(monolithicPreparationWork ?: workLimit, preparationGrant)
        val components = solver as? ComponentLpSolver
        // The incremental component append has no caller-funded allocation meter.
        if (append && compaction == null && components != null && !preparationRestricted) {
            preparationAttempts++
            val adopted = appendComponentRows(next.state, components, token, replacementWorkLimit)
            if (adopted) {
                preparationSuccesses++
                publish(next)
                return true
            }
            solver = null
            closeOwner(components)
            components.lastLocalEditDecline?.let { componentAdmission?.declinedEdit(it) }
            val spent = components.lastMetrics.workOps
            if (replacementWorkLimit != Long.MAX_VALUE) {
                replacementWorkLimit = (replacementWorkLimit - spent).coerceAtLeast(0L)
            }
            if (ordinaryWorkLimit != Long.MAX_VALUE) {
                ordinaryWorkLimit = (ordinaryWorkLimit - spent).coerceAtLeast(0L)
            }
            if (replacementWorkLimit == 0L && ordinaryWorkLimit == 0L) return false
        }
        if (append) solver?.let { recordPendingAppendSolve(it) }
        val warm = if (append) {
            (solver as? PersistentLpSolver)?.retainedBasis()?.extended(state.model, next.state.model)
        } else null
        val expected = if (compaction != null) {
            // Seat the disappearing logicals in an isolated old-size owner before deleting their slots.
            val beforeStaging = preparationWork
            val staging = prepared(state, token, workBudget = replacementWorkLimit,
                ordinaryBudget = ordinaryWorkLimit) ?: return false
            if (liveGrant != null) {
                val remaining = (liveGrant - (preparationWork - beforeStaging)).coerceAtLeast(0L)
                replacementWorkLimit = minOf(replacementWorkLimit, remaining)
                ordinaryWorkLimit = minOf(ordinaryWorkLimit, remaining)
            }
            runFinally({ closeOwner(staging.first) }) {
                staging.second.basicVars.map { compaction.column(it) }.filter { it >= 0 }.toIntArray()
            }
        } else {
            IntArray(next.state.model.m) { next.state.model.n + it }
        }
        val prepareComponents = componentSplit && solver == null && compaction == null
        val replacement = prepared(next.state, token, append, warm, replacementWorkLimit, ordinaryWorkLimit,
            allowComponents = prepareComponents) ?: return false
        return install(replacement.first, next) {
            val replacementWork = if (append) appendBasisLifecycleWork(replacement.first) else null
            if (append) recordAppendWork(replacementWork)
            if ((warm == null && !replacement.second.basicVars.contentEquals(expected)) || token()) {
                return@install false
            }
            if (append) {
                pendingAppendSolveWork = basisWorkUnits(replacementWork)
                pendingAppendSolveWorkComplete = basisWorkComplete(replacementWork)
                pendingAppendSolve = true
                pendingAppendSolveOwner = replacement.first
            } else {
                retirePendingAppendSolve()
            }
            true
        }
    }

    private fun appendComponentRows(
        next: LpExactState,
        components: ComponentLpSolver,
        token: ExecutionControl,
        workBudget: Long,
    ): Boolean = try {
        val factory = context.tunedEngineFactory
        val adoptScalars = (factory as? LpScalarAdoptionFactory)?.let { it::prepareScalarAdoption }
        val fork = (factory as? LpScalarForkFactory)?.takeIf { adoptScalars == null }
        components.appendLocalRows(next, token, workBudget, componentAdmission, fork = fork?.let { copying ->
            { source, previous, model, warm, childToken, staging ->
                copying.newScalarFork(source, previous, model, warm, childToken, staging,
                    componentPricing(model, next.model.n, components.rowOnlyRows))
            }
        }, adoptScalars = adoptScalars) { part, childToken, childWork ->
            newPersistentLpSolver(part, childToken, refactorUpdateLimit, iterationLimit,
                childWork, trackDegeneracy, factory,
                componentPricing(part, next.model.n, components.rowOnlyRows), context.feasibilityTolerance,
                numericalDeductions = context.numericalDeductions).also { it.deferUnscaledSourceDiagnostics() }
        }
    } catch (primary: Throwable) {
        solver = null
        closeOwner(components, primary)
        throw primary
    } finally {
        preparationWork = saturatedAdd(preparationWork, components.lastMetrics.workOps)
        reservedConstructionWork = saturatedAdd(reservedConstructionWork, components.lastReservedConstructionWork)
        constructionWork = saturatedAdd(constructionWork, components.lastMetrics.preparationOps)
        preparationRefactorizations += components.lastRefactorizations
        componentScalarStages += components.lastMetrics.componentScalarStages
        componentScalarCopies += components.lastMetrics.componentScalarCopies
        componentScalarAdoptions += components.lastMetrics.componentScalarAdoptions
        componentRowStages += components.lastMetrics.componentRowStages
        componentJoinStages += components.lastMetrics.componentJoinStages
    }

    private fun recordAppendWork(work: Long?, complete: Boolean = work != null) {
        var aggregateComplete = true
        if (work != null) {
            appendBasisWork = saturatedAdd(appendBasisWork, work)
            aggregateComplete = appendBasisWork != Long.MAX_VALUE
        }
        if (!complete || work == null || !aggregateComplete) {
            appendUnknownWork = saturatedAdd(appendUnknownWork, 1)
        }
    }

    private fun appendBasisLifecycleWork(owner: RetainedLpSolver) = try {
        (owner as? PersistentLpSolver)?.basisLifecycleWork
    } catch (telemetry: Throwable) {
        appendUnknownWork = saturatedAdd(appendUnknownWork, 1)
        throw telemetry
    }

    private fun recordAppendWork(work: com.eignex.klause.simplex.basis.BasisOperationWork?) {
        recordAppendWork(basisWorkUnits(work), basisWorkComplete(work))
    }

    @Suppress("TooGenericExceptionCaught")
    private fun recordPendingAppendSolve(current: RetainedLpSolver) {
        if (!pendingAppendSolve) return
        if (current !== pendingAppendSolveOwner) {
            appendUnknownWork = saturatedAdd(appendUnknownWork, 1)
            clearPendingAppendSolve()
            return
        }
        val before = pendingAppendSolveWork
        val beforeComplete = pendingAppendSolveWorkComplete
        try {
            val afterWork = (current as? PersistentLpSolver)?.basisLifecycleWork
            val after = basisWorkUnits(afterWork)
            val delta = if (before != null && after != null && after >= before) after - before else null
            recordAppendWork(delta, beforeComplete && basisWorkComplete(afterWork))
        } catch (failure: Throwable) {
            appendUnknownWork = saturatedAdd(appendUnknownWork, 1)
            throw failure
        } finally {
            clearPendingAppendSolve()
        }
    }

    private fun retirePendingAppendSolve() {
        solver?.let { recordPendingAppendSolve(it) }
        clearPendingAppendSolve()
    }

    private fun clearPendingAppendSolve() {
        pendingAppendSolve = false
        pendingAppendSolveOwner = null
        pendingAppendSolveWork = null
        pendingAppendSolveWorkComplete = false
    }

    private fun prepared(
        next: LpExactState,
        token: ExecutionControl,
        recordRejectedAppendWork: Boolean = false,
        warm: Basis? = null,
        workBudget: Long = preparationCeiling(workLimit),
        ordinaryBudget: Long = preparationCeiling(monolithicPreparationWork ?: workLimit),
        allowComponents: Boolean = componentSplit,
    ): Pair<RetainedLpSolver, Basis>? {
        preparationAttempts++
        var candidate: RetainedLpSolver? = null
        var accepted = false
        var failure: Throwable? = null
        val remainingPreparation = if (preparationWorkLimit == Long.MAX_VALUE) Long.MAX_VALUE
        else (preparationWorkLimit - preparationWork).coerceAtLeast(0L)
        val componentBudget = minOf(workBudget, remainingPreparation)
        val fallbackBudget = minOf(ordinaryBudget, remainingPreparation)
        val projection = LpProjectionMeter(
            workLimit = componentBudget,
            allocationLimit = (preparationAllocationLimit - preparationAllocation).coerceAtLeast(0L),
            cancellation = token,
        )
        var constructionBound = 0L
        var constructionStarted = false
        var constructionReported = false
        try {
            if (token() || next.model.m > maxRetainedRows) return null
            var inspectComponents = allowComponents && componentBudget > 0L && warm == null &&
                next.model.n > 0 && next.model.m >= 2 &&
                declinedComponentMatrix?.sameMatrix(next.model) != true
            if (inspectComponents && componentAdmission != null) {
                val inspectionWork = next.model.n.toLong() + 1L
                if (inspectionWork > componentBudget) {
                    inspectComponents = false
                } else {
                    projection.reserve(inspectionWork, 0L, matrix = false)
                    val entries = (0 until next.model.n).sumOf { next.model.columnEntries(it).size.toLong() }
                    if (!componentAdmission.inspect(next.model.n, next.model.m,
                            entries.coerceAtMost(Int.MAX_VALUE.toLong()).toInt())
                    ) {
                        declinedComponentMatrix = next.model
                        inspectComponents = false
                    }
                }
            }
            // Both routes need the same numerical projection and scaling bound.
            val projectionBudget = if (inspectComponents) maxOf(componentBudget, fallbackBudget) else fallbackBudget
            projection.setWorkLimit(projectionBudget)
            val working = next.ownerWorkingModel(projection)?.also {
                // The numerical owner refreshes its scaled vectors while adopting this state.
                projection.reserveVectors(next.model)
                // The reserved scaling bound competes with decomposition and numerical preparation.
                val bound = LpScalingView.constructionWorkBound(it)
                projection.reserve(bound, 0L, matrix = true)
                constructionBound = bound
            } ?: return null
            if (projection.work >= projectionBudget) return null
            if (inspectComponents && projection.work < componentBudget) {
                projection.restrictWork(componentBudget)
                candidate = try {
                    componentLpSolverOrNull(
                        working, token, projection,
                        { part, childToken, rowOnlyRows ->
                            val remaining = if (componentBudget == Long.MAX_VALUE) 0L
                            else componentBudget - projection.work
                            if (componentBudget != Long.MAX_VALUE && remaining <= 0L) throw LpProjectionStop()
                            constructionStarted = true
                            newPersistentLpSolver(part, childToken, refactorUpdateLimit, iterationLimit,
                                remaining, trackDegeneracy, context.tunedEngineFactory,
                                componentPricing(part, working.n, rowOnlyRows), context.feasibilityTolerance,
                                numericalDeductions = context.numericalDeductions)
                                .also { it.deferUnscaledSourceDiagnostics() }
                        },
                        { parent, parts, solvers, isolated ->
                            ComponentLpSolver(
                                parent, parts, solvers, isolated, context.numericalDeductions,
                                context.feasibilityTolerance, context.tuning,
                            )
                        },
                        accept = componentAdmission?.let { admission ->
                            @InternalKlauseApi
                            object : LpComponentAdmission {
                                override val ownerMergeWork: Long get() = admission.ownerMergeWork

                                override fun inspect(columns: Int, rows: Int, entries: Int): Boolean =
                                    admission.inspect(columns, rows, entries).also {
                                        if (!it) declinedComponentMatrix = next.model
                                    }

                                override fun accepts(shape: LpComponentShape): Boolean = admission.accepts(shape).also {
                                    if (!it) declinedComponentMatrix = next.model
                                }
                            }
                        },
                        maxUnadmittedOwners = context.tuning.maxUnadmittedComponentOwners,
                    )
                } catch (_: LpProjectionStop) {
                    if (monolithicPreparationWork == null || token() || token.admission?.exhausted == true) return null
                    null
                }
            }
            val selectedBudget = if (candidate == null) fallbackBudget else componentBudget
            val remainingWork = if (selectedBudget == Long.MAX_VALUE) 0L else selectedBudget - projection.work
            if (selectedBudget != Long.MAX_VALUE && remainingWork <= 0L) return null
            if (candidate == null) {
                if (token() || token.admission?.exhausted == true) return null
                constructionStarted = true
                candidate = newPersistentLpSolver(
                    working,
                    token,
                    refactorUpdateLimit,
                    iterationLimit,
                    when {
                        solveWorkLimit == null -> remainingWork
                        remainingWork == 0L -> solveWorkLimit
                        else -> minOf(remainingWork, solveWorkLimit)
                    },
                    trackDegeneracy,
                    context.tunedEngineFactory,
                    pricing,
                    context.feasibilityTolerance,
                    numericalDeductions = context.numericalDeductions,
                ).also { it.deferUnscaledSourceDiagnostics() }
            }
            createdOwners++
            peakOwners = maxOf(peakOwners, createdOwners - closedOwners)
            if (!candidate.adopt(next, token)) return null
            val basis = runFinally(last = {
                val reported = candidate.lastMetrics
                preparationWork = saturatedAdd(preparationWork, reported.workOps)
                constructionReported = when (val current = candidate) {
                    is ComponentLpSolver -> current.constructionReportComplete
                    else -> reported.preparationOps > 0L
                }
                if (constructionReported) constructionWork = saturatedAdd(constructionWork, reported.preparationOps)
                preparationRefactorizations += candidate.lastRefactorizations
            }) {
                when (val current = candidate) {
                    is PersistentLpSolver -> if (warm == null) current.prepareLogicals(token) else
                        current.prepareBasis(warm, token)
                    is ComponentLpSolver -> current.prepareLogicals(token, remainingWork)
                    else -> null
                }
            } ?: return null
            if (!basis.validFor(next.model) || (warm == null &&
                    (basis.basicVars.indices.any { basis.basicVars[it] != next.model.n + it } ||
                        basis.status.indices.any { (basis.status[it] == VarStatus.BASIC) != (it >= next.model.n) })) ||
                token()
            ) {
                return null
            }
            preparationSuccesses++
            accepted = true
            return candidate to basis
        } catch (_: LpProjectionStop) {
            return null
        } catch (_: BasisArithmeticException) {
            return null
        } catch (primary: Throwable) {
            failure = primary
            throw primary
        } finally {
            preparationWork = saturatedAdd(preparationWork, projection.work)
            preparationAllocation = saturatedAdd(preparationAllocation, projection.allocation)
            if (!constructionStarted || constructionReported) {
                reservedConstructionWork = saturatedAdd(reservedConstructionWork, constructionBound)
            }
            if (!accepted && candidate != null) {
                closeRejectedCandidate(candidate, recordRejectedAppendWork, failure)
            }
        }
    }

    private fun closeRejectedCandidate(candidate: RetainedLpSolver, recordWork: Boolean, primary: Throwable?) {
        runFinally({ closeOwner(candidate, primary) }) {
            if (recordWork) primary.suppressing { recordAppendWork(appendBasisLifecycleWork(candidate)) }
        }
    }

    private fun closeOwner(owner: RetainedLpSolver, primary: Throwable? = null) {
        try {
            primary.suppressing { owner.close() }
        } finally {
            closedOwners++
        }
    }

    private fun componentPricing(): LpPricingOptions = componentAdmission?.let {
        pricing.copy(basisEntryLimit = minOf(pricing.basisEntryLimit, it.basisEntryLimit),
            basisWorkLimit = minOf(pricing.basisWorkLimit, it.basisWorkLimit))
    } ?: pricing

    private fun componentPricing(part: LpModel, columns: Int, rowOnlyRows: Int): LpPricingOptions =
        componentPricing().componentShare(part.n, columns, rowOnlyRows)

    override fun close() {
        requireAvailable()
        if (closed) return
        discardFloatProgress()
        closed = true
        exactAttachment?.onClose()
        val current = solver
        solver = null
        if (current != null) closeOwner(current)
    }
}

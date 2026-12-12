package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.BigFraction

// Blocks of columns coupled by shared rows solve as separate [LpModel]s and stitch into one full-model
// [FloatLpResult]. Unlike a neighborhood restriction this is exact: no dropped row shares a variable with a kept one,
// so the stitched optimum, primal and duals equal the monolithic solve's. An infeasible block's Farkas ray, zero on
// the other blocks' rows, refutes the whole model. [isolated] columns sit at the bound their cost prefers; an infinite
// preferred bound makes the LP unbounded, reported as a null result with an unbounded-candidate termination.
// External warm-start handles are not split across blocks. Retained children keep their own bases; compatible
// unchanged blocks also keep their result authority.
internal class ComponentLpSolver(
    private var model: LpModel,
    private var parts: List<LpNeighborhood>,
    private var solvers: List<LpSolver>,
    private val isolated: IntArray,
    private val numericalDeductions: Boolean = false,
) : RetainedComponentLpSolverCapability,
    ResumableLpSolver,
    TableauCutSolver {
    private var reusable = arrayOfNulls<FloatLpResult>(parts.size)
    val identity = Any()
    val rowOnlyRows: Int = parts.sumOf { if (it.cols.isEmpty()) it.rows.size else 0 }
    private class CheckedBound(val policy: LpCertificationPolicy, val bound: CertifiedLpBound)
    private var checkedBounds = arrayOfNulls<CheckedBound>(parts.size)
    private var deductions = ComponentLpDeductionCache(parts.size)
    private var activeSolve: LpSolveCursor<FloatLpResult?>? = null
    private var activeChild: LpSolver? = null
    private var activeStaging: LpComponentStaging? = null
    private var solveStarted = false
    var queryAllowance: LpFloatAllowance? = null
    private val certificationKey = if (model.exactState == null) exactLpStateKey(model) else null
    private var blockResults: List<FloatLpResult?>? = null
    private var solveOrder = parts.indices.sortedWith(
        compareBy<Int> { parts[it].model.m.toLong() + parts[it].model.n }.thenBy { it },
    )
    private var metrics = LpSolveMetrics()
    override var lastDegenerateColumns: Int = 0
        private set
    override var lastColumns: Int = 0
        private set
    var lastReservedConstructionWork: Long = 0L
        private set
    var lastLocalEditDecline: LpComponentEditDecline? = null
        private set
    var constructionReportComplete = false
        private set
    internal var isClosed = false
        private set
    private var continuationTarget: Basis? = null
    override var recessionDirection: DoubleArray? = null
        private set
    override var floatRecession: FloatLpRecession? = null
        private set
    override var solvedExactState: LpExactState? = null
        get() = field.takeIf { activeSolve == null }
        private set
    override var lastTermination: LpFloatTermination? = null
        private set

    override val lastMetrics: LpSolveMetrics
        get() {
            val staged = activeStaging?.let { metrics + it.metrics } ?: metrics
            return activeChild?.let { staged + it.lastMetrics } ?: staged
        }
    override val lastPivots: Int get() = lastMetrics.pivots
    override val lastWorkOps: Long get() = lastMetrics.workOps
    override val lastRefactorizations: Int get() = lastMetrics.let {
        it.initialRefactorizations + it.warmStartRefactorizations + it.singularRecoveryRefactorizations +
            it.updateLimitRefactorizations + it.backendRequestedRefactorizations +
            it.reconcileRecoveryRefactorizations + it.numericalRecoveryRefactorizations + it.primalRefactorizations
    }
    override val currentWork: Long get() = metrics.workOps + (activeStaging?.work ?: 0L) +
        when (val child = activeChild) {
            is ResumableLpSolver -> child.currentWork
            null -> 0L
            else -> child.lastMetrics.workOps
        }

    override fun deferUnscaledSourceDiagnostics() {
        for (solver in solvers) solver.deferUnscaledSourceDiagnostics()
    }

    private class FailedBlock(val part: LpNeighborhood, val ray: DoubleArray, val matchingState: Boolean)

    private var failedBlock: FailedBlock? = null
    private var liftedInfeasibleRay: DoubleArray? = null
    override val infeasibleRay: DoubleArray?
        get() {
            val failed = failedBlock ?: return null
            return liftedInfeasibleRay ?: DoubleArray(model.m).also { lifted ->
                for (row in failed.ray.indices) lifted[failed.part.rows[row]] = failed.ray[row]
                liftedInfeasibleRay = lifted
            }
        }

    @Suppress("TooGenericExceptionCaught")
    override fun close() {
        if (isClosed) return
        isClosed = true
        val pending = activeSolve
        activeSolve = null
        var failure: Throwable? = null
        try {
            if (pending?.isAdvancing != true) pending?.close()
        } catch (cleanup: Throwable) {
            failure = cleanup
        }
        clearEvidence()
        reusable.fill(null)
        checkedBounds.fill(null)
        deductions.clear()
        closeComponentSolvers(solvers, failure)
        failure?.let { throw it }
    }

    override fun solve(warm: Basis?): FloatLpResult? {
        check(activeSolve == null) { "LP solve is suspended" }
        queryAllowance?.let { allowance ->
            return openSolve(allowance).use { cursor ->
                when (val step = cursor.advance()) {
                    is LpSolveStep.Completed -> step.value
                    LpSolveStep.Paused -> error("synchronous LP solve suspended")
                }
            }
        }
        solveStarted = true
        return immediateLpSolve { invoke { s -> s.solve(null) } }
    }

    override fun solvePrimal(warm: Basis?): FloatLpResult? {
        check(activeSolve == null) { "LP solve is suspended" }
        solveStarted = true
        return immediateLpSolve { invoke { s -> s.solvePrimal(null) } }
    }

    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
        check(activeSolve == null) { "LP solve is suspended" }
        solveStarted = true
        return immediateLpSolve {
            invoke(allowance) { solver ->
                check(solver is RetainedLpSolver)
                solver.resolveBounds(remainingAllowance(allowance))
            }
        }
    }

    @Suppress("TooGenericExceptionCaught")
    override fun openSolve(allowance: LpFloatAllowance?, retainFundingStop: Boolean): LpSolveCursor<FloatLpResult?> {
        check(!isClosed && activeSolve == null) { "LP solve is closed or suspended" }
        return LpSolveCursor<FloatLpResult?>(completed = { activeSolve = null }) {
            val reuse = solveStarted
            solveStarted = true
            invoke(allowance) { child ->
                checkpoint(metrics.workOps)
                var started = false
                try {
                    if (child is ResumableLpSolver) {
                        child.openSolve(remainingAllowance(allowance), retainFundingStop).use { cursor ->
                            activeChild = child
                            started = true
                            var step = cursor.advance(shouldPause = { shouldPause(currentWork) })
                            while (step is LpSolveStep.Paused) {
                                pauseAt(currentWork)
                                step = cursor.advance(shouldPause = { shouldPause(currentWork) })
                            }
                            (step as LpSolveStep.Completed<FloatLpResult?>).value
                        }
                    } else {
                        activeChild = child
                        started = true
                        if (reuse) {
                            check(child is RetainedLpSolver)
                            child.resolveBounds(remainingAllowance(allowance))
                        } else {
                            child.solve(null)
                        }
                    }
                } catch (failure: Throwable) {
                    if (started) metrics += child.lastMetrics
                    throw failure
                } finally {
                    activeChild = null
                }
            }
        }.also { activeSolve = it }
    }

    override fun adopt(state: LpExactState, token: ExecutionControl): Boolean = adopt(state, token, null)

    @Suppress("TooGenericExceptionCaught") // Retire every child when adoption fails, whatever the exception.
    internal fun adopt(state: LpExactState, token: ExecutionControl, projection: LpProjectionMeter?): Boolean {
        if (activeSolve != null) return false
        val previous = model.exactState ?: return false
        if (isClosed || !previous.sameMatrix(state) || token() || solvers.any { it !is RetainedLpSolver }) return false
        val nextModel = state.ownerWorkingModel(projection ?: LpProjectionMeter(cancellation = token)) ?: return false
        val changes = if (state.rows === previous.rows) state.projectedScalarChanges(model, nextModel) else null
        val nextParts = ArrayList<LpNeighborhood>(parts.size)
        for (part in parts) {
            if (token()) return false
            val affected = changes == null || part.readsScalarChange(changes, model.n)
            nextParts += if (affected) part.rebindExact(state, token, projection) ?: return false else part
        }
        if (token()) return false
        try {
            for (index in solvers.indices) {
                if (nextParts[index] !== parts[index]) {
                    reusable[index] = null
                    checkedBounds[index] = null
                    deductions.invalidate(index)
                }
                if (!(solvers[index] as RetainedLpSolver).adopt(
                        checkNotNull(nextParts[index].model.exactState),
                        token,
                    )) {
                    close()
                    return false
                }
            }
            if (token()) {
                close()
                return false
            }
        } catch (primary: Throwable) {
            if (!isClosed) {
                isClosed = true
                clearEvidence()
                reusable.fill(null)
                checkedBounds.fill(null)
                deductions.clear()
                closeComponentSolvers(solvers, primary)
            }
            throw primary
        }
        model = nextModel
        parts = nextParts
        clearEvidence()
        return true
    }

    private fun clearEvidence() {
        blockResults = null
        solvedExactState = null
        continuationTarget = null
        recessionDirection = null
        floatRecession = null
        failedBlock = null
        liftedInfeasibleRay = null
        lastTermination = null
    }

    @Suppress("TooGenericExceptionCaught") // Child reporting preserves the preparation failure.
    fun prepareLogicals(token: ExecutionControl, workLimit: Long): Basis? {
        metrics = LpSolveMetrics()
        constructionReportComplete = false
        var constructionReports = 0
        lastDegenerateColumns = 0
        lastColumns = 0
        val stop = token or ExecutionControl { workLimit > 0L && currentWork >= workLimit }
        for (solver in solvers) {
            val persistent = solver as? PersistentLpSolver ?: return null
            activeChild = solver
            var preparationFailure: Throwable? = null
            val basis = try {
                persistent.prepareLogicals(stop)
            } catch (primary: Throwable) {
                preparationFailure = primary
                throw primary
            } finally {
                activeChild = null
                reportLpPreparation(preparationFailure) {
                    val reported = persistent.lastMetrics
                    metrics += reported
                    if (reported.preparationOps > 0L) constructionReports++
                    constructionReportComplete = constructionReports == solvers.size
                }
            }
            if (basis == null || stop()) return null
        }
        return componentBasis()
    }

    @Suppress("TooGenericExceptionCaught") // New children are private until the complete local edit can publish.
    fun appendLocalRows(
        state: LpExactState,
        token: ExecutionControl,
        workLimit: Long,
        admission: LpComponentAdmission? = null,
        fork: ((LpSolver, LpModel, LpModel, Basis, ExecutionControl, LpComponentStaging) -> LpScalarFork?)? = null,
        adoptScalars: ((LpSolver, LpModel, LpModel, ExecutionControl, LpComponentStaging) -> LpScalarAdoption?)? = null,
        engine: (LpModel, ExecutionControl, Long) -> PersistentLpSolver,
    ): Boolean {
        check(!isClosed && activeSolve == null)
        metrics = LpSolveMetrics()
        lastReservedConstructionWork = 0L
        lastLocalEditDecline = LpComponentEditDecline.UNAVAILABLE
        val projection = LpProjectionMeter(
            workLimit = workLimit.takeIf { it > 0L } ?: Long.MAX_VALUE, cancellation = token,
        )
        val planner = LpComponentRows(model, parts, state, token, projection)
        val plan = try {
            planner.plan(admission) ?: run {
                lastLocalEditDecline = planner.decline
                return false
            }
        } catch (_: LpProjectionStop) {
            lastLocalEditDecline = if (token() || token.admission?.exhausted == true) {
                LpComponentEditDecline.STOPPED
            } else LpComponentEditDecline.PROJECTION_LIMIT
            return false
        } finally {
            metrics += LpSolveMetrics(workOps = projection.work)
        }
        lastLocalEditDecline = LpComponentEditDecline.CONSTRUCTION
        val origins = IntArray(plan.parts.size) { index ->
            plan.ancestors[index].singleOrNull()?.takeIf { plan.parts[index] === parts[it] } ?: -1
        }
        // A scalar edit can retain the solver without retaining its result authority.
        val retained = BooleanArray(parts.size)
        val scalarEdits = ArrayList<LpScalarAdoption>()
        val replacements = ArrayList<LpSolver>()
        val nextSolvers = ArrayList<LpSolver>(plan.parts.size)
        var published = false
        var scalarCommitStarted = false
        var failure: Throwable? = null
        try {
            val stop = token or ExecutionControl { workLimit > 0L && currentWork >= workLimit }
            for (index in plan.parts.indices) {
                if (stop()) return false
                if (origins[index] >= 0) {
                    retained[origins[index]] = true
                    nextSolvers += solvers[origins[index]]
                    continue
                }
                val nextPart = plan.parts[index]
                val ancestors = plan.ancestors[index]
                val scalarAncestor = ancestors.singleOrNull()?.takeIf {
                    nextPart.rows.contentEquals(parts[it].rows) && nextPart.cols.contentEquals(parts[it].cols)
                }
                if (scalarAncestor != null && adoptScalars != null) {
                    val staging = LpComponentStaging(if (workLimit > 0L) workLimit - metrics.workOps else 0L, token)
                    val adoption = try {
                        adoptScalars(
                            solvers[scalarAncestor], parts[scalarAncestor].model, nextPart.model, token, staging,
                        )
                    } catch (_: LpProjectionStop) {
                        lastLocalEditDecline = if (token() || token.admission?.exhausted == true) {
                            LpComponentEditDecline.STOPPED
                        } else LpComponentEditDecline.PROJECTION_LIMIT
                        return false
                    } finally {
                        metrics += staging.metrics
                        lastReservedConstructionWork += staging.reservedConstructionWork
                    }
                    if (adoption != null) metrics += LpSolveMetrics(componentScalarStages = 1L)
                    if (stop()) return false
                    if (adoption != null) {
                        scalarEdits.add(adoption)
                        retained[scalarAncestor] = true
                        nextSolvers += solvers[scalarAncestor]
                        continue
                    }
                }
                val warmProjection = LpProjectionMeter(
                    workLimit = if (workLimit > 0L) workLimit - metrics.workOps else Long.MAX_VALUE,
                    cancellation = token,
                )
                val warm = try {
                    rowEditBasis(plan, index, warmProjection)
                } catch (_: LpProjectionStop) {
                    lastLocalEditDecline = if (token() || token.admission?.exhausted == true) {
                        LpComponentEditDecline.STOPPED
                    } else LpComponentEditDecline.PROJECTION_LIMIT
                    return false
                } finally {
                    metrics += LpSolveMetrics(workOps = warmProjection.work)
                }
                if (stop()) return false
                val staging = LpComponentStaging(if (workLimit > 0L) workLimit - metrics.workOps else 0L, token)
                activeStaging = staging
                try {
                    val nextModel = nextPart.model
                    val copied = if (scalarAncestor != null && warm != null) {
                        fork?.invoke(solvers[scalarAncestor], parts[scalarAncestor].model,
                            nextModel, warm, token, staging)
                    } else null
                    val remaining = if (copied == null) {
                        staging.reserveConstruction(LpScalingView.constructionWorkBound(nextModel),
                            simplexWorkspaceWork(nextModel.m, nextModel.numVars))
                        staging.beginConstruction() ?: return false
                    } else 0L
                    metrics += when {
                        ancestors.size > 1 -> LpSolveMetrics(componentJoinStages = 1L)
                        scalarAncestor != null -> LpSolveMetrics(componentScalarStages = 1L)
                        else -> LpSolveMetrics(componentRowStages = 1L)
                    }
                    var child: PersistentLpSolver? = null
                    var preparationFailure: Throwable? = null
                    val basis = try {
                        val created = if (copied != null) copied.create() else engine(nextModel, token, remaining)
                        created.also { candidate ->
                            child = candidate
                            replacements += candidate
                            nextSolvers += candidate
                            activeChild = candidate
                        }.let { candidate ->
                            if (warm == null) candidate.prepareLogicals(stop) else candidate.prepareBasis(warm, stop)
                        }
                    } catch (primary: Throwable) {
                        preparationFailure = primary
                        throw primary
                    } finally {
                        activeChild = null
                        reportLpPreparation(preparationFailure) {
                            val reported = child?.lastMetrics?.let {
                                if (copied != null) it.copy(preparationOps = 0L) else it
                            }
                            staging.recordConstruction(reported)
                        }
                    }
                    if (basis == null || !basis.validFor(checkNotNull(plan.parts[index].model.exactState).model) ||
                        stop()
                    ) return false
                    if (copied != null && (child as? RevisedSimplex)?.hasImportedFactors == true) {
                        metrics += LpSolveMetrics(componentScalarCopies = 1L)
                    }
                } catch (_: LpProjectionStop) {
                    lastLocalEditDecline = if (token() || token.admission?.exhausted == true) {
                        LpComponentEditDecline.STOPPED
                    } else LpComponentEditDecline.PROJECTION_LIMIT
                    return false
                } finally {
                    activeStaging = null
                    metrics += staging.metrics
                    lastReservedConstructionWork += staging.reservedConstructionWork
                }
            }
            if (token()) return false
            val retired = publishRowEdits(plan, nextSolvers, origins, retained) {
                if (token()) return false
                scalarCommitStarted = scalarEdits.isNotEmpty()
                scalarEdits.forEach { it.commit() }
            }
            published = true
            metrics += LpSolveMetrics(componentScalarAdoptions = scalarEdits.size.toLong())
            closeComponentSolvers(retired)
            lastLocalEditDecline = null
            return true
        } catch (primary: Throwable) {
            failure = primary
            if (published || scalarCommitStarted) {
                try {
                    close()
                } catch (cleanup: Throwable) {
                    if (cleanup !== primary) primary.addSuppressed(cleanup)
                }
            }
            throw primary
        } finally {
            if (!published) closeComponentSolvers(replacements, failure)
        }
    }

    private inline fun publishRowEdits(
        plan: LpComponentRowPlan,
        nextSolvers: List<LpSolver>,
        origins: IntArray,
        retained: BooleanArray,
        commitScalarEdits: () -> Unit,
    ): List<LpSolver> {
        val retired = solvers.filterIndexed { index, _ -> !retained[index] }
        val nextReusable = Array(plan.parts.size) { index -> origins[index].takeIf { it >= 0 }?.let { reusable[it] } }
        val nextChecked = Array(plan.parts.size) { index ->
            origins[index].takeIf { it >= 0 }?.let { checkedBounds[it] }
        }
        val nextDeductions = deductions.remapped(origins)
        val nextOrder = plan.parts.indices.sortedWith(
            compareBy<Int> { plan.parts[it].model.m.toLong() + plan.parts[it].model.n }.thenBy { it },
        )
        commitScalarEdits()
        model = plan.model
        parts = plan.parts
        solvers = nextSolvers
        reusable = nextReusable
        checkedBounds = nextChecked
        deductions = nextDeductions
        solveOrder = nextOrder
        clearEvidence()
        return retired
    }

    private fun rowEditBasis(plan: LpComponentRowPlan, index: Int, projection: LpProjectionMeter): Basis? {
        val part = plan.parts[index]
        val next = checkNotNull(part.model.exactState).model
        val ancestors = plan.ancestors[index]
        val dimensions = next.numVars.toLong() + next.m
        val oldDimensions = ancestors.sumOf { parts[it].model.numVars.toLong() + parts[it].model.m }
        projection.reserve(4L * (dimensions + oldDimensions), 32L * dimensions + 32L * oldDimensions, matrix = false)
        if (ancestors.size == 1) {
            val previous = parts[ancestors[0]]
            return (solvers[ancestors[0]] as? PersistentLpSolver)?.retainedBasis()?.extended(
                checkNotNull(previous.model.exactState).model, next,
            )
        }
        for (column in part.cols.indices) plan.columnMap[part.cols[column]] = column
        for (row in part.rows.indices) plan.rowMap[part.rows[row]] = row
        val headings = IntArray(next.m) { next.n + it }
        val seats = Array(next.numVars) { VarStatus.BASIC }
        for (ancestor in ancestors) {
            projection.poll()
            val previous = parts[ancestor]
            val basis = (solvers[ancestor] as? PersistentLpSolver)?.retainedBasis() ?: return null
            if (!basis.validFor(checkNotNull(previous.model.exactState).model)) return null
            fun column(local: Int): Int = if (local < previous.cols.size) {
                plan.columnMap[previous.cols[local]]
            } else next.n + plan.rowMap[previous.rows[local - previous.cols.size]]
            for (local in basis.status.indices) seats[column(local)] = basis.status[local]
            for (row in basis.basicVars.indices) {
                headings[plan.rowMap[previous.rows[row]]] = column(basis.basicVars[row])
            }
        }
        return Basis(headings, seats, captureEligible = false).takeIf { it.validFor(next) }
    }

    @Suppress("TooGenericExceptionCaught") // Clear the invocation reason for any child failure.
    private suspend fun invoke(
        allowance: LpFloatAllowance? = null,
        op: suspend (LpSolver) -> FloatLpResult?,
    ): FloatLpResult? = try {
        stitch(allowance, op)
    } catch (primary: Throwable) {
        lastTermination = null
        blockResults = null
        solvedExactState = null
        continuationTarget = null
        recessionDirection = null
        floatRecession = null
        reusable.fill(null)
        checkedBounds.fill(null)
        deductions.clear()
        throw primary
    }

    private fun remainingAllowance(allowance: LpFloatAllowance?): LpFloatAllowance? = allowance?.copy(
        work = if (allowance.work > 0L) (allowance.work - metrics.workOps).coerceAtLeast(1L) else 0L,
        iterations = if (allowance.iterations > 0) (allowance.iterations - metrics.pivots).coerceAtLeast(1) else 0,
    )

    private suspend fun stitch(
        allowance: LpFloatAllowance?,
        op: suspend (LpSolver) -> FloatLpResult?,
    ): FloatLpResult? {
        check(!isClosed)
        clearEvidence()
        metrics = LpSolveMetrics()
        lastDegenerateColumns = 0
        lastColumns = 0
        solvedExactState = model.exactState
        var objective = model.objConstantD
        val primal = DoubleArray(model.n)
        val duals = DoubleArray(model.m)
        val status = Array(model.numVars) { VarStatus.AT_LOWER }
        val basicVars = IntArray(model.m)
        var basicAt = 0
        var pivots = 0
        var maxFill = 0.0
        var maxDensity = 0.0
        var maxDim = 0
        val results = MutableList<FloatLpResult?>(parts.size) { null }
        blockResults = results
        var floatRay: DoubleArray? = null
        fun liftedRay(): DoubleArray = floatRay ?: DoubleArray(model.n).also { floatRay = it }
        fun isolatedRay(): DoubleArray =
            recessionDirection ?: DoubleArray(model.n).also { recessionDirection = it }
        for (j in isolated) {
            val c = model.costD(j)
            val shifted = if (numericalDeductions) {
                val lower = if (model.hasFiniteLower(j)) model.lowerD(j) else Double.NEGATIVE_INFINITY
                val upper = if (model.hasFiniteUpper(j)) model.upperD(j) else Double.POSITIVE_INFINITY
                when {
                    c < 0.0 && upper.isFinite() -> upper
                    c > 0.0 && lower.isFinite() -> lower
                    else -> {
                        if (c != 0.0) isolatedRay()[j] = if (c < 0.0) 1.0 else -1.0
                        (-model.loShiftD(j)).coerceIn(lower, upper)
                    }
                }
            } else if (model.exactState == null) {
                if (c < 0.0) {
                    if (model.hasFiniteUpper(j)) model.upperD(j) else 0.0.also { liftedRay()[j] = 1.0 }
                } else {
                    0.0
                }
            } else {
                (isolatedValue(j) ?: run {
                    isolatedRay()[j] = if (c < 0.0) 1.0 else -1.0
                    feasibleIsolatedValue(j)
                }).toDouble()
            }
            status[j] = when {
                model.fixed(j) -> VarStatus.FIXED
                c < 0.0 && model.hasFiniteUpper(j) -> VarStatus.AT_UPPER
                model.hasFiniteLower(j) && shifted == model.lowerD(j) -> VarStatus.AT_LOWER
                model.hasFiniteUpper(j) && shifted == model.upperD(j) -> VarStatus.AT_UPPER
                else -> VarStatus.FREE
            }
            primal[j] = shifted + model.loShiftD(j)
            objective += c * shifted
        }
        for (k in solveOrder) {
            val part = parts[k]
            val reused = reusable[k]?.takeIf {
                it.optimal && it.exactState === part.model.exactState &&
                    solvers[k].solvedExactState === part.model.exactState
            }
            if (reused == null && allowance != null) {
                lastTermination = when {
                    allowance.work > 0L && metrics.workOps >= allowance.work -> LpFloatTermination.WORK
                    allowance.iterations > 0 && metrics.pivots >= allowance.iterations -> LpFloatTermination.PIVOTS
                    else -> null
                }
                if (lastTermination != null) return null
            }
            metrics += if (reused == null) LpSolveMetrics(componentSolves = 1) else LpSolveMetrics(componentReuses = 1)
            val solved = reused ?: op(solvers[k])
            // An unbounded block stands on its iterate and ray; the other blocks still solve to complete the point.
            val recession = if (solved == null) blockRecession(k) else null
            val r = solved ?: recession?.point ?: run {
                metrics += solvers[k].lastMetrics
                lastTermination = solvers[k].lastTermination
                // A dual-unbounded block is a candidate infeasibility of the whole model: its float
                // ray extends with zeros on the other blocks' rows.
                val child = solvers[k]
                child.infeasibleRay?.let { ray ->
                    failedBlock = FailedBlock(part, ray, child.solvedExactState === part.model.exactState)
                }
                solvers[k].recessionDirection?.let { direction ->
                    val full = DoubleArray(model.n)
                    for (column in direction.indices) full[part.cols[column]] = direction[column]
                    recessionDirection = full
                }
                if (recessionDirection != null) continuationTarget = componentBasis()
                return null
            }
            if (part.model.exactState != null &&
                (r.exactState !== part.model.exactState || solvers[k].solvedExactState !== part.model.exactState)
            ) {
                solvedExactState = null
                return null
            }
            if (reused == null) {
                metrics += solvers[k].lastMetrics
                lastDegenerateColumns += solvers[k].lastDegenerateColumns
                lastColumns += solvers[k].lastColumns
            }
            if (!r.optimal && lastTermination == null) lastTermination = solvers[k].lastTermination
            recession?.direction?.forEachIndexed { column, step -> liftedRay()[part.cols[column]] = step }
            if (recession == null) results[k] = r
            if (part.model.exactState != null && r.optimal) reusable[k] = r
            objective += r.objective - part.model.objConstantD
            val sub = part.model
            for (c in 0 until sub.n) {
                primal[part.cols[c]] = r.primal[c]
                status[part.cols[c]] = r.basis.status[c]
            }
            for (i in 0 until sub.m) {
                duals[part.rows[i]] = r.duals[i]
                status[model.slackCol(part.rows[i])] = r.basis.status[sub.n + i]
            }
            for (b in r.basis.basicVars) {
                basicVars[basicAt++] = if (b < sub.n) part.cols[b] else model.slackCol(part.rows[b - sub.n])
            }
            if (reused == null) pivots += r.pivots
            if (reused == null && r.luMaxFill > maxFill) maxFill = r.luMaxFill
            if (reused == null && r.luMaxDensity > maxDensity) {
                maxDensity = r.luMaxDensity
                maxDim = r.luMaxDim
            }
        }
        val basis = Basis(basicVars, status)
        // A float optimum can violate an exact source row; continuation must retain its full-model target.
        continuationTarget = basis
        val isolatedRay = recessionDirection
        if (isolatedRay != null || floatRay != null) {
            lastTermination = LpFloatTermination.UNBOUNDED_CANDIDATE
            val direction = liftedRay()
            isolatedRay?.forEachIndexed { column, step -> if (step != 0.0) direction[column] = step }
            val point = FloatLpResult(
                Basis(basicVars.copyOf(), status.copyOf(), captureEligible = false),
                model.objectiveD(objective),
                DoubleArray(model.m),
                primal,
                pivots,
                blocks = parts.size,
                optimal = false,
                exactState = model.exactState,
            )
            floatRecession = FloatLpRecession(point, direction)
            return null
        }
        blockResults = results
        if (results.all { it?.optimal == true }) lastTermination = LpFloatTermination.OPTIMAL_CANDIDATE
        return FloatLpResult(
            basis = basis,
            objective = model.objectiveD(objective),
            duals = duals,
            primal = primal,
            pivots = pivots,
            luMaxFill = maxFill,
            luMaxDensity = maxDensity,
            luMaxDim = maxDim,
            blocks = parts.size,
            optimal = results.all { it?.optimal == true },
            warmStarted = metrics.warmHits > 0,
            refactorizations = lastRefactorizations,
            exactState = model.exactState,
        )
    }

    override fun numericalFarkasRay(
        state: LpExactState,
        cancellation: ExecutionControl,
        canCheck: (Long) -> Boolean,
        onAdditionalWork: (Long) -> Unit,
    ): LpComponentRefutation? {
        if (state !== model.exactState || !currentAuthority() || cancellation()) return null
        val failed = failedBlock?.takeIf { it.matchingState } ?: return null
        val child = failed.part.model
        val liftWork = model.m.toLong() + child.m
        if (!canCheck(child.farkasWorkBound() + liftWork)) return null
        var checkedWork = 0L
        val local = floatFarkasRay(child, failed.ray, cancellation) { checkedWork += it }
        if (local == null || cancellation()) {
            // A refused speculative check leaves the ordinary parent route pending.
            onAdditionalWork(checkedWork)
            return null
        }
        if (local.isEmpty()) return LpComponentRefutation(local, failed.part.cols)
        onAdditionalWork(liftWork)
        val lifted = LongArray(model.m)
        for (row in local.indices) {
            if (row % 256 == 0 && cancellation()) {
                onAdditionalWork(checkedWork)
                return null
            }
            lifted[failed.part.rows[row]] = local[row]
        }
        return LpComponentRefutation(lifted, failed.part.cols)
    }

    override fun partialBoundDuals(cancellation: ExecutionControl): DoubleArray? {
        if (!currentAuthority() || cancellation()) return null
        if (lastTermination != LpFloatTermination.WORK && lastTermination != LpFloatTermination.PIVOTS) return null
        val results = blockResults ?: return null
        if (results.all { it == null }) return null
        val duals = DoubleArray(model.m)
        for (index in parts.indices) {
            if (cancellation()) return null
            val result = results[index] ?: continue
            for (row in result.duals.indices) {
                if (row % 256 == 0 && cancellation()) return null
                duals[parts[index].rows[row]] = result.duals[row]
            }
        }
        return duals.takeUnless { cancellation() }
    }

    override fun partialPrimalGuidance(cancellation: ExecutionControl): LpPrimalGuidance? {
        val paused = !isClosed && model.exactState != null && activeSolve?.isAdvancing == false
        if ((!paused && !currentAuthority()) || cancellation()) return null
        val termination = lastTermination
        if (!paused && termination != LpFloatTermination.WORK && termination != LpFloatTermination.PIVOTS &&
            termination != LpFloatTermination.CANCELLED && termination != LpFloatTermination.OPTIMAL_CANDIDATE
        ) return null
        val results = blockResults ?: return null
        val guidance = LpPrimalGuidance(DoubleArray(model.n), BooleanArray(model.n))
        for (index in parts.indices) {
            if (cancellation()) return null
            val result = results[index] ?: continue
            // Suspended traversal keeps returned child buffers separate from its active numerical iterate.
            if (paused && (result.exactState !== parts[index].model.exactState ||
                    solvers[index].solvedExactState !== parts[index].model.exactState)
            ) continue
            if (termination == LpFloatTermination.CANCELLED) {
                val childStop = solvers[index].lastTermination
                if (childStop != LpFloatTermination.OPTIMAL_CANDIDATE && childStop != LpFloatTermination.WORK &&
                    childStop != LpFloatTermination.PIVOTS
                ) continue
            }
            if (!copyPrimalGuidance(parts[index], result, guidance, cancellation)) return null
        }
        return guidance.takeIf { it.known.any { known -> known } && !cancellation() }
    }

    private fun copyPrimalGuidance(
        part: LpNeighborhood,
        result: FloatLpResult,
        guidance: LpPrimalGuidance,
        cancellation: ExecutionControl,
    ): Boolean {
        if (result.primal.size != part.cols.size) return true
        for (column in result.primal.indices) {
            if (column % 256 == 0 && cancellation()) return false
            val value = result.primal[column]
            if (value.isFinite()) {
                guidance.coordinates[part.cols[column]] = value
                guidance.known[part.cols[column]] = true
            }
        }
        return true
    }

    override fun nodeDeductions(
        duals: DoubleArray,
        observer: LpCertificationObserver?,
        policy: LpCertificationPolicy,
        cancellation: ExecutionControl,
        withAlternatives: Boolean,
        sharedMeter: MixedCertificateMeter?,
    ): ComponentLpDeductions? {
        if (!currentAuthority() || recessionDirection != null) return null
        val results = blockResults ?: return null
        if (results.any { it?.optimal != true }) return null
        return deductions.certify(model, parts, isolated, results, duals, observer, policy,
            cancellation, withAlternatives, sharedMeter)
    }

    override fun exactBound(observer: LpCertificationObserver?, policy: LpCertificationPolicy): CertifiedLpBound? {
        val results = boundResults(policy) ?: return null
        var value = model.exactConstant()
        val citedRows = HashSet<Int>()
        val citedSides = ArrayList<LpExactCitedSide>()
        for (index in parts.indices) {
            val part = parts[index]
            val bound = checkedChildBound(index, results[index], observer, policy) ?: return null
            value += bound.value - part.model.exactConstant()
            model.exactState?.let { state ->
                val support = bound.support ?: return null
                for ((row, _) in support.rows) citedRows.add(part.rows[row])
                for (side in support.sides) {
                    val column = if (side.column < part.model.n) part.cols[side.column] else
                        model.slackCol(part.rows[side.column - part.model.n])
                    citedSides += side.copy(
                        column = column,
                        witness = state.activeSide(column, side.upper)?.takeIf { it.side == side.side }?.witness,
                    )
                }
            }
        }
        for (column in isolated) {
            val cost = model.exactCost(column)
            if (!cost.isZero) {
                val upper = cost.signum() < 0
                val side = if (upper) model.exactBounds(column).upper else model.exactBounds(column).lower
                if (side == null) return null
                value += cost * side.number.value
                model.exactState?.let { state ->
                    citedSides += LpExactCitedSide(column, upper, side, state.activeSide(column, upper)?.witness)
                }
            }
        }
        return CertifiedLpBound(
            model.sourceObjective(value),
            support = model.exactState?.let { state ->
                LpExactSupport(state, citedRows.sorted().map { it to state.model.row(it) }, citedSides)
            },
        )
    }

    private fun boundResults(policy: LpCertificationPolicy): List<FloatLpResult?>? {
        if (!currentAuthority()) return null
        val results = blockResults ?: return null
        if (results.any { it == null }) {
            if (model.exactState == null) return null
            if (lastTermination != LpFloatTermination.WORK && lastTermination != LpFloatTermination.PIVOTS) return null
            if (results.all { it == null } && checkedBounds.none { it?.policy === policy }) return null
        }
        return results
    }

    private fun checkedChildBound(
        index: Int,
        result: FloatLpResult?,
        observer: LpCertificationObserver?,
        policy: LpCertificationPolicy,
    ): CertifiedLpBound? {
        checkedBounds[index]?.takeIf { it.policy === policy }?.let { return it.bound }
        val part = parts[index]
        if (result == null) return certifyLpBound(part.model, DoubleArray(part.model.m), observer, policy)
        return certifyLpBound(part.model, result.duals, observer, policy)?.also {
            if (part.model.exactState != null) checkedBounds[index] = CheckedBound(policy, it)
        }
    }

    override fun exactWitness(
        observer: LpCertificationObserver?,
        policy: LpCertificationPolicy,
        cancellation: ExecutionControl,
    ): ExactLpWitness? {
        if (!currentAuthority() || recessionDirection != null || cancellation()) return null
        val results = blockResults ?: return null
        if (results.any { it == null }) return null
        val point = MutableList(model.n) { model.exactShift(it) }
        for (index in parts.indices) {
            val part = parts[index]
            if (cancellation()) return null
            val result = results[index] ?: return null
            val exact = verifyExactBasis(
                part.model,
                result.basis,
                cache = solvers[index].exactBasisCache ?: ExactBasisCache(),
                cancellation = cancellation,
                observer = observer,
            )
            if (exact.singularRank != null) solvers[index].rejectSingularBasis(part.model, result.basis)
            val witness = policy.acceptNullable(
                LpCertifier.EXACT_BASIS,
                exact.witness,
            ) ?: policy.acceptNullable(
                LpCertifier.EXACT_POINT,
                exactPointWitness(part.model, result.primal, observer),
            ) ?: return null
            for (column in part.cols.indices) point[part.cols[column]] = witness.primal[column]
        }
        for (column in isolated) {
            point[column] += isolatedValue(column) ?: return null
        }
        return checkedLpWitness(model, point)
    }

    // Independent blocks need not fit one float-to-rational denominator search. Reconstruct each
    // proposal, then check every lifted coordinate against the parent relaxation.
    internal fun reconstructComponentPoint(
        limits: ReconstructionLimits,
        token: ExecutionControl,
        onWork: (Long, Long) -> Unit,
    ): ExactLpWitness? {
        if (isClosed || activeSolve != null || solvedExactState !== model.exactState || token()) return null
        val results = blockResults ?: return null
        var remaining = limits
        fun charge(work: Long, allocation: Long) {
            remaining = remaining.copy(maxWork = remaining.maxWork - work,
                maxAllocation = remaining.maxAllocation - allocation)
            onWork(work, allocation)
        }
        val copyWork = 8L * model.n + parts.size
        val storage = 16L * model.n
        if (copyWork >= remaining.maxWork || storage >= remaining.maxAllocation) return null
        charge(copyWork, storage)
        val point = MutableList(model.n) { BigFraction.ZERO }
        for (index in parts.indices) {
            if (token() || remaining.maxWork == 0L || remaining.maxAllocation == 0L) return null
            val result = results[index]?.takeIf { it.optimal } ?: return null
            val part = parts[index]
            val checked = reconstructCertificate(part.model, primal = result.primal, basis = result.basis,
                cancellation = token, limits = remaining, claim = LpClaim.FEASIBLE_COMPLETION)
            charge(checked.metrics.work, checked.metrics.allocation)
            val child = checked.witness ?: return null
            for (column in part.cols.indices) {
                if (column % 256 == 0 && token()) return null
                point[part.cols[column]] = child.primal[column]
            }
        }
        for (column in isolated) {
            if (token()) return null
            point[column] = model.exactShift(column) + (isolatedValue(column) ?: return null)
        }
        if (token() || remaining.maxWork == 0L || remaining.maxAllocation == 0L) return null
        val checked = reconstructRationalCertificate(model, point, cancellation = token, limits = remaining)
        charge(checked.metrics.work, checked.metrics.allocation)
        return checked.witness?.takeUnless { token() }
    }

    private fun currentAuthority(): Boolean = !isClosed && activeSolve == null && if (model.exactState != null) {
        solvedExactState === model.exactState
    } else {
        certificationKey?.let { exactLpStateKey(model)?.contentEquals(it) } == true
    }

    override fun tableauCuts(request: TableauCutRequest): TableauCuts {
        if (!currentAuthority() || recessionDirection != null ||
            blockResults?.all { it?.optimal == true } != true || request.empty
        ) return TableauCuts.EMPTY
        val gomory = ArrayList<Cut>()
        val mir = ArrayList<Cut>()
        var metrics = TableauCutMetrics()
        for (index in parts.indices) {
            val gomoryCap = request.gomoryCuts - gomory.size
            val mirCap = request.mirCuts - mir.size
            if ((gomoryCap == 0 && mirCap == 0) || request.cancellation()) break
            val owner = solvers[index] as? TableauCutSolver ?: continue
            val part = parts[index]
            val local = owner.tableauCuts(TableauCutRequest(gomoryCap, mirCap, request.cancellation, request.charge))
            metrics += local.metrics
            liftLocalCuts(part, local.gomory, gomory, request.gomoryCuts)
            liftLocalCuts(part, local.mir, mir, request.mirCuts)
        }
        return TableauCuts(gomory, mir, metrics)
    }

    private fun liftLocalCuts(part: LpNeighborhood, local: List<Cut>, into: MutableList<Cut>, maxCuts: Int) {
        for (cut in local) {
            if (into.size == maxCuts) return
            val proof = cut.tableau ?: continue
            if (proof.model !== part.model) continue
            into += Cut(
                cut.cols.map { part.cols[it] }.toIntArray(), cut.coeffs, cut.rel, cut.rhs,
                tableau = TableauCutProvenance(
                    model,
                    proof.columns.map { it.copy(column = part.cols[it.column]) },
                    proof.rows.map { row ->
                        CutInputRow(
                            part.rows[row.index], row.global, row.multiplier, row.rhs, row.relation,
                            row.columns.map { part.cols[it] }.toIntArray(), row.coefficients,
                            row.premises, row.exactPremises,
                        )
                    },
                    proof.divisor, proof.mir, proof.reduction,
                ),
            )
        }
    }

    private fun isolatedValue(column: Int): BigFraction? {
        val cost = model.exactCost(column)
        val bounds = model.exactBounds(column)
        if (!bounds.consistent) return null
        if (cost.signum() < 0) return bounds.upper?.number?.value
        if (cost.signum() > 0) return bounds.lower?.number?.value
        return feasibleIsolatedValue(column)
    }

    private fun feasibleIsolatedValue(column: Int): BigFraction {
        val bounds = model.exactBounds(column)
        val lower = bounds.lower
        val upper = bounds.upper
        if (lower != null && upper != null) {
            return (lower.number.value + upper.number.value) * BigFraction.ofLong(2L).reciprocal()
        }
        if (lower != null && (lower.number.value.signum() > 0 || lower.strict)) {
            return lower.number.value + if (lower.strict) BigFraction.ONE else BigFraction.ZERO
        }
        if (upper != null && (upper.number.value.signum() < 0 || upper.strict)) {
            return upper.number.value - if (upper.strict) BigFraction.ONE else BigFraction.ZERO
        }
        return BigFraction.ZERO
    }

    override fun continuationBasis(model: LpModel): Basis? {
        if (model.exactState !== this.model.exactState || !currentAuthority()) return null
        val basis = continuationTarget ?: return null
        return Basis(basis.basicVars.copyOf(), basis.status.copyOf(), captureEligible = false)
    }

    private fun blockRecession(index: Int): FloatLpRecession? {
        val child = solvers[index]
        val state = parts[index].model.exactState
        return child.floatRecession?.takeIf {
            child.lastTermination == LpFloatTermination.UNBOUNDED_CANDIDATE &&
                (state == null || child.solvedExactState === state)
        }
    }

    private fun componentBasis(): Basis {
        val status = Array(model.numVars) { column ->
            when {
                model.fixed(column) -> VarStatus.FIXED
                model.hasFiniteLower(column) -> VarStatus.AT_LOWER
                model.hasFiniteUpper(column) -> VarStatus.AT_UPPER
                else -> VarStatus.FREE
            }
        }
        val basic = IntArray(model.m)
        for (index in parts.indices) {
            val part = parts[index]
            val sub = part.model
            val basis = solvers[index].continuationBasis(sub) ?: Basis(
                IntArray(sub.m) { sub.slackCol(it) },
                Array(sub.numVars) { if (it >= sub.n) VarStatus.BASIC else status[part.cols[it]] },
            )
            for (column in 0 until sub.numVars) {
                val parent = if (column < sub.n) part.cols[column] else model.slackCol(part.rows[column - sub.n])
                status[parent] = basis.status[column]
            }
            for (row in basis.basicVars.indices) {
                val column = basis.basicVars[row]
                basic[part.rows[row]] = if (column < sub.n) part.cols[column] else
                    model.slackCol(part.rows[column - sub.n])
            }
        }
        return Basis(basic, status, captureEligible = false)
    }
}

// Null for fewer than two row-coupled blocks. Empty structural rows form a separate logical-column child that keeps
// their feasibility and objective authority.
internal fun componentLpSolverOrNull(
    model: LpModel,
    cancellation: ExecutionControl,
    engine: (LpModel, ExecutionControl) -> LpSolver,
): ComponentLpSolverCapability? = componentLpSolverOrNull(model, cancellation, engine,
    { parent, parts, solvers, isolated -> ComponentLpSolver(parent, parts, solvers, isolated) })

internal fun <T : ComponentLpSolverCapability> componentLpSolverOrNull(
    model: LpModel,
    cancellation: ExecutionControl,
    engine: (LpModel, ExecutionControl) -> LpSolver,
    component: (LpModel, List<LpNeighborhood>, List<LpSolver>, IntArray) -> T,
    projection: LpProjectionMeter? = null,
): T? = componentLpSolverOrNull(model, cancellation, projection,
    { part, token, _ -> engine(part, token) }, component)

@Suppress("TooGenericExceptionCaught") // Construction owns every child it created, whatever the failure.
internal fun <T : ComponentLpSolverCapability> componentLpSolverOrNull(
    model: LpModel,
    cancellation: ExecutionControl,
    projection: LpProjectionMeter?,
    engine: (LpModel, ExecutionControl, Int) -> LpSolver,
    component: (LpModel, List<LpNeighborhood>, List<LpSolver>, IntArray) -> T,
    accept: LpComponentAdmission? = null,
): T? {
    val n = model.n
    val m = model.m
    if (n == 0 || m < 2) return null
    if (accept != null) projection?.reserve(1L, 0L, matrix = false)
    if (accept?.inspect(n, m, model.doubleView?.rowIdx?.size ?: model.csc.rowIdx.size) == false) return null
    val rowIndex = model.rowIndex(projection)
    projection?.reserve(5L * n + 4L * m + 4L * rowIndex.colIdx.size + 1L,
        16L * n + 12L * m, matrix = true)
    // Union-find over columns sharing a row.
    val partition = IntDisjointSet(n)
    val inRow = BooleanArray(n)
    var rowOnlyRows = 0
    for (i in 0 until m) {
        if (cancellation()) return null
        val from = rowIndex.rowPtr[i]
        val to = rowIndex.rowPtr[i + 1]
        if (from == to) {
            rowOnlyRows++
            continue
        }
        val root = partition.find(rowIndex.colIdx[from])
        inRow[rowIndex.colIdx[from]] = true
        for (p in from + 1 until to) {
            val j = rowIndex.colIdx[p]
            inRow[j] = true
            partition.union(j, root)
        }
    }
    // Order components by first-seen root; a model with a single row-coupled block stays monolithic.
    val blockOf = IntArray(n) { -1 }
    var blocks = 0
    for (j in 0 until n) {
        if (!inRow[j]) continue
        val root = partition.find(j)
        if (blockOf[root] < 0) blockOf[root] = blocks++
    }
    if (blocks < 2) {
        accept?.accepts(LpComponentShape(blocks, m.toLong() * (n.toLong() + m + 1L),
            m.toLong() * (n.toLong() + m + 1L),
            128L * (rowIndex.colIdx.size.toLong() + n + m + blocks) + 4L * m))
        return null
    }

    val children = blocks + if (rowOnlyRows > 0) 1 else 0
    projection?.reserve(n.toLong() + m, 128L * children + 8L * (n.toLong() + m), matrix = true)
    val blockCols = Array(children) { IntArrayList() }
    for (j in 0 until n) if (inRow[j]) blockCols[blockOf[partition.find(j)]].add(j)
    val blockRows = Array(children) { IntArrayList() }
    for (i in 0 until m) {
        val from = rowIndex.rowPtr[i]
        val block = if (from == rowIndex.rowPtr[i + 1]) blocks else blockOf[partition.find(rowIndex.colIdx[from])]
        blockRows[block].add(i)
    }
    projection?.reserve(1L, 64L, matrix = true)
    val groups = LpComponentGroups(blockCols, blockRows, blocks).coarsen(
        model, rowIndex, accept?.ownerMergeWork ?: 0L, cancellation, projection,
    ) ?: return null
    if (accept != null) {
        projection?.reserve(groups.columns.size.toLong() + 1L, 64L, matrix = false)
        val cells = groups.rows.indices.sumOf { index ->
            val rows = groups.rows[index].size.toLong()
            rows * (groups.columns[index].size + rows + 1L)
        }
        val shape = LpComponentShape(
            groups.blocks, m.toLong() * (n.toLong() + m + 1L), cells,
            128L * (rowIndex.colIdx.size.toLong() + n + m + groups.columns.size) + 4L * m,
        )
        if (!accept.accepts(shape) || cancellation()) return null
    }
    if (groups.blocks < 2) return null
    val isolated = IntArrayList()
    for (j in 0 until n) if (!inRow[j]) isolated.add(j)

    val parts = model.componentRestrictions(groups.columns, groups.rows, rowIndex, cancellation, projection)
        ?: return null
    val solvers = ArrayList<LpSolver>(parts.size)
    var published = false
    var failure: Throwable? = null
    try {
        for (part in parts) {
            if (cancellation()) return null
            solvers += engine(part.model, cancellation, rowOnlyRows)
        }
        if (cancellation()) return null
        val owner = component(model, parts, solvers, isolated.toIntArray())
        published = true
        return owner
    } catch (primary: Throwable) {
        failure = primary
        throw primary
    } finally {
        if (!published) closeComponentSolvers(solvers, failure)
    }
}

internal data class LpComponentShape(
    val blocks: Int,
    val monolithicCells: Long,
    val componentCells: Long,
    val modeledBytes: Long,
)

private fun LpNeighborhood.readsScalarChange(changes: LpProjectedScalarChanges, columns: Int): Boolean {
    fun contains(column: Int): Boolean = if (column < columns) {
        cols.binarySearchInt(column) >= 0
    } else {
        rows.binarySearchInt(column - columns) >= 0
    }
    return changes.bounds.any(::contains) || changes.costs.any(::contains)
}

internal enum class LpComponentEditDecline {
    COLUMNS,
    ROW_COUNT,
    MATRIX,
    ROW_IDENTITY,
    ROW_ONLY,
    CROSS_BLOCK,
    ADMISSION,
    STOPPED,
    PROJECTION_LIMIT,
    REBIND_UNAVAILABLE,
    CONSTRUCTION,
    UNAVAILABLE,
}

// Structural decisions stay fixed for an owner so scalar edits can retain a declined inspection.
internal fun interface LpComponentAdmission {
    fun accepts(shape: LpComponentShape): Boolean
    fun inspect(columns: Int, rows: Int, entries: Int): Boolean = true
    fun declinedEdit(reason: LpComponentEditDecline) {}
    val basisEntryLimit: Long get() = Long.MAX_VALUE
    val basisWorkLimit: Long get() = Long.MAX_VALUE
    val ownerMergeWork: Long get() = 0L
}

private fun LpModel.componentRestrictions(
    blockCols: Array<IntArrayList>,
    blockRows: Array<IntArrayList>,
    rowIndex: LpRowIndex,
    cancellation: ExecutionControl,
    projection: LpProjectionMeter?,
): List<LpNeighborhood>? {
    val parts = ArrayList<LpNeighborhood>(blockCols.size)
    // One scratch buffer for the whole split: a fresh IntArray(m) per component makes the split alone
    // O(components x m), which on a model with many small components outweighs every restriction it
    // performs. Polled per component too - without it a long split never observes the deadline, since
    // the budget is only checked once a solver exists.
    projection?.reserve(m.toLong(), 4L * m, matrix = true)
    val rowMapScratch = IntArray(m) { -1 }
    for (b in blockCols.indices) {
        if (cancellation()) return null
        val entries = (0 until blockRows[b].size).sumOf {
            val row = blockRows[b][it]
            (rowIndex.rowPtr[row + 1] - rowIndex.rowPtr[row]).toLong()
        }
        val dimensions = blockCols[b].size.toLong() + blockRows[b].size
        projection?.reserve(8L * entries + dimensions + 1L,
            128L * (entries + dimensions) + 64L, matrix = true)
        parts.add(
            restrictTo(blockCols[b], blockRows[b], colMap = null, copyCosts = true, rowMapScratch),
        )
    }
    return parts
}

@Suppress("TooGenericExceptionCaught") // Release every child and preserve the original failure.
private fun closeComponentSolvers(solvers: List<LpSolver>, primary: Throwable? = null) {
    var failure = primary
    for (solver in solvers) {
        try {
            solver.close()
        } catch (closeFailure: Throwable) {
            if (failure == null) {
                failure = closeFailure
            } else if (failure !== closeFailure) {
                failure.addSuppressed(closeFailure)
            }
        }
    }
    if (primary == null && failure != null) throw failure
}

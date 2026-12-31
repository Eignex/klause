package com.eignex.klause.lp.bnb

import com.eignex.klause.bnb.BnbBoundChange
import com.eignex.klause.bnb.BnbLocalRow
import com.eignex.klause.bnb.BnbNode
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbPath
import com.eignex.klause.bnb.BnbProbeResult
import com.eignex.klause.bnb.BnbProbeSide
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpRecession
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpLayoutRemap
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpProbeResult
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.adaptedTo
import com.eignex.klause.lp.engine.probeColumn
import com.eignex.klause.lp.primal.LpDiveScope
import com.eignex.klause.lp.primal.LpDiveStep
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongObjectMap
import com.eignex.util.numbers.saturatedAdd

internal val BnbLocalRow.scopedRow: LpScopedRow get() = row as LpScopedRow

internal val BnbNode.lpWarmBasis: Basis? get() = warmBasis as? Basis

internal val BnbNodeLpResult.Optimal.lpBasis: Basis? get() = basis as? Basis

internal fun LpProbeResult.toBnbProbeResult(): BnbProbeResult = BnbProbeResult(
    down = BnbProbeSide(down.objective, down.infeasible, down.iterations),
    up = BnbProbeSide(up.objective, up.infeasible, up.iterations),
)

// Sizes a per-side strong-branching probe work allowance from the base LP's dimensions and nonzeros.
internal fun computeProbeSideWorkLimit(model: LpModel, lpTuning: LpTuning): Long {
    val extent = model.n.toLong() + model.m.toLong() + model.csc.colPtr[model.n].toLong()
    val factor = lpTuning.bounding.sizeBudgetExtentFactor
    val scaled = extent.coerceAtMost(Long.MAX_VALUE / factor) * factor
    return scaled.coerceIn(lpTuning.bounding.initialNodeWorkOps, lpTuning.bounding.maxNodeWorkOps)
}

internal enum class NodeInfeasibleCheck {
    // The ray refutes the model even after any source tolerance slack, so the node can be pruned.
    REFUTED,

    // The ray refutes the unwidened LP (confirming the solve and basis are valid), but not after tolerance slack.
    UNWIDENED_REFUTED,

    // The ray does not refute even the unwidened LP, so a warm start may be numerically trapped and should retry.
    UNREFUTED,
}

internal data class NodeLpSolveOutcome(
    val termination: LpFloatTermination?,
    val result: FloatLpResult?,
    val pivots: Int,
    val paused: Boolean = false,
    val infeasibleCheck: NodeInfeasibleCheck? = null,
    val basisDiscarded: Boolean = false,
)

internal interface BnbPrimalLpScope {
    fun pushScope(stepStop: ExecutionControl): Int

    fun popScope(depth: Int)

    fun assertBoundsAndSolve(
        bounds: List<BnbBoundChange>,
        workLimit: Long,
        iterationLimit: Int,
        stepStop: ExecutionControl,
    ): LpDiveStep

    fun appendRowAndSolve(
        row: LpScopedRow,
        bounds: List<BnbBoundChange>,
        workLimit: Long,
        iterationLimit: Int,
        stepStop: ExecutionControl,
    ): LpDiveStep
}

// Manages LCA-based synchronization of an `LpScopedSolver` with `BnbNode`s (applying Boolean, integer,
// and real column `[l, u]` box updates alongside scoped local linear rows), parent-warm-started node
// LP solves, and LP-iteration-budgeted float strong-branching probes.
internal class BnbNodeLpDriver(
    val solver: LpScopedSolver,
    tuning: BnbTuning = BnbTuning.DEFAULT,
) : AutoCloseable {
    private val compactRetiredRows = tuning.nodeLpCompactRetiredRows
    private val liveReuseMaxPopDepth = tuning.nodeLpLiveReuseMaxPopDepth
    private val unwidenedInfeasibleStreakLimit = tuning.nodeLpUnwidenedInfeasibleStreakLimit
    private val active = BnbPath()
    private var witnessSeq = 1L
    private var nextLocalRowId = 1L
    private var lastSolvedNode: BnbNode? = null
    private var liveBasisReusable = false
    private var lastSolveUsedLive = false
    private var lastSolveUsedWarm = false
    private var shallowBacktrackReusable = false
    private var consecutiveUnwidenedRefuted = 0
    private var pendingFloatNode: BnbNode? = null
    private var pendingFloatUsedLive = false
    private var pendingFloatUsedWarm = false
    private val localRowOrigins = MutableLongObjectMap<Any>()
    private val scopedOriginDepths = IntArrayList()
    private val scopedOriginIds = LongArrayList()
    var onCompacted: ((LpLayoutRemap) -> Unit)? = null

    fun localRowOrigin(rowId: Long): Any? = localRowOrigins[rowId]

    fun hasPendingFloat(node: BnbNode): Boolean = solver.floatPaused && pendingFloatNode === node

    var lastFloatRecession: FloatLpRecession? = null
        private set

    var probeLpWork: Long = 0L
        private set

    // How many nodes of the held path before the last `syncTo` (or `popToRoot`) remained standing.
    val lastSharedNodes: Int get() = active.sharedNodes

    val syncedPathSize: Int get() = active.held.size

    // Synchronize `solver` from its currently loaded node to `target` via their lowest common ancestor.
    // Returns `false` if a bound conflict made `target` infeasible, or null if stopped/declined.
    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    fun syncTo(
        target: BnbNode,
        extraBounds: List<BnbBoundChange> = emptyList(),
        extraRows: List<BnbLocalRow> = emptyList(),
        stop: ExecutionControl = ExecutionControl.Never,
    ): Boolean? {
        if (hasPendingFloat(target) && extraBounds.isEmpty() && extraRows.isEmpty()) return true
        clearPendingFloat()
        var popLevels = 0
        var lcaDepth = 0
        var lcaShared = 0
        shallowBacktrackReusable = false
        val synced = active.move(
            target, keepConflict = true,
            retract = { shared, depth ->
                lcaShared = shared
                lcaDepth = depth
                popLevels = solver.state.depth - depth
                if (popLevels <= 0) {
                    true
                } else if (!solver.pop(depth, stop)) {
                    false
                } else {
                    popOriginsAbove(depth)
                    lastSolvedNode = null
                    true
                }
            },
            afterRetraction = {
                if (popLevels <= 0) {
                    true
                } else {
                    val retired = solver.state.rows.retiredCount
                    val needsCompact = retired > 0 &&
                        (retired >= compactRetiredRows || retired * 2 >= solver.state.rows.size)
                    if (needsCompact && !compactRows(stop)) {
                        false
                    } else {
                        val enterSteps = if (lcaShared == 0) target.depth + 1 else target.depth - lcaDepth
                        if (needsCompact || popLevels > liveReuseMaxPopDepth || enterSteps > liveReuseMaxPopDepth) {
                            liveBasisReusable = false
                            consecutiveUnwidenedRefuted = 0
                        } else if (liveBasisReusable && solver.hasRetainedFactors) {
                            shallowBacktrackReusable = true
                        }
                        true
                    }
                }
            },
        ) { step ->
            if (step.depth > solver.state.depth && !solver.push(stop)) {
                null
            } else {
                applyNodeEdits(step.boundChanges, step.localRows, stop)
            }
        }
        if (synced != true) return synced
        if (extraBounds.isNotEmpty() || extraRows.isNotEmpty()) {
            val applied = applyNodeEdits(extraBounds, extraRows, stop)
            if (applied != true) return applied
        }
        return solver.state.conflict == null
    }

    // Apply additional tightened bounds or local rows at the currently synced node's scope.
    fun applyNodeEdits(
        boundChanges: List<BnbBoundChange>,
        localRows: List<BnbLocalRow>,
        stop: ExecutionControl,
    ): Boolean? {
        if (boundChanges.isNotEmpty() || localRows.isNotEmpty()) clearPendingFloat()
        if (boundChanges.isNotEmpty()) {
            when (solver.assertBounds(buildBoundAssertions(boundChanges), stop)) {
                is LpBoundBatchResult.Declined -> return null
                is LpBoundBatchResult.Conflict -> return false
                is LpBoundBatchResult.Applied -> if (solver.state.conflict != null) return false
            }
        }
        if (localRows.isNotEmpty()) {
            val stamped = stampRows(localRows)
            var permanentIds: HashSet<Long>? = null
            for (i in localRows.indices) {
                if (localRows[i].permanent) {
                    val set = permanentIds ?: HashSet<Long>().also { permanentIds = it }
                    set.add(stamped[i].id)
                }
            }
            if (!solver.append(
                    emptyList(),
                    stamped,
                    scoped = true,
                    token = stop,
                    permanentRows = permanentIds ?: emptySet(),
                )
            ) {
                return null
            }
            // Monolithic LpScopedSolver.append extends and factorizes the live retained basis once via
            // prepareBasis; keep live-reuse tracking so the subsequent solve avoids a redundant refactor.
            if (!liveBasisReusable || !solver.hasRetainedFactors || solver.componentOwnerIdentity != null) {
                forgetLiveBasis()
            }
            val depth = solver.state.depth
            for (i in localRows.indices) {
                val origin = localRows[i].origin ?: continue
                val id = stamped[i].id
                localRowOrigins.put(id, origin)
                if (!localRows[i].permanent) {
                    scopedOriginDepths.add(depth)
                    scopedOriginIds.add(id)
                }
            }
        }
        return solver.state.conflict == null
    }

    // One batch replaces the numerical owner once however many rows the node carries.
    private fun stampRows(localRows: List<BnbLocalRow>): List<LpScopedRow> {
        val firstId = maxOf(solver.state.rows.lastId + 1L, nextLocalRowId)
        nextLocalRowId = firstId + localRows.size
        return localRows.mapIndexed { index, local ->
            val row = local.scopedRow
            val id = firstId + index
            if (row.id == id) row else row.withId(id)
        }
    }

    // Solve the currently synced node LP, reusing the live LU factorization on a direct plunge from
    // `node.parent` and warm-starting from `warm` on a tree jump. When `pause` is supplied, uses
    // resumable simplex continuation so slice preemption preserves factorization and pivot progress.
    fun solveCurrentFloat(
        node: BnbNode,
        warm: Basis?,
        stop: ExecutionControl,
        allowance: LpFloatAllowance? = null,
        pause: (() -> Boolean)? = null,
    ): Pair<LpFloatTermination?, FloatLpResult?> {
        val resuming = hasPendingFloat(node)
        if (!resuming) clearPendingFloat()
        val reuseLive = !resuming && liveBasisReusable && (
            lastSolvedNode === node ||
                (node.parent != null && lastSolvedNode === node.parent) ||
                shallowBacktrackReusable
            )
        lastSolveUsedLive = reuseLive
        lastSolveUsedWarm = reuseLive || (!resuming && warm != null)
        shallowBacktrackReusable = false
        val effectiveWarm = if (resuming || reuseLive) {
            null
        } else {
            warm?.adaptedTo(solver.state.model)
        }
        val attempt = if (resuming || pause != null) {
            solver.advanceFloat(
                quantum = 0L,
                allowance = allowance,
                token = stop,
                warm = effectiveWarm,
                shouldPause = pause ?: { false },
            )
        } else if (effectiveWarm != null && allowance != null) {
            solver.solveRefinementFloat(effectiveWarm, stop, allowance)
        } else {
            solver.solveFloat(warm = effectiveWarm, token = stop, allowance = allowance)
        }
        if (solver.floatPaused) {
            pendingFloatNode = node
            return null to null
        }
        clearPendingFloat()
        val term = solver.lastFloatTermination
        val solvedClean = term == LpFloatTermination.OPTIMAL_CANDIDATE ||
            term == LpFloatTermination.INFEASIBLE_CANDIDATE
        lastSolvedNode = node.takeIf { solvedClean }
        liveBasisReusable = solvedClean
        lastFloatRecession = attempt?.first?.floatRecession
        return term to attempt?.second
    }

    // Solve the currently synced node LP. When live retained LU factors fail numerically or return a spurious
    // `UNREFUTED` infeasibility candidate, refactorize a saved `warm` basis before falling back to a single cold
    // start. When the ray refutes the unwidened LP (`UNWIDENED_REFUTED`) and is only kept open by source tolerance
    // slack, keep the clean live basis without retrying cold. Returns the last attempt with the pivots of all
    // attempts, or `paused = true` when preempted mid-LP with state kept.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    fun solveNodeFloat(
        node: BnbNode,
        warm: Basis?,
        stop: ExecutionControl,
        stats: LpStatsSink,
        pause: (() -> Boolean)? = null,
        allowance: LpFloatAllowance? = null,
        checkInfeasible: ((ExecutionControl) -> NodeInfeasibleCheck)? = null,
    ): NodeLpSolveOutcome {
        var pivots = 0
        var lastUsedLive = false
        var lastUsedWarm = false
        fun attempt(basis: Basis?): Pair<LpFloatTermination?, FloatLpResult?> {
            val resuming = hasPendingFloat(node)
            val resumedUsedLive = pendingFloatUsedLive
            val resumedUsedWarm = pendingFloatUsedWarm
            if (!resuming) stats.observeSolve()
            val solved = solveCurrentFloat(node, basis, stop, allowance = allowance, pause = pause)
            val metrics = solver.lastMetrics
            stats.observeEngineCost(LpRoute.NODE, metrics)
            pivots += metrics.pivots
            if (resuming) {
                lastUsedLive = resumedUsedLive
                lastUsedWarm = resumedUsedWarm || metrics.warmHits > 0
            } else {
                lastUsedLive = lastSolveUsedLive
                lastUsedWarm = lastSolveUsedWarm || metrics.warmHits > 0 || basis != null
            }
            if (hasPendingFloat(node)) {
                pendingFloatUsedLive = lastUsedLive
                pendingFloatUsedWarm = lastUsedWarm
            }
            return solved
        }

        fun classifyInfeasible(term: LpFloatTermination?): NodeInfeasibleCheck? =
            if (term == LpFloatTermination.INFEASIBLE_CANDIDATE && checkInfeasible != null && !stop()) {
                checkInfeasible(stop)
            } else {
                null
            }

        val unwidenedEscalated = consecutiveUnwidenedRefuted >= unwidenedInfeasibleStreakLimit

        fun needsRetry(
            term: LpFloatTermination?,
            infeasibleCheck: NodeInfeasibleCheck?,
            escalateUnwidened: Boolean,
        ): Boolean =
            (term == LpFloatTermination.INFEASIBLE_CANDIDATE && (
                infeasibleCheck == NodeInfeasibleCheck.UNREFUTED ||
                    (escalateUnwidened && infeasibleCheck == NodeInfeasibleCheck.UNWIDENED_REFUTED)
                )) ||
                when (term) {
                    LpFloatTermination.OPTIMAL_CANDIDATE,
                    LpFloatTermination.INFEASIBLE_CANDIDATE,
                    LpFloatTermination.UNBOUNDED_CANDIDATE,
                    LpFloatTermination.CANCELLED,
                    LpFloatTermination.PIVOTS,
                    LpFloatTermination.WORK,
                    -> false
                    else -> true
                }

        fun canRetry(): Boolean = !stop() && (pause == null || !pause())

        var solved = attempt(warm)
        if (hasPendingFloat(node)) return NodeLpSolveOutcome(null, null, pivots, paused = true)
        var infeasibleCheck = classifyInfeasible(solved.first)

        if (lastUsedLive && warm != null && canRetry() &&
            needsRetry(solved.first, infeasibleCheck, escalateUnwidened = false)
        ) {
            forgetLiveBasis()
            solver.discardRetainedBasis()
            solved = attempt(warm)
            if (hasPendingFloat(node)) return NodeLpSolveOutcome(null, null, pivots, paused = true)
            infeasibleCheck = classifyInfeasible(solved.first)
        }

        if (lastUsedWarm && canRetry() &&
            needsRetry(solved.first, infeasibleCheck, escalateUnwidened = unwidenedEscalated)
        ) {
            forgetLiveBasis()
            solver.discardRetainedBasis()
            solved = attempt(null)
            if (hasPendingFloat(node)) return NodeLpSolveOutcome(null, null, pivots, paused = true)
            infeasibleCheck = classifyInfeasible(solved.first)
        }

        var basisDiscarded = false
        if (solved.first == LpFloatTermination.INFEASIBLE_CANDIDATE) {
            when (infeasibleCheck) {
                NodeInfeasibleCheck.REFUTED -> consecutiveUnwidenedRefuted = 0
                NodeInfeasibleCheck.UNWIDENED_REFUTED -> if (unwidenedEscalated) {
                    // Drop the stale pre-escalation warm basis, but keep fresh cold-built live factors and restart
                    // the streak window when streak limiting is active so plunge descendants do not repeat cold
                    // starts on every node.
                    basisDiscarded = true
                    if (unwidenedInfeasibleStreakLimit == 0 || lastUsedWarm) {
                        forgetLiveBasis()
                        solver.discardRetainedBasis()
                    } else {
                        consecutiveUnwidenedRefuted = 0
                    }
                } else {
                    consecutiveUnwidenedRefuted++
                }
                NodeInfeasibleCheck.UNREFUTED -> {
                    forgetLiveBasis()
                    solver.discardRetainedBasis()
                    basisDiscarded = true
                    consecutiveUnwidenedRefuted = 0
                }
                null -> Unit
            }
        } else if (solved.first == LpFloatTermination.OPTIMAL_CANDIDATE ||
            solved.first == LpFloatTermination.UNBOUNDED_CANDIDATE
        ) {
            consecutiveUnwidenedRefuted = 0
        } else if (needsRetry(solved.first, infeasibleCheck, escalateUnwidened = false)) {
            forgetLiveBasis()
            solver.discardRetainedBasis()
            basisDiscarded = true
            consecutiveUnwidenedRefuted = 0
        }
        return NodeLpSolveOutcome(
            solved.first,
            solved.second,
            pivots,
            infeasibleCheck = infeasibleCheck,
            basisDiscarded = basisDiscarded,
        )
    }

    // Solve the currently synced node LP once with route/stats accounting (used by root/node cut re-solves).
    fun solveCurrentFloatWithStats(
        node: BnbNode,
        warm: Basis?,
        route: LpRoute,
        stop: ExecutionControl,
        stats: LpStatsSink,
        pause: (() -> Boolean)? = null,
    ): NodeLpSolveOutcome {
        stats.observeSolve()
        val (term, floatRes) = solveCurrentFloat(node, warm, stop, pause = pause)
        val metrics = solver.lastMetrics
        stats.observeEngineCost(route, metrics)
        return NodeLpSolveOutcome(term, floatRes, metrics.pivots, paused = hasPendingFloat(node))
    }

    fun floatRayRefutes(stop: ExecutionControl, rowSlack: DoubleArray? = null): Boolean =
        if (rowSlack == null) solver.floatRayRefutes(stop) else solver.floatRayRefutes(stop, rowSlack)

    fun checkInfeasibleRay(stop: ExecutionControl, rowSlack: DoubleArray? = null): NodeInfeasibleCheck {
        if (rowSlack == null) {
            return if (solver.floatRayRefutes(stop)) NodeInfeasibleCheck.REFUTED else NodeInfeasibleCheck.UNREFUTED
        }
        if (solver.floatRayRefutes(stop, rowSlack)) return NodeInfeasibleCheck.REFUTED
        if (!stop() && solver.floatRayRefutes(stop)) return NodeInfeasibleCheck.UNWIDENED_REFUTED
        return NodeInfeasibleCheck.UNREFUTED
    }

    fun certifyContradiction(workingModel: LpModel?, stop: ExecutionControl): CertifiedLpResult? {
        if (workingModel == null || stop()) return null
        val certified = solver.solve(
            warm = null,
            token = stop,
            claim = LpClaim.CONTRADICTION,
        )
        return certified?.takeIf { it.farkasRay != null || it.rationalConflict != null }
    }

    // Probe `x[column] <= floorValue` and `x[column] >= floorValue + 1` via float dual simplex capped at
    // `iterationLimit` iterations per side, reusing the live LU factorization across probe sides and the
    // following child plunge whenever dual-feasible factors survive. Falls back to `parentBasis` only if
    // live factors are absent or lost (e.g. an iteration/work stop). Runs no exact certification.
    fun probeColumnFloat(
        column: Int,
        floorValue: Long,
        parentBasis: Basis?,
        iterationLimit: Int,
        stop: ExecutionControl,
        workLimit: Long = 0L,
        refutes: ((ExecutionControl) -> Boolean)? = null,
        restartLimit: Int = 0,
    ): BnbProbeResult? {
        if (iterationLimit <= 0 || stop()) return null
        clearPendingFloat()
        var liveFactors = liveBasisReusable
        return try {
            solver.probeColumn(
                column,
                floorValue,
                iterationLimit,
                stop,
                nextWitness = { witnessSeq++ },
                warmBasis = { model ->
                    val warm = if (liveFactors) null else parentBasis?.adaptedTo(model)
                    liveFactors = false
                    warm
                },
                workAllowance = { workLimit },
                refutes = refutes,
                restartLimit = restartLimit,
                onSolved = { metrics -> liveFactors = settleBoundedStep(metrics) },
            )?.toBnbProbeResult()
        } finally {
            // Retain `lastSolvedNode` when live dual-feasible LU factors survived probing so the next
            // candidate or child plunge avoids a redundant refactorization.
            if (!liveFactors) {
                forgetLiveBasis()
            }
        }
    }

    private fun buildBoundAssertions(bounds: List<BnbBoundChange>): List<LpBoundAssertion> {
        val model = solver.state.model
        val depth = solver.state.depth
        val assertions = ArrayList<LpBoundAssertion>(bounds.size)
        for (change in bounds) {
            val origin = model.column(change.column).origin.value
            val shifted = ExactLpNumber.of(if (origin.isZero) change.bound else change.bound - origin)
            assertions.add(
                LpBoundAssertion(
                    column = change.column,
                    upper = change.upper,
                    side = ExactLpSide(shifted, change.strict),
                    witness = witnessSeq++,
                    depth = depth,
                ),
            )
        }
        return assertions
    }

    // Run a scoped primal heuristic (LP diving or RINS) in a pushed scope of `solver`, reusing live LU
    // factors whenever they survive and restoring `solver` to its prior depth in `finally`.
    fun <T> withPrimalScope(
        parentBasis: Basis?,
        stop: ExecutionControl,
        block: (BnbPrimalLpScope) -> T?,
    ): T? {
        if (solver.floatPaused || stop()) return null
        val savedDepth = solver.state.depth
        if (!solver.push(stop)) return null
        clearPendingFloat()
        val dive = LpDiveScope(solver, parentBasis, liveBasisReusable)
        val scope = object : BnbPrimalLpScope {
            override fun pushScope(stepStop: ExecutionControl): Int {
                if (stepStop()) return -1
                val depthBefore = solver.state.depth
                return if (solver.push(stepStop)) depthBefore else -1
            }

            override fun popScope(depth: Int) {
                if (solver.state.depth > depth) {
                    solver.pop(depth, ExecutionControl.Never)
                }
            }

            override fun assertBoundsAndSolve(
                bounds: List<BnbBoundChange>,
                workLimit: Long,
                iterationLimit: Int,
                stepStop: ExecutionControl,
            ): LpDiveStep = dive.solve(
                iterationLimit, stepStop,
                assertions = { buildBoundAssertions(bounds) },
                workLimit = { workLimit },
                settle = { settleBoundedStep(solver.lastMetrics) },
                optimum = { it },
            )

            override fun appendRowAndSolve(
                row: LpScopedRow,
                bounds: List<BnbBoundChange>,
                workLimit: Long,
                iterationLimit: Int,
                stepStop: ExecutionControl,
            ): LpDiveStep {
                val appended = dive.append(iterationLimit, stepStop) { stampRows(listOf(BnbLocalRow(row))) }
                if (!appended) return LpDiveStep.Stopped
                return assertBoundsAndSolve(bounds, workLimit, iterationLimit, stepStop)
            }
        }
        return try {
            block(scope)
        } finally {
            solver.pop(savedDepth, ExecutionControl.Never)
            val retired = solver.state.rows.retiredCount
            val shouldCompact = retired > 0 &&
                (dive.appendedRow || retired >= compactRetiredRows || retired * 2 >= solver.state.rows.size)
            if (shouldCompact && compactRows(ExecutionControl.Never)) {
                dive.liveFactors = false
            }
            if (!dive.liveFactors) {
                forgetLiveBasis()
            }
        }
    }

    private fun compactRows(stop: ExecutionControl): Boolean {
        val remap = LpLayoutRemap(solver.state.model.n, solver.state.rows)
        if (!solver.compact(remap, stop)) return false
        if (!remap.unchanged) onCompacted?.invoke(remap)
        return true
    }

    private fun popOriginsAbove(depth: Int) {
        while (scopedOriginDepths.size > 0 && scopedOriginDepths[scopedOriginDepths.size - 1] > depth) {
            val last = scopedOriginDepths.size - 1
            scopedOriginDepths.removeAtSwap(last)
            val id = scopedOriginIds[last]
            scopedOriginIds.removeAtSwap(last)
            localRowOrigins.remove(id)
        }
    }

    // Append globally valid rows permanently to the base LP without altering the active node scope.
    // Returns false when paused mid-LP, stopped, or when row capacity declines the batch.
    fun appendGlobalRows(rows: List<LpScopedRow>, stop: ExecutionControl): Boolean {
        if (rows.isEmpty()) return true
        if (solver.floatPaused || stop()) return false
        val appended = solver.append(emptyList(), rows, scoped = false, token = stop)
        if (appended) {
            forgetLiveBasis()
        }
        return appended
    }

    // Re-solve the root LP at depth 0 after level-0 bound tightenings or newly appended global cuts.
    fun solveRootFloat(stop: ExecutionControl, stats: LpStatsSink): NodeLpSolveOutcome {
        if (solver.floatPaused || stop() || solver.state.depth != 0) {
            return NodeLpSolveOutcome(null, null, 0)
        }
        clearPendingFloat()
        forgetLiveBasis()
        consecutiveUnwidenedRefuted = 0
        stats.observeSolve()
        val attempt = solver.solveFloat(warm = null, token = stop)
        val metrics = solver.lastMetrics
        stats.observeEngineCost(LpRoute.ROOT, metrics)
        lastFloatRecession = attempt?.first?.floatRecession
        val term = solver.lastFloatTermination
        liveBasisReusable = term == LpFloatTermination.OPTIMAL_CANDIDATE ||
            term == LpFloatTermination.INFEASIBLE_CANDIDATE
        return NodeLpSolveOutcome(term, attempt?.second, metrics.pivots)
    }

    // Pop the LP back to depth 0 while keeping any depth-0 root entry in the held path.
    fun popToRoot(stop: ExecutionControl): Boolean {
        if (solver.floatPaused || stop()) return false
        if (solver.state.depth > 0) {
            if (!solver.pop(0, stop)) return false
            popOriginsAbove(0)
        }
        active.retainRoot()
        forgetLiveBasis()
        consecutiveUnwidenedRefuted = 0
        clearPendingFloat()
        return true
    }

    fun forgetLiveBasis() {
        lastSolvedNode = null
        liveBasisReusable = false
        shallowBacktrackReusable = false
    }

    private fun clearPendingFloat() {
        pendingFloatNode = null
        pendingFloatUsedLive = false
        pendingFloatUsedWarm = false
    }

    // Charges one bounded step to `probeLpWork` and answers whether it left factors the next step can start from.
    private fun settleBoundedStep(metrics: LpSolveMetrics): Boolean {
        probeLpWork = saturatedAdd(probeLpWork, saturatedAdd(metrics.workOps, metrics.preparationOps))
        return solver.lastFloatKeptFactors
    }

    // Reset tracked synced path after root cuts or model compaction change the base LP layout.
    fun resetSyncTracking() {
        active.clear()
        forgetLiveBasis()
        consecutiveUnwidenedRefuted = 0
        clearPendingFloat()
    }

    // Invalidate live-plunge basis reuse without clearing the held path (e.g., after probing another objective).
    fun clearLastSolved() {
        forgetLiveBasis()
        consecutiveUnwidenedRefuted = 0
        clearPendingFloat()
    }

    override fun close() {
        onCompacted = null
        active.clear()
        lastSolvedNode = null
        consecutiveUnwidenedRefuted = 0
        clearPendingFloat()
        localRowOrigins.clear()
        scopedOriginDepths.clear()
        scopedOriginIds.clear()
        solver.close()
    }

    companion object {
        fun open(
            exactModel: ExactLpModel,
            solveContext: LpSolveContext,
            stop: ExecutionControl,
            tuning: BnbTuning = BnbTuning.DEFAULT,
            pricing: LpPricingOptions = LpPricingOptions(),
        ): BnbNodeLpDriver {
            val solver = LpScopedSolver(
                initial = LpExactState(exactModel),
                cancellation = stop,
                context = solveContext,
                pricing = pricing,
            )
            return BnbNodeLpDriver(solver, tuning)
        }
    }
}

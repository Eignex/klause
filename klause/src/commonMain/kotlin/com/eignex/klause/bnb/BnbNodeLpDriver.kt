package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.BnbProbeResult
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpRecession
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpLayoutRemap
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.adaptedTo
import com.eignex.klause.lp.engine.probeColumn
import com.eignex.klause.lp.primal.LpDiveStep
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongObjectMap
import com.eignex.util.numbers.saturatedAdd

internal data class NodeLpSolveOutcome(
    val termination: LpFloatTermination?,
    val result: FloatLpResult?,
    val pivots: Int,
    val paused: Boolean = false,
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
    private var syncedPath: MutableList<BnbNode> = ArrayList()
    private val pendingSteps = ArrayList<BnbNode>()
    private var witnessSeq = 1L
    private var nextLocalRowId = 1L
    private var lastSolvedNode: BnbNode? = null
    private var liveBasisReusable = false
    private var shallowBacktrackReusable = false
    private var pendingFloatNode: BnbNode? = null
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

    // How many nodes of `syncedPath` before the last `syncTo` (or `popToRoot`) remained standing.
    var lastSharedNodes: Int = 0
        private set

    val syncedPathSize: Int get() = syncedPath.size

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
        pendingFloatNode = null
        val lcaIdx = computePathTransition(syncedPath, target, pendingSteps)
        try {
            val lcaDepth = if (lcaIdx == 0) 0 else syncedPath[lcaIdx - 1].depth
            val popLevels = solver.state.depth - lcaDepth
            val didPop = popLevels > 0
            shallowBacktrackReusable = false
            if (didPop) {
                if (!solver.pop(lcaDepth, stop)) {
                    lastSharedNodes = syncedPath.size
                    return null
                }
                popOriginsAbove(lcaDepth)
                lastSolvedNode = null
            }
            while (syncedPath.size > lcaIdx) {
                syncedPath.removeAt(syncedPath.lastIndex)
            }
            lastSharedNodes = lcaIdx
            var didCompact = false
            if (didPop) {
                val retired = solver.state.rows.retiredCount
                if (retired > 0 && (retired >= compactRetiredRows || retired * 2 >= solver.state.rows.size)) {
                    if (!compactRows(stop)) return null
                    didCompact = true
                }
                if (didCompact || popLevels > liveReuseMaxPopDepth || pendingSteps.size > liveReuseMaxPopDepth) {
                    liveBasisReusable = false
                } else if (liveBasisReusable && solver.hasRetainedFactors) {
                    shallowBacktrackReusable = true
                }
            }
            for (i in pendingSteps.lastIndex downTo 0) {
                val step = pendingSteps[i]
                if (step.depth > solver.state.depth) {
                    if (!solver.push(stop)) return null
                }
                val applied = applyNodeEdits(step.boundChanges, step.localRows, stop) ?: return null
                if (!applied) {
                    syncedPath.add(step)
                    return false
                }
                syncedPath.add(step)
            }
            if (extraBounds.isNotEmpty() || extraRows.isNotEmpty()) {
                val applied = applyNodeEdits(extraBounds, extraRows, stop) ?: return null
                if (!applied) return false
            }
            if (solver.state.conflict != null) return false
            return true
        } finally {
            pendingSteps.clear()
        }
    }

    // Apply additional tightened bounds or local rows at the currently synced node's scope.
    fun applyNodeEdits(
        boundChanges: List<BnbBoundChange>,
        localRows: List<BnbLocalRow>,
        stop: ExecutionControl,
    ): Boolean? {
        if (boundChanges.isNotEmpty() || localRows.isNotEmpty()) pendingFloatNode = null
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
                lastSolvedNode = null
                liveBasisReusable = false
                shallowBacktrackReusable = false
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
            val row = local.row
            val id = firstId + index
            if (row.id == id) {
                row
            } else {
                LpScopedRow(
                    id = id,
                    terms = row.terms,
                    rhs = row.rhs,
                    logical = row.logical,
                    metadata = row.metadata,
                    cost = row.cost,
                )
            }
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
        if (!resuming) pendingFloatNode = null
        val reuseLive = !resuming && liveBasisReusable && (
            lastSolvedNode === node ||
                (node.parent != null && lastSolvedNode === node.parent) ||
                shallowBacktrackReusable
            )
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
        pendingFloatNode = null
        val term = solver.lastFloatTermination
        val solvedClean = term == LpFloatTermination.OPTIMAL_CANDIDATE ||
            term == LpFloatTermination.INFEASIBLE_CANDIDATE
        lastSolvedNode = node.takeIf { solvedClean }
        liveBasisReusable = solvedClean
        lastFloatRecession = attempt?.first?.floatRecession
        return term to attempt?.second
    }

    // Solve the currently synced node LP, once more from a cold start when a warm start ends in numerical trouble.
    // Returns the last attempt with the pivots of both, or `paused = true` when preempted mid-LP with state kept.
    fun solveNodeFloat(
        node: BnbNode,
        warm: Basis?,
        stop: ExecutionControl,
        stats: LpStatsSink,
        pause: (() -> Boolean)? = null,
        allowance: LpFloatAllowance? = null,
    ): NodeLpSolveOutcome {
        var pivots = 0
        fun attempt(basis: Basis?): Pair<LpFloatTermination?, FloatLpResult?> {
            if (!hasPendingFloat(node)) stats.observeSolve()
            val solved = solveCurrentFloat(node, basis, stop, allowance = allowance, pause = pause)
            val metrics = solver.lastMetrics
            stats.observeEngineCost(LpRoute.NODE, metrics)
            pivots += metrics.pivots
            return solved
        }
        var solved = attempt(warm)
        if (hasPendingFloat(node)) return NodeLpSolveOutcome(null, null, pivots, paused = true)
        if (!stop() && (pause == null || !pause()) && warm != null) {
            when (solved.first) {
                LpFloatTermination.OPTIMAL_CANDIDATE,
                LpFloatTermination.INFEASIBLE_CANDIDATE,
                LpFloatTermination.UNBOUNDED_CANDIDATE,
                LpFloatTermination.CANCELLED,
                LpFloatTermination.PIVOTS,
                LpFloatTermination.WORK,
                -> Unit
                else -> {
                    solved = attempt(null)
                    if (hasPendingFloat(node)) return NodeLpSolveOutcome(null, null, pivots, paused = true)
                }
            }
        }
        return NodeLpSolveOutcome(solved.first, solved.second, pivots)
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
        pendingFloatNode = null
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
                onSolved = { metrics ->
                    probeLpWork = saturatedAdd(probeLpWork, saturatedAdd(metrics.workOps, metrics.preparationOps))
                    val term = solver.lastFloatTermination
                    liveFactors = term == LpFloatTermination.OPTIMAL_CANDIDATE ||
                        term == LpFloatTermination.INFEASIBLE_CANDIDATE ||
                        ((term == LpFloatTermination.PIVOTS || term == LpFloatTermination.WORK) &&
                            solver.hasRetainedFactors)
                },
            )
        } finally {
            // Retain `lastSolvedNode` when live dual-feasible LU factors survived probing so the next
            // candidate or child plunge avoids a redundant refactorization.
            if (!liveFactors) {
                lastSolvedNode = null
                liveBasisReusable = false
                shallowBacktrackReusable = false
            }
        }
    }

    private fun buildBoundAssertions(bounds: List<BnbBoundChange>): List<LpBoundAssertion> {
        val model = solver.state.model
        val depth = solver.state.depth
        val assertions = ArrayList<LpBoundAssertion>(bounds.size)
        for (change in bounds) {
            val origin = model.column(change.column).origin.value
            val shifted = if (origin.isZero) change.bound else ExactLpNumber.of(change.bound.value - origin)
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
        pendingFloatNode = null
        var liveFactors = liveBasisReusable
        var appendedRow = false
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
            ): LpDiveStep {
                if (stepStop() || iterationLimit <= 0) return LpDiveStep.Stopped
                if (bounds.isNotEmpty()) {
                    when (solver.assertBounds(buildBoundAssertions(bounds), stepStop)) {
                        is LpBoundBatchResult.Declined -> return LpDiveStep.Stopped
                        is LpBoundBatchResult.Conflict -> return LpDiveStep.Infeasible
                        is LpBoundBatchResult.Applied -> if (solver.state.conflict != null) return LpDiveStep.Infeasible
                    }
                }
                val warm = if (liveFactors) null else parentBasis?.adaptedTo(solver.state.model)
                liveFactors = false
                val attempt = solver.solveRefinementFloat(warm, stepStop, LpFloatAllowance(workLimit, iterationLimit))
                val metrics = solver.lastMetrics
                probeLpWork = saturatedAdd(probeLpWork, saturatedAdd(metrics.workOps, metrics.preparationOps))
                val term = solver.lastFloatTermination
                liveFactors = term == LpFloatTermination.OPTIMAL_CANDIDATE ||
                    term == LpFloatTermination.INFEASIBLE_CANDIDATE ||
                    ((term == LpFloatTermination.PIVOTS || term == LpFloatTermination.WORK) &&
                        solver.hasRetainedFactors)
                return when (term) {
                    LpFloatTermination.OPTIMAL_CANDIDATE -> attempt?.second?.let(LpDiveStep::Optimal)
                        ?: LpDiveStep.Stopped
                    LpFloatTermination.INFEASIBLE_CANDIDATE -> LpDiveStep.Infeasible
                    else -> LpDiveStep.Stopped
                }
            }
            override fun appendRowAndSolve(
                row: LpScopedRow,
                bounds: List<BnbBoundChange>,
                workLimit: Long,
                iterationLimit: Int,
                stepStop: ExecutionControl,
            ): LpDiveStep {
                if (stepStop() || iterationLimit <= 0) return LpDiveStep.Stopped
                val stamped = stampRows(listOf(BnbLocalRow(row)))
                if (!solver.append(emptyList(), stamped, scoped = true, token = stepStop)) {
                    return LpDiveStep.Stopped
                }
                appendedRow = true
                liveFactors = false
                return assertBoundsAndSolve(bounds, workLimit, iterationLimit, stepStop)
            }
        }
        return try {
            block(scope)
        } finally {
            solver.pop(savedDepth, ExecutionControl.Never)
            val retired = solver.state.rows.retiredCount
            val shouldCompact = retired > 0 &&
                (appendedRow || retired >= compactRetiredRows || retired * 2 >= solver.state.rows.size)
            if (shouldCompact && compactRows(ExecutionControl.Never)) {
                liveFactors = false
            }
            if (!liveFactors) {
                lastSolvedNode = null
                liveBasisReusable = false
                shallowBacktrackReusable = false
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
            lastSolvedNode = null
            liveBasisReusable = false
            shallowBacktrackReusable = false
        }
        return appended
    }

    // Re-solve the root LP at depth 0 after level-0 bound tightenings or newly appended global cuts.
    fun solveRootFloat(stop: ExecutionControl, stats: LpStatsSink): NodeLpSolveOutcome {
        if (solver.floatPaused || stop() || solver.state.depth != 0) {
            return NodeLpSolveOutcome(null, null, 0)
        }
        pendingFloatNode = null
        lastSolvedNode = null
        liveBasisReusable = false
        shallowBacktrackReusable = false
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

    // Pop the LP back to depth 0 while keeping any depth-0 root entry in `syncedPath`.
    fun popToRoot(stop: ExecutionControl): Boolean {
        if (solver.floatPaused || stop()) return false
        if (solver.state.depth > 0) {
            if (!solver.pop(0, stop)) return false
            popOriginsAbove(0)
        }
        while (syncedPath.size > 0 && syncedPath[syncedPath.lastIndex].depth > 0) {
            syncedPath.removeAt(syncedPath.lastIndex)
        }
        lastSharedNodes = syncedPath.size
        lastSolvedNode = null
        liveBasisReusable = false
        shallowBacktrackReusable = false
        pendingFloatNode = null
        return true
    }

    // Reset tracked synced path after root cuts or model compaction change the base LP layout.
    fun resetSyncTracking() {
        syncedPath.clear()
        lastSharedNodes = 0
        lastSolvedNode = null
        liveBasisReusable = false
        shallowBacktrackReusable = false
        pendingFloatNode = null
    }

    // Invalidate live-plunge basis reuse without clearing `syncedPath` (e.g., after probing another objective).
    fun clearLastSolved() {
        lastSolvedNode = null
        liveBasisReusable = false
        shallowBacktrackReusable = false
        pendingFloatNode = null
    }

    override fun close() {
        onCompacted = null
        syncedPath.clear()
        pendingSteps.clear()
        lastSolvedNode = null
        pendingFloatNode = null
        localRowOrigins.clear()
        scopedOriginDepths.clear()
        scopedOriginIds.clear()
        solver.close()
    }
}

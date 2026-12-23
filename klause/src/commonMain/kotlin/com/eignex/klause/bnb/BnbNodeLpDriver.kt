package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpRecession
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.validFor
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

// Manages LCA-based synchronization of an `LpScopedSolver` with `BnbNode`s (applying Boolean, integer,
// and real column `[l, u]` box updates alongside scoped local linear rows), parent-warm-started node
// LP solves, and LP-iteration-budgeted float strong-branching probes.
internal class BnbNodeLpDriver(
    val solver: LpScopedSolver,
) : AutoCloseable {
    private var syncedPath: MutableList<BnbNode> = ArrayList()
    private var witnessSeq = 1L
    private var nextLocalRowId = 1L
    private var lastSolvedNode: BnbNode? = null

    var lastFloatRecession: FloatLpRecession? = null
        private set

    var probeLpWork: Long = 0L
        private set

    val currentDepth: Int get() = solver.state.depth

    // Synchronize `solver` from its currently loaded node to `target` via their lowest common ancestor.
    // Returns `false` if a bound conflict made `target` infeasible, or null if stopped/declined.
    fun syncTo(
        target: BnbNode,
        extraBounds: List<BnbBoundChange> = emptyList(),
        extraRows: List<BnbLocalRow> = emptyList(),
        stop: ExecutionControl = ExecutionControl.Never,
    ): Boolean? {
        val targetPath = target.pathFromRoot()
        var lcaIdx = 0
        val maxCommon = minOf(syncedPath.size, targetPath.size)
        while (lcaIdx < maxCommon && syncedPath[lcaIdx] === targetPath[lcaIdx]) {
            lcaIdx++
        }
        val lcaDepth = if (lcaIdx == 0) 0 else targetPath[lcaIdx - 1].depth
        if (solver.state.depth > lcaDepth) {
            if (!solver.pop(lcaDepth, stop)) return null
            lastSolvedNode = null
            val retired = solver.state.rows.retiredCount
            if (retired > 0 && (retired >= NODE_LP_COMPACT_RETIRED_ROWS || retired * 2 >= solver.state.rows.size)) {
                if (!solver.compact(stop)) return null
            }
        }
        while (syncedPath.size > lcaIdx) {
            syncedPath.removeAt(syncedPath.lastIndex)
        }
        for (i in lcaIdx until targetPath.size) {
            val step = targetPath[i]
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
    }

    // Apply additional tightened bounds or local rows at the currently synced node's scope.
    fun applyNodeEdits(
        boundChanges: List<BnbBoundChange>,
        localRows: List<BnbLocalRow>,
        stop: ExecutionControl,
    ): Boolean? {
        if (boundChanges.isNotEmpty()) {
            val model = solver.state.model
            val assertions = ArrayList<LpBoundAssertion>(boundChanges.size)
            for (change in boundChanges) {
                val origin = model.column(change.column).origin.value
                val shiftedBound = if (origin.isZero) {
                    change.bound
                } else {
                    ExactLpNumber.of(change.bound.value - origin)
                }
                assertions.add(
                    LpBoundAssertion(
                        column = change.column,
                        upper = change.upper,
                        side = ExactLpSide(shiftedBound, change.strict),
                        witness = witnessSeq++,
                        depth = solver.state.depth,
                    ),
                )
            }
            when (solver.assertBounds(assertions, stop)) {
                is LpBoundBatchResult.Declined -> return null
                is LpBoundBatchResult.Conflict -> return false
                is LpBoundBatchResult.Applied -> if (solver.state.conflict != null) return false
            }
        }
        if (localRows.isNotEmpty() && !solver.append(emptyList(), stampRows(localRows), scoped = true, token = stop)) {
            return null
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
    // `node.parent` and warm-starting from `warm` on a tree jump.
    fun solveCurrentFloat(
        node: BnbNode,
        warm: Basis?,
        stop: ExecutionControl,
        allowance: LpFloatAllowance? = null,
    ): Pair<LpFloatTermination?, FloatLpResult?> {
        val directPlunge = node.parent != null && lastSolvedNode === node.parent
        val effectiveWarm = if (directPlunge) {
            null
        } else {
            adaptBasis(warm)
        }
        val attempt = if (effectiveWarm != null && allowance != null) {
            solver.solveRefinementFloat(effectiveWarm, stop, allowance)
        } else {
            solver.solveFloat(warm = effectiveWarm, token = stop, allowance = allowance)
        }
        lastSolvedNode = node
        lastFloatRecession = attempt?.first?.floatRecession
        return solver.lastFloatTermination to attempt?.second
    }

    // Solve the currently synced node LP, once more from a cold start when a warm start ends in numerical trouble.
    // Returns the last attempt with the pivots of both.
    fun solveNodeFloat(
        node: BnbNode,
        warm: Basis?,
        stop: ExecutionControl,
        stats: LpStatsSink,
    ): Triple<LpFloatTermination?, FloatLpResult?, Int> {
        var pivots = 0
        fun attempt(basis: Basis?): Pair<LpFloatTermination?, FloatLpResult?> {
            stats.observeSolve()
            val solved = solveCurrentFloat(node, basis, stop)
            val metrics = solver.lastMetrics
            stats.observeEngineCost(LpRoute.NODE, metrics)
            pivots += metrics.pivots
            return solved
        }
        var solved = attempt(warm)
        if (!stop() && warm != null) {
            when (solved.first) {
                LpFloatTermination.OPTIMAL_CANDIDATE,
                LpFloatTermination.INFEASIBLE_CANDIDATE,
                LpFloatTermination.UNBOUNDED_CANDIDATE,
                LpFloatTermination.CANCELLED,
                -> Unit
                else -> solved = attempt(null)
            }
        }
        return Triple(solved.first, solved.second, pivots)
    }

    // Probe `x[column] <= floorValue` and `x[column] >= floorValue + 1` via warm-started float dual
    // simplex capped at `iterationLimit` iterations per side. Runs no exact certification. With `checkRefutation` an
    // infeasible side counts only when its float ray refutes it.
    fun probeColumnFloat(
        column: Int,
        floorValue: Long,
        parentBasis: Basis?,
        iterationLimit: Int,
        stop: ExecutionControl,
        workLimit: Long = 0L,
        checkRefutation: Boolean = false,
    ): BnbProbeResult? {
        if (iterationLimit <= 0 || stop()) return null
        val savedDepth = solver.state.depth
        return try {
            val down =
                probeSide(
                    column,
                    upper = true,
                    floorValue,
                    parentBasis,
                    iterationLimit,
                    workLimit,
                    savedDepth,
                    checkRefutation,
                    stop,
                ) ?: return null
            if (stop()) return null
            val up = probeSide(
                column,
                upper = false,
                floorValue + 1L,
                parentBasis,
                iterationLimit,
                workLimit,
                savedDepth,
                checkRefutation,
                stop,
            ) ?: return null
            BnbProbeResult(down, up)
        } finally {
            // Probing moved the live basis off the parent optimum; force warm-start on next node solve.
            lastSolvedNode = null
        }
    }

    @Suppress("LongParameterList")
    private fun probeSide(
        column: Int,
        upper: Boolean,
        endpoint: Long,
        parentBasis: Basis?,
        iterationLimit: Int,
        workLimit: Long,
        savedDepth: Int,
        checkRefutation: Boolean,
        stop: ExecutionControl,
    ): BnbProbeSide? {
        if (!solver.push(stop)) return null
        return try {
            val origin = solver.state.model.column(column).origin.value
            val shifted = if (origin.isZero) {
                ExactLpNumber.of(endpoint)
            } else {
                ExactLpNumber.of(BigFraction.ofLong(endpoint) - origin)
            }
            val ok = solver.assertBound(
                column = column,
                upper = upper,
                side = ExactLpSide(shifted),
                witness = witnessSeq++,
                token = stop,
            )
            if (!ok) return null
            if (solver.state.conflict != null) {
                return BnbProbeSide(objective = null, infeasible = true, iterations = 0)
            }
            val warm = adaptBasis(parentBasis)
            val allowance = LpFloatAllowance(work = workLimit, iterations = iterationLimit)
            val attempt = if (warm != null) {
                solver.solveRefinementFloat(warm, stop, allowance)
            } else {
                solver.solveFloat(warm = null, token = stop, allowance = allowance)
            }
            val metrics = solver.lastMetrics
            probeLpWork = saturatedAdd(probeLpWork, saturatedAdd(metrics.workOps, metrics.preparationOps))
            val iters = metrics.pivots
            val term = solver.lastFloatTermination
            when (term) {
                LpFloatTermination.INFEASIBLE_CANDIDATE -> BnbProbeSide(
                    objective = null,
                    infeasible = !checkRefutation || solver.floatRayRefutes(stop),
                    iterations = iters,
                )
                LpFloatTermination.OPTIMAL_CANDIDATE -> {
                    val obj = attempt?.second?.objective?.takeIf { it.isFinite() }
                    BnbProbeSide(obj, infeasible = false, iterations = iters)
                }
                LpFloatTermination.PIVOTS, LpFloatTermination.WORK -> {
                    // An iteration-capped dual simplex stop still provides a valid lower bound estimate if finite.
                    val obj = attempt?.second?.objective?.takeIf { it.isFinite() }
                    BnbProbeSide(obj, infeasible = false, iterations = iters)
                }
                else -> BnbProbeSide(null, infeasible = false, iterations = iters)
            }
        } finally {
            solver.pop(savedDepth, ExecutionControl.Never)
        }
    }

    // Reset tracked synced path after root cuts or model compaction change the base LP layout.
    fun resetSyncTracking() {
        syncedPath.clear()
        lastSolvedNode = null
    }

    private fun adaptBasis(warm: Basis?): Basis? {
        if (warm == null) return null
        val model = solver.state.model
        if (warm.validFor(model)) return warm
        // If global cuts were appended after warm was captured, extend the basis with slack columns.
        val prevRows = warm.basicVars.size
        val prevVars = warm.status.size
        val prevN = prevVars - prevRows
        if (prevN == model.n && prevRows < model.m) {
            val headings = IntArray(model.m) { i ->
                if (i < prevRows) warm.basicVars[i] else model.n + i
            }
            val statuses = Array(model.numVars) { j ->
                if (j < prevVars) warm.status[j] else com.eignex.klause.lp.engine.VarStatus.BASIC
            }
            val extended = Basis(headings, statuses, captureEligible = false)
            if (extended.validFor(model)) return extended
        }
        return null
    }

    override fun close() {
        syncedPath.clear()
        lastSolvedNode = null
        solver.close()
    }
}

package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.lp.compactRelaxationSupported
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPhaseTimer
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpScalingView
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolvePhase
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.lp.engine.floatFarkasRay
import com.eignex.klause.lp.engine.integerFarkasRay
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.engine.restrictTo
import com.eignex.klause.lp.engine.sourceFarkasValid
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.solver.validation.readingSourceSlack
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.CheckedLongOverflowException

private const val MIN_PARENT_CELLS = 4096L
private const val MAX_COMPONENTS = 64
private const val MAX_PROOF_DIMENSION = 16

internal fun BakedProblem.admitsPresolveComponentProof(): Boolean {
    if (numRealVars != 0 || numBoolVars != 0 || intBounds.hasOpenSides ||
        factorProjections?.builtInRelaxation == false
    ) return false
    val columns = numIntVars.toLong()
    val rows = numFactors.toLong()
    return rows <= 4L * columns && rows * (columns + rows + 1L) >= MIN_PARENT_CELLS
}

internal fun presolveComponentProof(
    problem: BakedProblem,
    token: ExecutionControl,
    zeroObjectivePricing: LpZeroObjectivePricing,
    randomSeed: Long?,
    numerical: Boolean,
    stats: LpStatsSink,
): Boolean {
    val observer = stats.certificationObserver(LpRoute.ROOT)
    val timer = LpPhaseTimer(observer, LpSolvePhase.PRESOLVE_COMPONENT_PROOF)
    val grant = token.proofWorkRemaining()
    var attempts = 0
    var pivots = 0
    var refuted = false
    try {
        if (!problem.hasCompactProofRows(token)) return false
        val parent = prepareProofParent(problem, token)
        val blocks = parent.compactProofBlocks(token)
        if (blocks.isEmpty() || !token.reserveProofWork(parent.m.toLong())) return false
        val rowMap = IntArray(parent.m) { -1 }
        val context = LpSolveContext.finite(numerical).readingSourceSlack(problem)
        val pricing = LpPricingOptions(zeroObjectivePricing, randomSeed ?: 0L)
        for (block in blocks) {
            val copyWork = 8L * block.entries + block.dimension + 1L
            if (!token.reserveProofWork(copyWork)) return false
            val part = parent.restrictTo(block.columns, block.rows, colMap = null, copyCosts = false, rowMap)
            val scaling = 2L * LpScalingView.constructionWorkBound(part.model)
            val solveWork = token.proofWorkRemaining() - scaling
            if (token() || solveWork <= 0L) return false
            attempts++
            val ray = newTableauCutSolver(part.model, token, workLimit = solveWork, pricing = pricing).use { solver ->
                try {
                    solver.solve()
                    solver.infeasibleRay
                } finally {
                    val metrics = solver.lastMetrics.copy(componentSolves = 1)
                    token.charge(metrics.preparationOps)
                    stats.observeEngineCost(LpRoute.ROOT, metrics)
                    pivots += metrics.pivots
                }
            }
            if (ray != null && parent.provesContradiction(part.model, part.rows, ray, context, token)) {
                refuted = true
                return true
            }
        }
        return false
    } catch (_: LpAssemblyCancelled) {
        return false
    } catch (_: CheckedLongOverflowException) {
        return false
    } finally {
        val outcome = when {
            refuted -> "REFUTED"
            token() -> "INTERRUPTED"
            attempts != 0 -> "INCONCLUSIVE"
            else -> "DECLINED"
        }
        timer.finish(outcome, grant - token.proofWorkRemaining(), pivots, attempts)
    }
}

private fun BakedProblem.hasCompactProofRows(token: ExecutionControl): Boolean {
    if (!token.reserveProofWork(numFactors.toLong())) return false
    for (factor in factors) {
        if (token()) return false
        when (factor) {
            is Linear -> if (factor.integerConstants == null || factor.op == LinearOp.NE) return false
            is ExactLinear -> if (factor.strict || factor.activator != LinearRow.ALWAYS ||
                factor.relation == LinearOp.NE || !token.reserveProofWork(factor.size.toLong()) ||
                !factor.compactRelaxationSupported()
            ) return false
            else -> return false
        }
    }
    return true
}

private fun prepareProofParent(problem: BakedProblem, token: ExecutionControl): LpModel {
    // The proof query owns no objective, template or mutable search state.
    val relaxer = CpToLpRelaxation(problem, objective = null, deferred = true, reuseSourceTemplates = false)
    var result: LpModel? = null
    relaxer.prepareBuild(RootDomains(problem), token, onWork = { token.charge(it * LpNodeOverhead.BUILD) }) {
        result = it.model
    }.forEach { }
    return checkNotNull(result)
}

private class ProofBlock {
    val columns = IntArrayList()
    val rows = IntArrayList()
    var entries = 0L
    val dimension get() = columns.size + rows.size
}

private fun LpModel.compactProofBlocks(token: ExecutionControl): List<ProofBlock> {
    if (m.toLong() * (numVars + 1L) < MIN_PARENT_CELLS || m > 4L * n || doubleView != null || exactState != null) {
        return emptyList()
    }
    val entries = csc.colPtr[n]
    if (!token.reserveProofWork(12L * n + 8L * m + 4L * entries)) return emptyList()
    if (rowStrict.any { it } || (0 until n).any { !hasUpper[it] }) return emptyList()
    val firstColumn = IntArray(m) { -1 }
    val connected = IntDisjointSet(n)
    for (column in 0 until n) {
        if (token()) return emptyList()
        for (entry in csc.colPtr[column] until csc.colPtr[column + 1]) {
            val row = csc.rowIdx[entry]
            val first = firstColumn[row]
            if (first < 0) firstColumn[row] = column else connected.union(first, column)
        }
    }
    val blocks = LinkedHashMap<Int, ProofBlock>()
    for (column in 0 until n) {
        val count = csc.colPtr[column + 1] - csc.colPtr[column]
        if (count == 0) continue
        val block = blocks.getOrPut(connected.find(column)) { ProofBlock() }
        if (blocks.size > MAX_COMPONENTS) return emptyList()
        block.columns.add(column)
        block.entries += count
    }
    for (row in firstColumn.indices) {
        val first = firstColumn[row]
        if (first >= 0) blocks.getValue(connected.find(first)).rows.add(row)
    }
    if (blocks.size < 2 || blocks.values.any { 4L * it.rows.size > 3L * m }) return emptyList()
    return blocks.values.filter { it.rows.size >= 2 && it.columns.size >= 2 && it.dimension <= MAX_PROOF_DIMENSION }
        .sortedBy { it.dimension }
}

private fun LpModel.provesContradiction(
    child: LpModel,
    rows: IntArray,
    ray: DoubleArray,
    context: LpSolveContext,
    token: ExecutionControl,
): Boolean {
    val scan = csc.colPtr[n].toLong() + numVars + m
    if (!token.reserveProofWork(16L * scan)) return false
    val checked = if (context.numericalDeductions) {
        val lifted = DoubleArray(m)
        for (i in rows.indices) lifted[rows[i]] = ray[i]
        floatFarkasRay(this, lifted, context.refutationSlack) != null
    } else {
        val childRay = integerFarkasRay(child, ray, cancellation = token) ?: return false
        val lifted = LongArray(m)
        for (i in rows.indices) lifted[rows[i]] = childRay[i]
        sourceFarkasValid(this, lifted)
    }
    return checked && !token()
}

private fun ExecutionControl.proofWorkRemaining(): Long = admission?.quotaRemaining ?: 0L

private fun ExecutionControl.reserveProofWork(work: Long): Boolean {
    if (work >= proofWorkRemaining() || this()) return false
    charge(work)
    return true
}

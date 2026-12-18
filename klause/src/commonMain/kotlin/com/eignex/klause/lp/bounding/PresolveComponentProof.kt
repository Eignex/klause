package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.lp.compactRelaxationSupported
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPhaseTimer
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpScalingView
import com.eignex.klause.lp.engine.LpSolvePhase
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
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
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.CheckedLongOverflowException

private const val MIN_PARENT_CELLS = 4096L
private const val MAX_COMPONENTS = 64
private const val MAX_PROOF_DIMENSION = 16

internal fun BakedProblem.admitsPresolveComponentProof(token: ExecutionControl = ExecutionControl.Never): Boolean {
    if (numRealVars != 0 || numBoolVars != 0 || intBounds.hasOpenSides ||
        factorProjections?.builtInRelaxation == false
    ) return false
    // Source validation can accept points outside the nominal integer relaxation.
    if (semantics.relaxesFeasibility) return false
    val columns = numIntVars.toLong()
    val minimumRows = numFactors.toLong()
    val maximumRows = 4L * columns
    if (minimumRows > maximumRows) return false
    fun largeEnough(rows: Long): Boolean =
        rows > (MIN_PARENT_CELLS - 1L) / (columns + rows + 1L)

    val upperEstimate = 2L * minimumRows
    if (!largeEnough(upperEstimate)) return false
    if (upperEstimate <= maximumRows && largeEnough(minimumRows)) return true
    var emitted = 0L
    for (factor in factors) {
        token.charge(1L)
        if (token()) return false
        emitted += factor.proofRowCount()
        if (emitted > maximumRows) return false
    }
    return largeEnough(emitted)
}

internal fun presolveComponentProof(
    problem: BakedProblem,
    token: ExecutionControl,
    zeroObjectivePricing: LpZeroObjectivePricing,
    randomSeed: Long?,
    stats: LpStatsSink,
): Boolean {
    val observer = stats.certificationObserver(LpRoute.ROOT)
    val timer = LpPhaseTimer(observer, LpSolvePhase.PRESOLVE_COMPONENT_PROOF)
    val grant = token.proofWorkRemaining()
    var attempts = 0
    var pivots = 0
    var refuted = false
    var sourceAdmitted = false
    try {
        sourceAdmitted = problem.hasCompactSourceBlock(token)
        if (!sourceAdmitted) return false
        val parent = prepareProofParent(problem, token)
        val blocks = parent.compactProofBlocks(token)
        if (blocks.isEmpty() || !token.reserveProofWork(parent.m.toLong())) return false
        val rowMap = IntArray(parent.m) { -1 }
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
            if (ray != null && parent.provesContradiction(part.model, part.rows, ray, token)) {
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
            !sourceAdmitted -> "SOURCE_DECLINED"
            attempts != 0 -> "INCONCLUSIVE"
            else -> "DECLINED"
        }
        timer.finish(outcome, grant - token.proofWorkRemaining(), pivots, attempts)
    }
}

private fun BakedProblem.hasCompactSourceBlock(token: ExecutionControl): Boolean {
    if (!token.reserveProofWork(8L * numIntVars + 3L * numFactors)) return false
    val connected = IntDisjointSet(numIntVars)
    val present = BooleanArray(numIntVars)
    val leaders = IntArray(numFactors) { -1 }
    var entries = 0L
    var emittedRows = numFactors.toLong()
    for ((index, factor) in factors.withIndex()) {
        if (token()) return false
        val variables = factor.proofRowVariables(token) ?: return false
        val sides = factor.proofRowCount()
        emittedRows += sides - 1
        if (variables.isEmpty()) continue
        entries += variables.size.toLong() * sides
        val first = variables[0]
        leaders[index] = first
        for (variable in variables) {
            present[variable] = true
            connected.union(first, variable)
        }
    }
    val rows = IntArray(numIntVars)
    val columns = IntArray(numIntVars)
    for ((index, leader) in leaders.withIndex()) {
        if (leader >= 0) rows[connected.find(leader)] += factors[index].proofRowCount()
    }
    for (column in present.indices) if (present[column]) columns[connected.find(column)]++
    var blocks = 0
    var compact = false
    for (root in rows.indices) {
        if (rows[root] == 0) continue
        blocks++
        if (isCompactProofBlock(rows[root], columns[root])) compact = true
    }
    val assemblyWork = LpNodeOverhead.BUILD * (numIntVars + emittedRows + entries)
    return blocks in 2..MAX_COMPONENTS && compact && token.canAffordProofWork(assemblyWork)
}

private fun Factor.proofRowVariables(token: ExecutionControl): IntArray? = when (this) {
    is Linear -> vars.takeIf {
        isPlainIntegerRow && integerConstants != null && op != LinearOp.NE &&
            token.reserveProofWork(4L * it.size) && compactRelaxationSupported()
    }
    is ExactLinear -> intVars.takeIf {
        !strict && activator == LinearRow.ALWAYS && relation != LinearOp.NE &&
            token.reserveProofWork(4L * size) && compactRelaxationSupported()
    }
    is ExactLinearInterval -> intVars.takeIf {
        token.reserveProofWork(4L * size * proofRowCount()) && linearForm.rows.all { it.compactRelaxationSupported() }
    }
    else -> null
}

private fun Factor.proofRowCount(): Int =
    if (this is ExactLinearInterval) linearForm.rows.size else 1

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
    return blocks.values.filter { isCompactProofBlock(it.rows.size, it.columns.size) }
        .sortedBy { it.dimension }
}

private fun isCompactProofBlock(rows: Int, columns: Int): Boolean =
    rows >= 2 && columns >= 2 && rows.toLong() + columns <= MAX_PROOF_DIMENSION

private fun LpModel.provesContradiction(
    child: LpModel,
    rows: IntArray,
    ray: DoubleArray,
    token: ExecutionControl,
): Boolean {
    val scan = csc.colPtr[n].toLong() + numVars + m
    if (!token.reserveProofWork(16L * scan)) return false
    val childRay = integerFarkasRay(child, ray, cancellation = token) ?: return false
    val lifted = LongArray(m)
    for (i in rows.indices) lifted[rows[i]] = childRay[i]
    return sourceFarkasValid(this, lifted) && !token()
}

private fun ExecutionControl.proofWorkRemaining(): Long = admission?.quotaRemaining ?: 0L

private fun ExecutionControl.canAffordProofWork(work: Long): Boolean = work < proofWorkRemaining() && !this()

private fun ExecutionControl.reserveProofWork(work: Long): Boolean {
    if (!canAffordProofWork(work)) return false
    charge(work)
    return true
}

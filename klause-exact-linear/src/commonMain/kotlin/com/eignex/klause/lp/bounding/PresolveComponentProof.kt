package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.builtInRelaxation
import com.eignex.klause.lp.certificationObserver
import com.eignex.klause.lp.compactRelaxationSupported
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPhaseTimer
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpScalingView
import com.eignex.klause.lp.engine.LpSolvePhase
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.integerFarkasRay
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.engine.restrictTo
import com.eignex.klause.lp.engine.sourceFarkasValid
import com.eignex.klause.lp.engine.withTuning
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.propagation.attachedFactorProjections
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.CheckedLongOverflowException

@InternalKlauseApi
fun Problem.admitsPresolveComponentProof(
    token: ExecutionControl = ExecutionControl.Never,
    tuning: LpBoundingTuning = LpBoundingTuning.DEFAULT,
): Boolean {
    if (numRealVars != 0 || numBoolVars != 0 || intBounds.hasOpenSides ||
        attachedFactorProjections()?.builtInRelaxation == false
    ) return false
    // Source validation can accept points outside the nominal integer relaxation.
    if (semantics.relaxesFeasibility) return false
    val columns = numIntVars.toLong()
    val minimumRows = numFactors.toLong()
    val maximumRows = 4L * columns
    if (minimumRows > maximumRows) return false
    val minComponentCells = tuning.minComponentCells
    fun largeEnough(rows: Long): Boolean =
        minComponentCells <= 0L || rows > (minComponentCells - 1L) / (columns + rows + 1L)

    val upperEstimate = 2L * minimumRows
    if (!largeEnough(upperEstimate)) return false
    if (upperEstimate <= maximumRows && largeEnough(minimumRows)) return true
    var emitted = 0L
    for (factor in factors) {
        if (token.stoppedAfter()) return false
        emitted += factor.proofRowCount()
        if (emitted > maximumRows) return false
    }
    return largeEnough(emitted)
}

@InternalKlauseApi
fun presolveComponentProof(
    problem: Problem,
    token: ExecutionControl,
    randomSeed: Long?,
    stats: LpStatsSink,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): Boolean {
    val boundingTuning = lpTuning.bounding
    val engineTuning = lpTuning.engine
    val factory = ProductionLpEngineFactory.withTuning(engineTuning)
    val observer = stats.certificationObserver(LpRoute.ROOT)
    val timer = LpPhaseTimer(observer, LpSolvePhase.PRESOLVE_COMPONENT_PROOF)
    val grant = token.proofWorkRemaining()
    var attempts = 0
    var pivots = 0
    var refuted = false
    var sourceAdmitted = false
    try {
        sourceAdmitted = problem.hasCompactSourceBlock(token, boundingTuning)
        if (!sourceAdmitted) return false
        val parent = prepareProofParent(problem, token, lpTuning)
        val blocks = parent.compactProofBlocks(token, boundingTuning)
        if (blocks.isEmpty() || !token.reserveProofWork(parent.m.toLong())) return false
        val rowMap = IntArray(parent.m) { -1 }
        val pricing = LpPricingOptions(randomSeed ?: 0L)
        for (block in blocks) {
            val copyWork = 8L * block.entries + block.dimension + 1L
            if (!token.reserveProofWork(copyWork)) return false
            val part = parent.restrictTo(block.columns, block.rows, colMap = null, copyCosts = false, rowMap)
            val scaling = 2L * LpScalingView.constructionWorkBound(part.model)
            val solveWork = token.proofWorkRemaining() - scaling
            if (token() || solveWork <= 0L) return false
            attempts++
            val ray = newTableauCutSolver(
                part.model, token, workLimit = solveWork, pricing = pricing, factory = factory,
            ).use { solver ->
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
            if (ray != null && parent.provesContradiction(part.model, part.rows, ray, token, engineTuning)) {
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

private fun Problem.hasCompactSourceBlock(token: ExecutionControl, tuning: LpBoundingTuning): Boolean {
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
        if (isCompactProofBlock(rows[root], columns[root], tuning.maxProofDimension)) compact = true
    }
    val assemblyWork = LpNodeOverhead.BUILD * (numIntVars + emittedRows + entries)
    return blocks in 2..tuning.maxProofComponents && compact && token.canAffordProofWork(assemblyWork)
}

private fun Factor.proofRowVariables(token: ExecutionControl): IntArray? = when (this) {
    is Linear -> intVars.takeIf {
        isUnconditional && !hasRealStorage && boolLits.isEmpty() && !strict &&
            (isRange || op != LinearOp.NE) &&
            token.reserveProofWork(4L * size * proofRowCount()) &&
            linearForm?.rows?.all { row -> row.compactRelaxationSupported() } == true
    }
    else -> null
}

private fun Factor.proofRowCount(): Int =
    if (this is Linear && isRange) 2 else 1

private fun prepareProofParent(problem: Problem, token: ExecutionControl, lpTuning: LpTuning): LpModel {
    // The proof query owns no objective, template or mutable search state.
    val relaxer = CpToLpRelaxation(
        problem, objective = null, deferred = true, reuseSourceTemplates = false, lpTuning = lpTuning,
    )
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

private fun LpModel.compactProofBlocks(token: ExecutionControl, tuning: LpBoundingTuning): List<ProofBlock> {
    if (m.toLong() * (numVars + 1L) < tuning.minComponentCells || m > 4L * n ||
        doubleView != null || exactState != null
    ) {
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
        if (blocks.size > tuning.maxProofComponents) return emptyList()
        block.columns.add(column)
        block.entries += count
    }
    for (row in firstColumn.indices) {
        val first = firstColumn[row]
        if (first >= 0) blocks.getValue(connected.find(first)).rows.add(row)
    }
    if (blocks.size < 2 || blocks.values.any { 4L * it.rows.size > 3L * m }) return emptyList()
    return blocks.values.filter { isCompactProofBlock(it.rows.size, it.columns.size, tuning.maxProofDimension) }
        .sortedBy { it.dimension }
}

private fun isCompactProofBlock(rows: Int, columns: Int, maxProofDimension: Int): Boolean =
    rows >= 2 && columns >= 2 && rows.toLong() + columns <= maxProofDimension

private fun LpModel.provesContradiction(
    child: LpModel,
    rows: IntArray,
    ray: DoubleArray,
    token: ExecutionControl,
    engineTuning: LpEngineTuning,
): Boolean {
    val scan = csc.colPtr[n].toLong() + numVars + m
    if (!token.reserveProofWork(16L * scan)) return false
    val childRay = integerFarkasRay(child, ray, cancellation = token, tuning = engineTuning) ?: return false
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

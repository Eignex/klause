package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.linalg.SparseMatrix
import kotlin.test.assertEquals

// Adds up what the observer of a probe query sees and keeps its last decline.
internal class ProbeLedger {
    val numerical = ArrayList<LpProbeNumerical>()
    val preflights = ArrayList<LpProbePreflight>()
    var work = 0L
        private set
    var solveWork = 0L
        private set
    var completed = 0
        private set
    var decline: LpProbeDecline? = null
        private set

    fun record(metrics: LpProbeMetrics) {
        work += metrics.work
        solveWork += metrics.solveWork
        completed += metrics.completed
        decline = metrics.decline
        metrics.numerical?.let(numerical::add)
        metrics.preflight?.let(preflights::add)
    }
}

// Opens production basis solvers and counts them; a solver closed twice counts once.
internal class CountedBasisSolvers {
    var created = 0
        private set
    var closed = 0
        private set

    fun open(matrix: SparseMatrix): BasisSolver {
        created++
        val backend = KotlinBasisSolver(matrix)
        return object : BasisSolver by backend {
            private var retired = false
            override fun close() {
                if (!retired) {
                    retired = true
                    closed++
                }
                backend.close()
            }
        }
    }
}

// Twelve binary columns of one cost and twelve rows over all of them, each heavier on its own column.
internal fun diagonalCovers(rowScale: Long = 1L): LpModel = LpBuilder().apply {
    repeat(12) { addVar(0L, 1L, cost = 38L) }
    repeat(12) { row ->
        val coefficients = LongArray(12) { rowScale * if (it == row) 16L else 2L }
        addRow(IntArray(12) { it }, coefficients, Relation.GE, 19L * rowScale)
    }
}.build(Sense.MINIMIZE)

// Asks for the directional values or, without `values`, for the gains.
internal fun RevisedSimplex.probeDirections(
    values: Boolean,
    source: LpProbeSource,
    columns: IntArray,
    splits: LongArray,
    allowance: Long,
    token: ExecutionControl,
    observe: (LpProbeMetrics) -> Unit,
): List<Any>? =
    if (values) {
        directionalValues(source, columns, splits, allowance, token, observe)
    } else {
        directionalGains(source.model, columns, splits, allowance, token, observe)
    }

// The gains of splitting the first two columns of pairCovers(3, 2, 4) at 0, over the scale of the objective.
internal fun assertPairCoverGains(gains: List<LpDirectionalGain>, scale: Long = 1L) {
    assertEquals(1.5 / scale, gains[0].down, 1e-7)
    assertEquals(0.5 / scale, gains[0].up, 1e-7)
    assertEquals(2.5 / scale, gains[1].down, 1e-7)
    assertEquals(0.5 / scale, gains[1].up, 1e-7)
}

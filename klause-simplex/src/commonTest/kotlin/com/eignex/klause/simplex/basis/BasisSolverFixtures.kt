package com.eignex.klause.simplex.basis

import com.eignex.util.linalg.SparseMatrix
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

internal fun BasisSolver.solveIn(vector: IndexedVector, transpose: Boolean) =
    if (transpose) btran(vector) else ftran(vector)

internal fun BasisSolver.assertSolvesSource(
    source: SparseMatrix,
    headings: IntArray,
    directions: List<Boolean> = listOf(false, true),
) {
    for (transpose in directions) {
        val rhs = DoubleArray(source.rows) { it + 1.0 }
        val solved = IndexedVector(source.rows).also { it.scatter(rhs) }
        solveIn(solved, transpose)
        assertTrue(ftResidual(source, headings, rhs, solved, transpose) <= 1e-10)
    }
}

internal fun BasisSolver.exchange(source: SparseMatrix, slot: Int, entering: Int): BasisUpdate {
    val spike = IndexedVector(source.rows).also { it.scatterColumn(source, entering) }
    ftran(spike)
    return update(slot, entering, spike)
}

internal fun BasisFactorCopy.open(headings: IntArray): BasisSolver =
    assertNotNull(create(headings, IntArray(headings.size) { -1 }, LuPivotPolicy(), additionalWork))

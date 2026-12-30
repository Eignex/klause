package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearRow
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope

// Bound scratch space and the interval between coordinator polls.
internal const val MATRIX_BATCH_ROWS = 256
private const val MATRIX_BATCH_TERMS = 16384

internal fun loadMatrixBatches(
    matrix: PresolveMatrix,
    scan: PresolveScan,
    budget: PresolveBudget,
): PresolveMatrix? {
    val factors = matrix.source.factors
    val mask = matrix.source.impliedFactorMask
    val rows = arrayOfNulls<MatrixRow>(MATRIX_BATCH_ROWS)
    fun load(first: Int, scope: ExecutionScope?): PresolveMatrix? {
        var i = first
        while (i < factors.size) {
            if (scan.poll()) return null
            val end = batchEnd(factors, i)
            val count = end - i
            if (count >= budget.matrixWorkers && scan.fitsPresolveEntry(MATRIX_BATCH_TERMS + MATRIX_BATCH_ROWS.toLong())) {
                if (scope == null) return executionScope(budget.matrixWorkers) { load(i, it) }
                val start = i
                scope.forkJoin(scope.parallelism) { lane ->
                    for (j in lane until count step scope.parallelism) {
                        rows[j] = decode(factors[start + j])
                    }
                }
                // Normalization can merge repeated columns. Charge the exact reduced sizes in source order.
                for (j in 0 until count) {
                    val id = start + j
                    matrix.addRow(checkNotNull(rows[j]), mask?.get(id) == true, factors[id],
                        foldSingleVar = false, markAsModified = false, control = scan, sourceFactorId = id)
                    rows[j] = null
                }
                budget.parallelMatrixRows += count
                if (scan.isCancelled()) return null
                i = end
            } else {
                do {
                    val result = PresolveMatrixCodec.ingestFactor(matrix, factors[i], mask?.get(i) == true, scan,
                        foldSingleVar = false, sourceFactorId = i)
                    if (result == PresolveMatrixCodec.INGEST_STOPPED) return null
                    i++
                    if (i < end && scan.poll()) return null
                } while (i < end)
            }
        }
        return matrix
    }
    return load(0, null)
}

// Only immutable factors whose conversion cannot query a pin, change a bound or fall back to another encoding.
private fun batchEnd(factors: Array<Factor>, start: Int): Int {
    var terms = 0
    var i = start
    while (i < factors.size && i - start < MATRIX_BATCH_ROWS) {
        val size = when (val factor = factors[i]) {
            is Linear -> if (factor.isImplied || factor.hasRealStorage) break else factor.size
            is Cardinality -> if (factor.hasRepeatedLiterals) break else factor.distinctLiterals.size
            is ReifiedCardinality -> factor.distinctLiterals.size
            is PseudoBoolean, is ReifiedPseudoBoolean, is ExactSearchRow -> (factor as LinearRow).size
            else -> break
        }
        if (size > MATRIX_BATCH_TERMS - terms) break
        terms += size
        i++
    }
    return i
}

private fun decode(factor: Factor): MatrixRow = when (factor) {
    is Linear -> PresolveMatrixCodec.rowFromLinear(factor)
    is Cardinality -> PresolveMatrixCodec.rowFromCardinality(factor)
    is ReifiedCardinality -> PresolveMatrixCodec.rowFromReifiedCardinality(factor)
    else -> PresolveMatrixCodec.rowFromLinearRow(factor as LinearRow)
}

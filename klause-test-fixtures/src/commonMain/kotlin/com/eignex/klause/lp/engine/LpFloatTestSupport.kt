package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
enum class FloatLpStatus { OPTIMAL, INDETERMINATE }

@InternalKlauseApi
class LpSolution(
    val status: FloatLpStatus,
    val objectiveValue: Double,
    private val primalValues: DoubleArray,
) {
    fun primal(col: Int): Double = primalValues[col]
}

// A null float solve is not an infeasibility proof; only an exact Farkas ray certifies that.
@InternalKlauseApi
fun solveLp(model: LpModel): LpSolution {
    val r = RevisedSimplex(model).solve()
        ?: return LpSolution(FloatLpStatus.INDETERMINATE, Double.NaN, DoubleArray(model.n))
    return LpSolution(FloatLpStatus.OPTIMAL, r.objective, r.primal)
}

// One row over all the columns that `columns` adds, in their order.
@InternalKlauseApi
fun singleRowLp(
    coefficients: LongArray,
    relation: Relation,
    rhs: Long,
    columns: LpBuilder.() -> Unit,
): LpModel = LpBuilder().apply {
    columns()
    addRow(IntArray(coefficients.size) { it }, coefficients, relation, rhs)
}.build(Sense.MINIMIZE)

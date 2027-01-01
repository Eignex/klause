package com.eignex.klause.theory.qflra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.linear.ExactColumnValues
import com.eignex.klause.ir.linear.ExactComparison
import com.eignex.klause.ir.linear.exactColumnLower
import com.eignex.klause.ir.linear.exactColumnUpper
import com.eignex.klause.lp.BranchCell
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.numbers.BigFraction

// The arithmetic part of one model under construction: its point over real columns followed by integer ones, and rows
// that keep every choice the other theories and the Boolean assignment read off that point.
@InternalKlauseApi
class LiraModelCell(
    private val realColumns: Int,
    private val point: List<BigFraction>,
    private val rows: MutableList<ExactRationalInequality>,
) : ExactColumnValues {
    val columns: Int get() = point.size

    val constraints: List<ExactRationalInequality> get() = rows

    override fun at(column: Int): BigFraction = point[column]

    fun column(variable: Int, isReal: Boolean): Int = if (isReal) variable else realColumns + variable

    // Takes the side of the point when the comparison is a disequality.
    fun add(comparison: ExactComparison) = comparison.rowsInto(rows, this)

    fun fix(column: Int) {
        rows += exactColumnLower(column, point[column])
        rows += exactColumnUpper(column, point[column])
    }

    // Keeps [product] at [factor] times [column].
    fun scale(product: Int, factor: BigFraction, column: Int) {
        compare(product, factor, column, LinearOp.EQ)
    }

    // Keeps the order of the columns by value, and with it which of them are equal.
    fun arrange(columns: IntArray) {
        val ordered = columns.sortedBy { point[it] }
        for (index in 1 until ordered.size) {
            val lower = ordered[index - 1]
            val upper = ordered[index]
            if (lower == upper) continue
            compare(lower, BigFraction.ONE, upper, if (point[lower] == point[upper]) LinearOp.EQ else LinearOp.LE)
        }
    }

    fun toBranchCell(activity: Map<Int, BigFraction>, constant: BigFraction): BranchCell =
        BranchCell(rows, point, realColumns, activity, constant)

    // An order between columns is strict, since equal values are compared by equality.
    private fun compare(left: Int, factor: BigFraction, right: Int, op: LinearOp) {
        val terms = HashMap<Int, BigFraction>()
        terms[left] = BigFraction.ONE
        val coefficient = (terms[right] ?: BigFraction.ZERO) - factor
        if (coefficient.isZero) terms.remove(right) else terms[right] = coefficient
        add(ExactComparison(terms, BigFraction.ZERO, op, strict = op == LinearOp.LE, hasReals = true))
    }
}

package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.linear.exactRow
import com.eignex.klause.stats.SourceLpWorkStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// The rows around one model that keep all its discrete choices, over real columns followed by integer ones, and an
// objective to minimize over them. Every point that satisfies the rows with integral integers is a model.
@InternalKlauseApi
class BranchCell(
    private val rows: List<ExactRationalInequality>,
    private val point: List<BigFraction>,
    private val realColumns: Int,
    private val activity: Map<Int, BigFraction>,
    private val constant: BigFraction,
) {
    // The recession direction may move integers, see `objectiveUnboundedBelow`.
    fun optimum(cancellation: ExecutionControl, onWork: (SourceLpWorkStats) -> Unit): BranchBounds {
        val budget = SourceLpBudget(onWork = onWork)
        val part = partOfObjective(cancellation) ?: return UNDECIDED
        val columns = part.point.size
        return budget.run(part.rows, columns, cancellation) { token ->
            if (!part.point.satisfiesSourceRows(part.rows, token)) return@run null
            val direction = exactRow(part.activity, BigFraction.ZERO)
            when (val found = sourceDescendingDirection(part.rows, direction, columns, token, budget)) {
                is DescendingDirection.Found -> BranchBounds(BranchOptimum.Unbounded(found.direction))
                DescendingDirection.None -> part.bounded(token, budget)
                null -> null
            }
        } ?: UNDECIDED
    }

    private fun bounded(token: ExecutionControl, budget: SourceLpBudget): BranchBounds {
        val relaxed = optimizeClosedRows(activity, point, rows, token, budget).shifted(constant)
        val integers = realColumns until point.size
        val integral = relaxed is BranchOptimum.Attained && integers.all { relaxed.point[it].isInteger }
        if (integers.isEmpty() || integral) return BranchBounds(relaxed)
        if (realColumns == 0) return BranchBounds(BranchOptimum.Undecided(), relaxed.value)
        val slice = ArrayList(rows)
        for (column in integers) slice.fixColumn(column, point[column])
        return BranchBounds(optimizeClosedRows(activity, point, slice, token, budget).shifted(constant), relaxed.value)
    }

    // The columns that rows connect to the objective. The point keeps the other rows satisfied.
    private fun partOfObjective(cancellation: ExecutionControl): BranchCell? {
        val rowsOf = Array(point.size) { IntArrayList() }
        for (index in rows.indices) {
            if (cancellation.stoppedAfter(rows[index].columns.size.toLong())) return null
            for (column in rows[index].columns) rowsOf[column].add(index)
        }
        val reached = BooleanArray(point.size)
        val kept = BooleanArray(rows.size)
        val work = IntArrayList()
        fun reach(column: Int) {
            if (reached[column]) return
            reached[column] = true
            work.add(column)
        }
        for (column in activity.keys) reach(column)
        while (work.size > 0) {
            if (cancellation()) return null
            val column = work.last()
            work.truncateTo(work.size - 1)
            val holding = rowsOf[column]
            for (i in 0 until holding.size) {
                val row = holding[i]
                if (kept[row]) continue
                kept[row] = true
                for (next in rows[row].columns) reach(next)
            }
        }
        val columns = point.indices.filter { reached[it] }
        val position = IntArray(point.size)
        for (index in columns.indices) position[columns[index]] = index
        return BranchCell(
            rows = rows.filterIndexed { index, _ -> kept[index] }.map { row ->
                ExactRationalInequality(
                    IntArray(row.columns.size) { position[row.columns[it]] },
                    row.coefficients,
                    row.rhs,
                    row.strict,
                )
            },
            point = columns.map { point[it] },
            realColumns = columns.count { it < realColumns },
            activity = activity.mapKeys { position[it.key] },
            constant = constant,
        )
    }

    private companion object {
        val UNDECIDED = BranchBounds(BranchOptimum.Undecided())
    }
}

// The floor applies to the whole mixed cell. The best reachable cost can belong to a fixed integer slice.
@InternalKlauseApi
class BranchBounds(val best: BranchOptimum, val floor: BigFraction? = best.value)

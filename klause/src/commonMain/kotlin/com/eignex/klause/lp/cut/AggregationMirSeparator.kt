package com.eignex.klause.lp.cut

import com.eignex.klause.factor.areStrictlyIncreasing
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

// {0,½}-Chvátal–Gomory cuts (Caprara and Fischetti, "{0,½}-Chvátal–Gomory cuts", Math. Program. 1996,
// https://doi.org/10.1007/BF02592196) over single integer rows and pairs. For `≤`-rows over `y_j = x_j − lo_j ≥ 0`,
// `Σ_j ⌊(Σ_{i∈S} a_ij)/2⌋·y_j ≤ ⌊(Σ_{i∈S} b_i)/2⌋` is valid: rounding coefficients down shrinks the integral left
// side, so the right may be floored. Shifting by declared lower bounds keeps the cut globally valid. A negated
// literal `¬x` enters as `1 − x`. Rows and cuts are capped so the root harvest stays bounded.
internal class AggregationMirSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.AGGREGATION_MIR

    private val tol = 1e-6

    // `Σ a(k)·y(cols(k)) ≤ b` over shifted nonnegative variables `y_j = x_j − lo_j`.
    private class ShiftedRow(val terms: SparseLongRow, val insertionOrder: IntArray? = null) {
        val bound: Long get() = checkNotNull(terms.upper)
    }

    override fun separate(ctx: CutContext): List<Cut> {
        val loOf = MutableIntLongMap()
        val rows = collectRows(ctx, loOf)
        if (rows.isEmpty()) return emptyList()
        val cuts = ArrayList<Cut>()
        for (i in rows.indices) {
            halfCut(ctx, loOf, rows[i], null)?.let { cuts.add(it) }
            if (cuts.size >= MAX_CUTS) return cuts
        }
        for (i in rows.indices) {
            for (j in i + 1 until rows.size) {
                halfCut(ctx, loOf, rows[i], rows[j])?.let { cuts.add(it) }
                if (cuts.size >= MAX_CUTS) return cuts
            }
        }
        return cuts
    }

    private fun collectRows(ctx: CutContext, loOf: MutableIntLongMap): List<ShiftedRow> {
        val rows = ArrayList<ShiftedRow>()
        for (factor in ctx.problem.factors) {
            when (factor) {
                // A real or wide row carries no plain-integer Long coefficients to build a cut row from.
                is Linear -> if (factor.integerConstants != null) {
                    when (factor.op) {
                        LinearOp.LE -> addRow(ctx, factor, flip = false, loOf, rows)

                        LinearOp.GE -> addRow(ctx, factor, flip = true, loOf, rows)

                        LinearOp.EQ -> {
                            addRow(ctx, factor, flip = false, loOf, rows)
                            addRow(ctx, factor, flip = true, loOf, rows)
                        }

                        else -> Unit // NE has no valid linear relaxation row
                    }
                }

                is PseudoBoolean -> {
                    if (!permitsLongPseudoBoolean(factor.constants)) continue
                    val lits = factor.literals
                    val w = { k: Int -> factor.weights[k] }
                    val b = factor.bound
                    when (factor.op) {
                        PbOp.LE -> addBoolRow(ctx, lits, w, b, flip = false, loOf, rows)

                        PbOp.GE -> addBoolRow(ctx, lits, w, b, flip = true, loOf, rows)

                        PbOp.EQ -> {
                            addBoolRow(ctx, lits, w, b, flip = false, loOf, rows)
                            addBoolRow(ctx, lits, w, b, flip = true, loOf, rows)
                        }
                    }
                }

                is Cardinality -> {
                    val ones = { _: Int -> 1L }
                    // min ≤ Σ literals ≤ max: the `≤ max` row and (flipped) the `≥ min` row.
                    addBoolRow(ctx, factor.literals, ones, factor.max.toLong(), flip = false, loOf, rows)
                    addBoolRow(ctx, factor.literals, ones, factor.min.toLong(), flip = true, loOf, rows)
                }

                else -> Unit
            }
            if (rows.size >= MAX_ROWS) break
        }
        return rows
    }

    private fun addBoolRow(
        ctx: CutContext,
        lits: IntArray,
        weightOf: (Int) -> Long,
        bound: Long,
        flip: Boolean,
        loOf: MutableIntLongMap,
        out: MutableList<ShiftedRow>,
    ) {
        try {
            val coef = MutableIntLongMap()
            val order = IntArrayList()
            var b = if (flip) subExact(0L, bound) else bound
            for (k in lits.indices) {
                val col = ctx.relaxation.boolColOf[Lit.variable(lits[k])]
                if (col < 0) return
                val weight = weightOf(k)
                val w = if (flip) subExact(0L, weight) else weight
                if (!coef.containsKey(col)) order.add(col)
                if (Lit.isPositive(lits[k])) {
                    coef.put(col, addExact(coef.getOrDefault(col, 0L), w))
                } else {
                    coef.put(col, subExact(coef.getOrDefault(col, 0L), w))
                    b = subExact(b, w)
                }
                loOf.put(col, 0L)
            }
            if (coef.isEmpty()) return
            val columns = order.toIntArray()
            val coefficients = LongArray(columns.size) { coef.getOrDefault(columns[it], 0L) }
            out.add(shiftedRow(columns, coefficients, b))
        } catch (_: CheckedLongOverflowException) {
            return // an overflowing accumulation is dropped, not approximated
        }
    }

    private fun addRow(
        ctx: CutContext,
        factor: Linear,
        flip: Boolean,
        loOf: MutableIntLongMap,
        out: MutableList<ShiftedRow>,
    ) {
        val row = factor.integerConstants ?: return
        val k = factor.vars.size
        val cols = IntArray(k)
        val a = LongArray(k)
        try {
            var b = if (flip) subExact(0L, row.bound) else row.bound
            for (idx in 0 until k) {
                val col = ctx.relaxation.intColOf[factor.vars[idx]]
                if (col < 0) return
                val coefficient = row.coeff(idx)
                val coeff = if (flip) subExact(0L, coefficient) else coefficient
                cols[idx] = col
                a[idx] = coeff
                // A root-box endpoint of a column the model leaves open below is no global lower bound,
                // so the shift would not hold.
                if (!ctx.statesLowerBound(factor.vars[idx])) return
                val lo = ctx.rootDomain(factor.vars[idx]).min
                loOf.put(col, lo)
                b = subExact(b, mulExact(coeff, lo))
            }
            out.add(shiftedRow(cols, a, b))
        } catch (_: CheckedLongOverflowException) {
            return // an overflowing row is dropped, not approximated
        }
    }

    private fun shiftedRow(columns: IntArray, coefficients: LongArray, bound: Long): ShiftedRow {
        val size = coefficients.count { it != 0L }
        if (size == columns.size && columns.areStrictlyIncreasing()) {
            return ShiftedRow(SparseLongRow.takeSorted(columns, coefficients, upper = bound))
        }

        // Map insertion order controls the checked unshift and floating activity sums. Keep a visit
        // for every column, using its complemented id when there is no nonzero term to index.
        val sortedColumns = IntArray(size)
        val sortedCoefficients = LongArray(size)
        var term = 0
        for (position in argsortByIntKey(columns.size) { columns[it] }) {
            val column = columns[position]
            val coefficient = coefficients[position]
            if (coefficient == 0L) {
                columns[position] = column.inv()
            } else {
                sortedColumns[term] = column
                sortedCoefficients[term] = coefficient
                columns[position] = term
                term++
            }
        }
        return ShiftedRow(
            SparseLongRow.takeSorted(sortedColumns, sortedCoefficients, upper = bound),
            insertionOrder = columns,
        )
    }

    private fun halfCut(ctx: CutContext, loOf: MutableIntLongMap, r1: ShiftedRow, r2: ShiftedRow?): Cut? = try {
        val agg = MutableIntLongMap()
        var bSum = r1.bound
        accumulate(agg, r1)
        if (r2 != null) {
            bSum = addExact(bSum, r2.bound)
            accumulate(agg, r2)
        }
        val rhsY = bSum.floorDiv(2)
        // Σ ⌊A_j/2⌋·y_j ≤ ⌊Bsum/2⌋, then unshift y_j = x_j − lo_j into x coordinates.
        val cols = IntArrayList()
        val coeffs = LongArrayList()
        var rhsX = rhsY
        var lhs = 0.0
        agg.forEach { col, aSum ->
            val c = aSum.floorDiv(2)
            if (c != 0L) {
                cols.add(col)
                coeffs.add(c)
                rhsX = addExact(rhsX, mulExact(c, loOf.getOrDefault(col, 0L)))
                lhs += c.toDouble() * ctx.primalOf(col)
            }
        }
        if (cols.size == 0) return null
        if (lhs <= rhsX.toDouble() + tol) return null
        Cut(cols.toIntArray(), coeffs.toLongArray(), Relation.LE, rhsX, global = true)
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun accumulate(agg: MutableIntLongMap, row: ShiftedRow) {
        val terms = row.terms
        val order = row.insertionOrder
        for (index in 0 until (order?.size ?: terms.size)) {
            val term = order?.get(index) ?: index
            if (term < 0) {
                val column = term.inv()
                agg.put(column, agg.getOrDefault(column, 0L))
            } else {
                val column = terms.columnAt(term)
                agg.put(column, addExact(agg.getOrDefault(column, 0L), terms.coefficientAt(term)))
            }
        }
    }

    internal companion object {
        // Bounds the `O(rows²)` pair sweep.
        const val MAX_ROWS = 48

        const val MAX_CUTS = 16
    }
}

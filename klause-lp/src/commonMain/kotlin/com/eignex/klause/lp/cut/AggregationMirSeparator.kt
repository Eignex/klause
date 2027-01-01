package com.eignex.klause.lp.cut

import com.eignex.klause.InternalKlauseApi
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
import com.eignex.klause.util.rows.SparseLongRow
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
@InternalKlauseApi
class AggregationMirSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.AGGREGATION_MIR

    override fun separate(ctx: CutContext): List<Cut> {
        val maxCuts = ctx.tuning.maxAggregationCuts
        if (maxCuts <= 0) return emptyList()
        val loOf = MutableIntLongMap()
        val rows = collectRows(ctx, loOf)
        if (rows.isEmpty()) return emptyList()
        val cuts = ArrayList<Cut>()
        for (i in rows.indices) {
            halfCut(ctx, loOf, rows[i], null)?.let { cuts.add(it) }
            if (cuts.size >= maxCuts) return cuts
        }
        for (i in rows.indices) {
            for (j in i + 1 until rows.size) {
                halfCut(ctx, loOf, rows[i], rows[j])?.let { cuts.add(it) }
                if (cuts.size >= maxCuts) return cuts
            }
        }
        return cuts
    }

    private fun collectRows(ctx: CutContext, loOf: MutableIntLongMap): List<SparseLongRow> {
        val rows = ArrayList<SparseLongRow>()
        val maxRows = ctx.tuning.maxAggregationRows
        if (maxRows <= 0) return emptyList()
        for (factor in ctx.problem.factors) {
            if (rows.size >= maxRows) break
            when (factor) {
                // A real or wide row carries no plain-integer Long coefficients to build a cut row from.
                is Linear -> if (factor.plainIntegerConstants != null) {
                    when (factor.op) {
                        LinearOp.LE -> addRow(ctx, factor, flip = false, loOf, rows)

                        LinearOp.GE -> addRow(ctx, factor, flip = true, loOf, rows)

                        LinearOp.EQ -> {
                            addRow(ctx, factor, flip = false, loOf, rows)
                            if (rows.size < maxRows) addRow(ctx, factor, flip = true, loOf, rows)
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
                            if (rows.size < maxRows) addBoolRow(ctx, lits, w, b, flip = true, loOf, rows)
                        }
                    }
                }

                is Cardinality -> {
                    val ones = { _: Int -> 1L }
                    // min ≤ Σ literals ≤ max: emit only active sides (`≤ max` when max < count, `≥ min` when min > 0).
                    if (factor.max < factor.literalCount) {
                        addBoolRow(ctx, factor.literals, ones, factor.max.toLong(), flip = false, loOf, rows)
                    }
                    if (factor.min > 0 && rows.size < maxRows) {
                        addBoolRow(ctx, factor.literals, ones, factor.min.toLong(), flip = true, loOf, rows)
                    }
                }

                else -> Unit
            }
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
        out: MutableList<SparseLongRow>,
    ) {
        try {
            val coef = MutableIntLongMap()
            var b = if (flip) subExact(0L, bound) else bound
            for (k in lits.indices) {
                val col = ctx.relaxation.boolColOf[Lit.variable(lits[k])]
                if (col < 0) return
                val weight = weightOf(k)
                val w = if (flip) subExact(0L, weight) else weight
                if (Lit.isPositive(lits[k])) {
                    coef.put(col, addExact(coef.getOrDefault(col, 0L), w))
                } else {
                    coef.put(col, subExact(coef.getOrDefault(col, 0L), w))
                    b = subExact(b, w)
                }
                loOf.put(col, 0L)
            }
            if (coef.isEmpty()) return
            out.add(SparseLongRow.of(coef, upper = b))
        } catch (_: CheckedLongOverflowException) {
            return // an overflowing accumulation is dropped, not approximated
        }
    }

    private fun addRow(
        ctx: CutContext,
        factor: Linear,
        flip: Boolean,
        loOf: MutableIntLongMap,
        out: MutableList<SparseLongRow>,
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
            out.add(SparseLongRow.take(cols, a, upper = b))
        } catch (_: CheckedLongOverflowException) {
            return // an overflowing row is dropped, not approximated
        }
    }

    private fun halfCut(ctx: CutContext, loOf: MutableIntLongMap, r1: SparseLongRow, r2: SparseLongRow?): Cut? = try {
        val agg = MutableIntLongMap()
        var bSum = checkNotNull(r1.upper)
        accumulate(agg, r1)
        if (r2 != null) {
            bSum = addExact(bSum, checkNotNull(r2.upper))
            accumulate(agg, r2)
        }
        val rhsY = bSum.floorDiv(2)
        // Σ ⌊A_j/2⌋·y_j ≤ ⌊Bsum/2⌋, then unshift y_j = x_j − lo_j into x coordinates.
        val cutTerms = MutableIntLongMap()
        agg.forEach { col, aSum ->
            val c = aSum.floorDiv(2)
            if (c != 0L) cutTerms.put(col, c)
        }
        if (cutTerms.isEmpty()) return null
        val terms = SparseLongRow.of(cutTerms)
        var rhsX = rhsY
        var lhs = 0.0
        for (index in 0 until terms.size) {
            val col = terms.columnAt(index)
            val c = terms.coefficientAt(index)
            rhsX = addExact(rhsX, mulExact(c, loOf.getOrDefault(col, 0L)))
            lhs += c.toDouble() * ctx.primalOf(col)
        }
        if (lhs <= rhsX.toDouble() + cutViolationTolerance(ctx.feasibilityTolerance)) return null
        Cut(terms, Relation.LE, rhsX, global = true)
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun accumulate(agg: MutableIntLongMap, row: SparseLongRow) {
        for (index in 0 until row.size) {
            val column = row.columnAt(index)
            agg.put(column, addExact(agg.getOrDefault(column, 0L), row.coefficientAt(index)))
        }
    }
}

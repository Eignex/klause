package com.eignex.klause.lp.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.SpatialExpressionGraph
import com.eignex.klause.bnb.SpatialLinearRow
import com.eignex.klause.bnb.forEachCanonicalLpRow
import com.eignex.klause.lp.cut.BqpCut
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.Sense
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun SpatialExpressionGraph.buildBaseLpModel(rowSources: MutableList<SpatialLinearRow?>? = null): ExactLpModel? {
    val n = columns.size
    if (n == 0) return null
    val colBuilders = Array(n) { ArrayList<ExactLpEntry>() }
    val rhsList = ArrayList<ExactLpNumber>()
    val rowMeta = ArrayList<ExactLpRow>()
    val slackCols = ArrayList<ExactLpColumn>()
    val zero = ExactLpNumber.of(0L)
    val zeroSide = ExactLpSide(zero)
    val ok = forEachCanonicalLpRow(linearRows) { cols, coeffs, rhs, rangeUpper, strict, sourceRow ->
        val rowIdx = rhsList.size
        for (i in cols.indices) colBuilders[cols[i]].add(ExactLpEntry(rowIdx, ExactLpNumber.of(coeffs[i])))
        rhsList.add(ExactLpNumber.of(rhs))
        rowMeta.add(ExactLpRow(global = true, strict = strict))
        val slack = when {
            rangeUpper != null -> ExactLpBounds(zeroSide, ExactLpSide(ExactLpNumber.of(rangeUpper)))
            else -> ExactLpBounds(ExactLpSide(zero, strict), null)
        }
        slackCols.add(ExactLpColumn(slack, integral = false))
        rowSources?.add(sourceRow)
    }
    if (!ok) return null
    // A rowless relaxation needs a free slack so that its first column stays unconstrained.
    if (rhsList.isEmpty()) {
        colBuilders[0].add(ExactLpEntry(0, ExactLpNumber.of(1L)))
        rhsList.add(zero)
        rowMeta.add(ExactLpRow(global = true, strict = false))
        slackCols.add(ExactLpColumn(ExactLpBounds(null, null), integral = false))
        rowSources?.add(null)
    }
    val allColumns = List(n + slackCols.size) { idx ->
        if (idx < n) {
            val s = columns[idx]
            ExactLpColumn(
                ExactLpBounds(
                    s.exactLower?.let { ExactLpSide(ExactLpNumber.of(it), s.strictLower) },
                    s.exactUpper?.let { ExactLpSide(ExactLpNumber.of(it), s.strictUpper) },
                ),
                integral = s.kind != BnbColumnKind.REAL,
            )
        } else slackCols[idx - n]
    }
    val objectiveSize = minOf(n, objective?.coefficients?.size ?: 0)
    val costs = List(allColumns.size) { j ->
        val c = if (j < objectiveSize) objective?.exactCoeff(j) else null
        if (c == null || c.isZero) zero else ExactLpNumber.of(c)
    }
    val exactObj =
        ExactLpObjective(costs, ExactLpNumber.of(objective?.exactConstant ?: BigFraction.ZERO), sense = Sense.MINIMIZE)
    return ExactLpModel(colBuilders.toList(), rhsList, allColumns, rowMeta, exactObj)
}

// The node driver assigns identities in insertion order, including when a branch is replayed.
@InternalKlauseApi
fun spatialRow(
    terms: List<Pair<Int, ExactLpNumber>>,
    rhs: ExactLpNumber,
    strict: Boolean,
    range: ExactLpBounds? = null,
    global: Boolean = false,
): LpScopedRow = LpScopedRow(
    0L, terms, rhs,
    ExactLpColumn(range ?: ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L), strict)), integral = false),
    ExactLpRow(global = global, strict = strict),
)

@InternalKlauseApi
fun BqpCut.spatialRow(): LpScopedRow = spatialRow(
    List(columns.size) { i -> columns[i] to ExactLpNumber.of(coefficients[i]) },
    ExactLpNumber.of(rhs), strict = false, global = true,
)

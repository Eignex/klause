package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.numericalQuotientBox
import com.eignex.klause.lp.cut.BqpCut
import com.eignex.klause.lp.cut.BqpGraphBuilder
import com.eignex.klause.lp.cut.BqpProductGraph
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.NumericalRltLane
import com.eignex.klause.lp.cut.RltCut
import com.eignex.klause.lp.cut.RltLane
import com.eignex.klause.lp.cut.RltLinearRow
import com.eignex.klause.lp.cut.RltProductRep
import com.eignex.klause.lp.cut.RltSystem
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextUp

@InternalKlauseApi
class SpatialBaseLpModel(
    val model: ExactLpModel,
    val rowSources: List<SpatialLinearRow?>,
)

@InternalKlauseApi
fun SpatialExpressionGraph.buildBaseLpModelWithRows(): SpatialBaseLpModel? {
    val n = columns.size
    if (n == 0) return null
    val colBuilders = Array(n) { ArrayList<ExactLpEntry>() }
    val rhsList = ArrayList<ExactLpNumber>()
    val rowMeta = ArrayList<ExactLpRow>()
    val slackCols = ArrayList<ExactLpColumn>()
    val rowSources = ArrayList<SpatialLinearRow?>()
    val zero = ExactLpNumber.of(0L)
    val zeroSide = ExactLpSide(zero)
    val ok = forEachBaseLpRow { cols, coeffs, rhs, rangeUpper, strict, freeSlack, sourceRow ->
        val rowIdx = rhsList.size
        for (i in cols.indices) colBuilders[cols[i]].add(ExactLpEntry(rowIdx, ExactLpNumber.of(coeffs[i])))
        rhsList.add(ExactLpNumber.of(rhs))
        rowMeta.add(ExactLpRow(global = true, strict = strict))
        val slack = when {
            freeSlack -> ExactLpBounds(null, null)
            rangeUpper != null -> ExactLpBounds(zeroSide, ExactLpSide(ExactLpNumber.of(rangeUpper)))
            else -> ExactLpBounds(ExactLpSide(zero, strict), null)
        }
        slackCols.add(ExactLpColumn(slack, integral = false))
        rowSources.add(sourceRow)
    }
    if (!ok) return null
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
    val costs = List(allColumns.size) { j ->
        val c = if (j <
            n) objective?.let { if (j < it.coefficients.size) it.exactCoeff(j) else BigFraction.ZERO } else null
        if (c == null || c.isZero) zero else ExactLpNumber.of(c)
    }
    val exactObj =
        ExactLpObjective(costs, ExactLpNumber.of(objective?.exactConstant ?: BigFraction.ZERO), sense = Sense.MINIMIZE)
    return SpatialBaseLpModel(ExactLpModel(colBuilders.toList(), rhsList, allColumns, rowMeta, exactObj), rowSources)
}

// Numerical BQP triangle/odd-cycle and RLT linear-row-product separation over a `SpatialQuadraticStructure`.
@InternalKlauseApi
class SpatialQuadraticCuts private constructor(
    private val meta: SpatialQuadraticMeta,
    private val bqpGraph: BqpProductGraph,
    private val graph: SpatialExpressionGraph,
    private val rows: List<RltLinearRow>,
    private val products: List<RltProductRep>,
) {
    private val hasRlt = rows.isNotEmpty() && products.isNotEmpty()
    val hasStructure: Boolean get() = !bqpGraph.isEmpty || hasRlt
    val protectedProductColumns: IntHashSet get() = meta.protectedProductColumns

    private var cachedNumericalSystem: RltSystem? = null

    private fun numericalSystem(stop: ExecutionControl): RltSystem? {
        cachedNumericalSystem?.let { return it }
        val derived = sharedSumRows(graph, rows, products, stop)
        if (stop()) return null
        val combined = if (derived.isEmpty()) rows else rows + derived
        return RltSystem(meta.canonical.size, combined, products).also { cachedNumericalSystem = it }
    }

    fun numericalTarget(
        primal: DoubleArray,
        boxes: Array<RealBox>,
        feasibilityTolerance: Double,
        stop: ExecutionControl,
        tuning: CutTuning,
    ): Pair<RltSystem, RltLane>? {
        val system = numericalSystem(stop) ?: return null
        val canonical = meta.canonical
        val n = canonical.size
        val lo = DoubleArray(n) { Double.NEGATIVE_INFINITY }
        val hi = DoubleArray(n) { Double.POSITIVE_INFINITY }
        for (c in 0 until n) {
            val rep = canonical[c]
            val b = boxes[c]
            if (b.lower > lo[rep]) lo[rep] = b.lower
            if (b.upper < hi[rep]) hi[rep] = b.upper
        }
        return system to NumericalRltLane(primal, lo, hi, meta.isBinary, feasibilityTolerance, tuning)
    }

    @Suppress("LongParameterList")
    fun separate(
        primal: DoubleArray,
        feasibilityTolerance: Double,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
        tuning: CutTuning,
        bqpSeenKeys: MutableSet<String>?,
        rltSeenKeys: MutableSet<String>?,
        onBqpCut: (BqpCut) -> Unit,
        onRltCut: (RltCut) -> Unit,
        rltTarget: () -> Pair<RltSystem, RltLane>?,
    ) = splitQuadraticCutBudget(
        hasBqp = !bqpGraph.isEmpty,
        hasRlt = hasRlt,
        maxCuts = maxCuts,
        workLimit = workLimit,
        stop = stop,
        runBqp = { cap, budget, onWork ->
            bqpGraph.separate(primal, feasibilityTolerance, cap, budget, stop, onWork, tuning, bqpSeenKeys)
                .onEach(onBqpCut).size
        },
        runRlt = { cap, budget ->
            val (system, lane) = rltTarget() ?: return@splitQuadraticCutBudget
            system.separate(lane, cap, budget, stop, seenKeys = rltSeenKeys).forEach(onRltCut)
        },
    )

    @InternalKlauseApi
    companion object {
        fun build(graph: SpatialExpressionGraph, hasOperatorSlack: Boolean): SpatialQuadraticCuts {
            val bqpBuilder = BqpGraphBuilder()
            val products = ArrayList<RltProductRep>()
            val rows = ArrayList<RltLinearRow>()
            val meta = extractQuadraticStructure(
                graph = graph,
                hasOperatorSlack = hasOperatorSlack,
                onBqp = { a, b, r -> bqpBuilder.add(a, b, r) },
                onProduct = { a, b, r -> products.add(RltProductRep(a, b, r)) },
                onRow = { cols, coeffs, coeffBoxes, exactCoeffs, rhs, rhsBox, exactRhs, readsSlack, source ->
                    rows.add(
                        RltLinearRow(
                            cols = cols, coeffs = coeffs, rhs = rhs, coeffBoxes = coeffBoxes, rhsBox = rhsBox,
                            exactCoeffs = exactCoeffs, exactRhs = exactRhs, readsSlack = readsSlack, rowSource = source,
                        ),
                    )
                },
            )
            return SpatialQuadraticCuts(meta, bqpBuilder.build(), graph, rows, products)
        }
    }
}

// A row such as a + b <= x and a definition a + b = 2y imply 2y <= x. Multiplying the
// combined row by z can use both xz and yz even when neither az nor bz has a column.
private class SumSide(
    val terms: List<Int>,
    val positive: Boolean,
    val operand: Int,
    val coefficient: RealBox,
    val rhs: RealBox,
    val equality: Boolean,
)

@Suppress("ReturnCount")
private fun sumSide(row: RltLinearRow, operand: BooleanArray, boxes: Array<RealBox>): SumSide? {
    val index = row.cols.indices.singleOrNull { operand[row.cols[it]] } ?: return null
    val first = if (index == 0) 1 else 0
    val weights = checkNotNull(row.exactCoeffs)
    val terms = ArrayList<Int>(row.cols.size - 1)
    for (i in row.cols.indices) {
        if (i == index) continue
        if (weights[i] != weights[first]) return null
        terms.add(row.cols[i])
    }
    val coefficients = checkNotNull(row.coeffBoxes)
    val weight = coefficients[first]
    if (weight.containsZero) return null
    val source = row.rowSource as SpatialLinearRow
    val slack = source.rowSlackInBox(boxes)
    if (!slack.isFinite()) return null
    val relaxed = checkNotNull(row.rhsBox).plusOutward(RealBox.point(slack))
    val divisor = weight.magnitude()
    val coefficient = numericalQuotientBox(coefficients[index], divisor)
    val rhs = numericalQuotientBox(relaxed, divisor)
    if (!coefficient.isBounded || !rhs.isBounded) return null
    return SumSide(terms, weight.isPositive, row.cols[index], coefficient, rhs, source.exactLower == source.exactUpper)
}

private fun sharedSumRows(
    graph: SpatialExpressionGraph,
    rows: List<RltLinearRow>,
    products: List<RltProductRep>,
    stop: ExecutionControl,
): List<RltLinearRow> {
    val operand = BooleanArray(graph.numColumns)
    for (product in products) {
        operand[product.colA] = true
        operand[product.colB] = true
    }
    val boxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
    val sides = ArrayList<SumSide>()
    val definitions = HashMap<Pair<List<Int>, Boolean>, SumSide>()
    for (row in rows) {
        if (stop.stoppedAfter(row.cols.size.toLong())) return emptyList()
        val side = sumSide(row, operand, boxes) ?: continue
        sides.add(side)
        if (side.equality) definitions.getOrPut(side.terms to side.positive) { side }
    }
    val result = ArrayList<RltLinearRow>()
    for (side in sides) {
        if (stop.stoppedAfter(side.terms.size.toLong())) return emptyList()
        val other = definitions[side.terms to !side.positive] ?: continue
        if (side.operand == other.operand) continue
        val rhs = side.rhs.plusOutward(other.rhs)
        if (!rhs.isBounded) continue
        result.add(
            RltLinearRow(
                cols = intArrayOf(side.operand, other.operand),
                coeffs = doubleArrayOf(side.coefficient.midpoint(), other.coefficient.midpoint()),
                rhs = rhs.upper,
                coeffBoxes = arrayOf(side.coefficient, other.coefficient),
                rhsBox = rhs,
            ),
        )
    }
    return result
}

internal fun rltCutOriginSlack(cut: RltCut, boxes: Array<RealBox>): Any? {
    if (!cut.readsSlack) return null
    val source = cut.rowSource as? SpatialLinearRow ?: return Double.POSITIVE_INFINITY
    val baseSlack = source.rowSlackInBox(boxes)
    if (!baseSlack.isFinite() || !cut.slackMultiplier.isFinite()) return Double.POSITIVE_INFINITY
    if (baseSlack <= 0.0) return null
    return (baseSlack * cut.slackMultiplier).nextUp()
}

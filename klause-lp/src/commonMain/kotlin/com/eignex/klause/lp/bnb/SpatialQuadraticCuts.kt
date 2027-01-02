package com.eignex.klause.lp.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.numericalQuotientBox
import com.eignex.klause.bnb.SpatialExpressionGraph
import com.eignex.klause.bnb.SpatialLinearRow
import com.eignex.klause.bnb.mirrorRepresentatives
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.lp.cut.BqpCut
import com.eignex.klause.lp.cut.BqpGraphBuilder
import com.eignex.klause.lp.cut.BqpProductGraph
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.ExactRltLane
import com.eignex.klause.lp.cut.NumericalRltLane
import com.eignex.klause.lp.cut.RltCut
import com.eignex.klause.lp.cut.RltLane
import com.eignex.klause.lp.cut.RltLinearRow
import com.eignex.klause.lp.cut.RltProductRep
import com.eignex.klause.lp.cut.RltSystem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.toOutwardLowerDouble
import com.eignex.klause.util.numeric.toOutwardUpperDouble
import com.eignex.klause.util.rows.addTerm
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.sortedKeys
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextUp

@InternalKlauseApi
class SpatialQuadraticCuts private constructor(
    private val canonical: IntArray,
    private val isBinary: BooleanArray,
    val protectedProductColumns: IntHashSet,
    private val bqpGraph: BqpProductGraph,
    private val graph: SpatialExpressionGraph,
    private val rows: List<RltLinearRow>,
    private val products: List<RltProductRep>,
) {
    private val hasRlt = rows.isNotEmpty() && products.isNotEmpty()
    val hasStructure: Boolean get() = !bqpGraph.isEmpty || hasRlt
    val hasExactStructure: Boolean get() = bqpGraph.edges.isNotEmpty() || hasRlt

    private var cachedExactSystem: RltSystem? = null
    fun exactTarget(
        primal: DoubleArray,
        boxes: Array<ExactBox>,
        maxLpBits: Int,
        tuning: CutTuning,
    ): Pair<RltSystem, RltLane> {
        val system = cachedExactSystem ?: RltSystem(canonical.size, rows, products).also { cachedExactSystem = it }
        val lo = arrayOfNulls<BigFraction>(canonical.size)
        val hi = arrayOfNulls<BigFraction>(canonical.size)
        for (c in canonical.indices) {
            val rep = canonical[c]
            boxes[c].lower?.let { if (lo[rep] == null || it > lo[rep]!!) lo[rep] = it }
            boxes[c].upper?.let { if (hi[rep] == null || it < hi[rep]!!) hi[rep] = it }
        }
        return system to ExactRltLane(primal, lo, hi, isBinary, maxLpBits, tuning)
    }

    private var cachedNumericalSystem: RltSystem? = null

    private fun numericalSystem(stop: ExecutionControl): RltSystem? {
        cachedNumericalSystem?.let { return it }
        val derived = sharedSumRows(graph, rows, products, stop)
        if (stop()) return null
        val combined = if (derived.isEmpty()) rows else rows + derived
        return RltSystem(canonical.size, combined, products).also { cachedNumericalSystem = it }
    }

    fun numericalTarget(
        primal: DoubleArray,
        boxes: Array<RealBox>,
        feasibilityTolerance: Double,
        stop: ExecutionControl,
        tuning: CutTuning,
    ): Pair<RltSystem, RltLane>? {
        val system = numericalSystem(stop) ?: return null
        val n = canonical.size
        val lo = DoubleArray(n) { Double.NEGATIVE_INFINITY }
        val hi = DoubleArray(n) { Double.POSITIVE_INFINITY }
        for (c in 0 until n) {
            val rep = canonical[c]
            val b = boxes[c]
            if (b.lower > lo[rep]) lo[rep] = b.lower
            if (b.upper < hi[rep]) hi[rep] = b.upper
        }
        return system to NumericalRltLane(primal, lo, hi, isBinary, feasibilityTolerance, tuning)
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
    ) {
        if (!hasStructure || maxCuts <= 0 || workLimit <= 0L || stop()) return
        var workSpent = 0L
        var remaining = maxCuts
        if (!bqpGraph.isEmpty && !stop()) {
            val cap = if (!hasRlt) maxCuts else maxOf(1, (maxCuts + 1) / 2)
            val budget = if (!hasRlt) workLimit else (workLimit / 2L).coerceAtLeast(1L)
            val cuts = bqpGraph.separate(
                primal, feasibilityTolerance, cap, budget, stop, { workSpent += it }, tuning, bqpSeenKeys,
            )
            cuts.forEach(onBqpCut)
            remaining -= cuts.size
        }
        val remainingWork = workLimit - workSpent
        if (hasRlt && remaining > 0 && remainingWork > 0L && !stop()) {
            val (system, lane) = rltTarget() ?: return
            system.separate(lane, remaining, remainingWork, stop, seenKeys = rltSeenKeys).forEach(onRltCut)
        }
    }

    @InternalKlauseApi
    companion object {
        @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
        fun build(graph: SpatialExpressionGraph, hasOperatorSlack: Boolean): SpatialQuadraticCuts {
            val bqp = BqpGraphBuilder()
            val products = ArrayList<RltProductRep>()
            val n = graph.numColumns
            val canonical = mirrorRepresentatives(graph)
            val isBinary = BooleanArray(n)
            for (c in 0 until n) if (graph.columns[c].isBinary) isBinary[canonical[c]] = true

            val bqpProductCols = IntHashSet()
            for (op in graph.ops) {
                if (hasOperatorSlack && op.readsSlack) continue
                when (op.operator) {
                    NonlinearOperator.Product -> if (op.arguments.size == 2) {
                        val a = canonical[op.arguments[0]]
                        val b = canonical[op.arguments[1]]
                        val r = canonical[op.result]
                        products.add(RltProductRep(minOf(a, b), maxOf(a, b), r))
                        if (a != b && isBinary[a] && isBinary[b]) {
                            bqpProductCols.add(op.result)
                            bqp.add(a, b, r)
                        }
                    }
                    NonlinearOperator.Square -> if (op.arguments.size == 1) {
                        val a = canonical[op.arguments[0]]
                        products.add(RltProductRep(a, a, canonical[op.result]))
                    }
                    else -> Unit
                }
            }
            val rows = if (products.isEmpty()) emptyList() else productRows(graph, canonical)
            return SpatialQuadraticCuts(canonical, isBinary, bqpProductCols, bqp.build(), graph, rows, products)
        }
    }
}

@Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
private fun productRows(graph: SpatialExpressionGraph, canonical: IntArray): List<RltLinearRow> {
    val rows = ArrayList<RltLinearRow>()
    val mergedExact = MutableIntObjectMap<BigFraction>()
    for (row in graph.linearRows) {
        mergedExact.clear()
        for (k in row.columns.indices) mergedExact.addTerm(canonical[row.columns[k]], row.exactCoeff(k))
        if (mergedExact.size < 2) continue
        val cols = mergedExact.sortedKeys()
        val exactList = ArrayList<BigFraction>(cols.size)
        val dblCoeffs = DoubleArray(cols.size)
        val coeffBoxes = Array(cols.size) { RealBox.ENTIRE }
        var finite = true
        for (i in cols.indices) {
            val v = mergedExact.getValue(cols[i])
            val loD = v.toOutwardLowerDouble()
            val hiD = v.toOutwardUpperDouble()
            val d = v.toDouble()
            if (!d.isFinite() || !loD.isFinite() || !hiD.isFinite()) {
                finite = false
                break
            }
            exactList.add(v)
            dblCoeffs[i] = d
            coeffBoxes[i] = RealBox(loD, hiD)
        }
        if (!finite) continue
        val hi = row.exactUpper
        if (hi != null && !row.strictUpper && row.upper.isFinite()) {
            val hiLo = hi.toOutwardLowerDouble()
            val hiHi = hi.toOutwardUpperDouble()
            if (hiLo.isFinite() && hiHi.isFinite()) {
                rows.add(
                    RltLinearRow(
                        cols, dblCoeffs, row.upper, coeffBoxes, RealBox(hiLo, hiHi), exactList, hi,
                        readsSlack = row.readsSlack, rowSource = row,
                    ),
                )
            }
        }
        val lo = row.exactLower
        if (lo != null && !row.strictLower && row.lower.isFinite()) {
            val negLo = lo.negated()
            val negHiLo = negLo.toOutwardLowerDouble()
            val negHiHi = negLo.toOutwardUpperDouble()
            if (negHiLo.isFinite() && negHiHi.isFinite()) {
                rows.add(
                    RltLinearRow(
                        cols, DoubleArray(cols.size) { -dblCoeffs[it] }, -row.lower,
                        Array(cols.size) { coeffBoxes[it].negate() }, RealBox(negHiLo, negHiHi),
                        exactList.map { it.negated() }, negLo, readsSlack = row.readsSlack, rowSource = row,
                    ),
                )
            }
        }
    }
    return rows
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

@InternalKlauseApi
fun rltCutOriginSlack(cut: RltCut, boxes: Array<RealBox>): Any? {
    if (!cut.readsSlack) return null
    val source = cut.rowSource as? SpatialLinearRow ?: return Double.POSITIVE_INFINITY
    val baseSlack = source.rowSlackInBox(boxes)
    if (!baseSlack.isFinite() || !cut.slackMultiplier.isFinite()) return Double.POSITIVE_INFINITY
    if (baseSlack <= 0.0) return null
    return (baseSlack * cut.slackMultiplier).nextUp()
}

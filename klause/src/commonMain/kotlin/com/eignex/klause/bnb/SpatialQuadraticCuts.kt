package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.numericalQuotientBox
import com.eignex.klause.lp.cut.BqpCut
import com.eignex.klause.lp.cut.BqpGraphBuilder
import com.eignex.klause.lp.cut.BqpProductGraph
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.ExactRltLane
import com.eignex.klause.lp.cut.NumericalRltLane
import com.eignex.klause.lp.cut.RltCut
import com.eignex.klause.lp.cut.RltLinearRow
import com.eignex.klause.lp.cut.RltProductRep
import com.eignex.klause.lp.cut.RltSystem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.addTerm
import com.eignex.klause.util.stoppedAfter
import com.eignex.klause.util.toOutwardLowerDouble
import com.eignex.klause.util.toOutwardUpperDouble
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.sortedKeys
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextUp

// Extracts binary/discrete bilinear structure from a `SpatialExpressionGraph` (resolving zero-slack mirror
// equalities `c_i - r_i = 0` between discrete columns and their real product operands) and delegates BQP
// triangle/odd-cycle and RLT linear-row-product separation to `lp/cut`.
internal class SpatialQuadraticCuts private constructor(
    private val canonical: IntArray,
    private val isBinary: BooleanArray,
    private val bqpGraph: BqpProductGraph,
    private val graph: SpatialExpressionGraph,
    private val rows: List<RltLinearRow>,
    private val products: List<RltProductRep>,
    val protectedProductColumns: IntHashSet,
) {
    private val hasRlt = rows.isNotEmpty() && products.isNotEmpty()
    val hasStructure: Boolean get() = !bqpGraph.isEmpty || hasRlt

    private val exactSystem by lazy(LazyThreadSafetyMode.NONE) { RltSystem(canonical.size, rows, products) }
    private var cachedNumericalSystem: RltSystem? = null

    private fun numericalSystem(stop: ExecutionControl): RltSystem? {
        cachedNumericalSystem?.let { return it }
        val derived = sharedSumRows(graph, rows, products, stop)
        if (stop()) return null
        val combined = if (derived.isEmpty()) rows else rows + derived
        return RltSystem(canonical.size, combined, products).also { cachedNumericalSystem = it }
    }

    @Suppress("LongParameterList")
    fun separate(
        primal: DoubleArray,
        boxes: Array<RealBox>,
        exactBoxes: Array<ExactBox>,
        numericalMode: Boolean,
        feasibilityTolerance: Double,
        maxLpBits: Int,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
        tuning: CutTuning,
        bqpSeenKeys: MutableSet<String>?,
        rltSeenKeys: MutableSet<String>?,
        onBqpCut: (BqpCut) -> Unit,
        onRltCut: (RltCut) -> Unit,
    ): Int {
        if (!hasStructure || maxCuts <= 0 || workLimit <= 0L || stop()) return 0
        var workSpent = 0L
        var emitted = 0

        if (!bqpGraph.isEmpty && !stop()) {
            val bqpBudget = if (!hasRlt) workLimit else (workLimit / 2L).coerceAtLeast(1L)
            val bqpCap = if (!hasRlt) maxCuts else maxOf(1, (maxCuts + 1) / 2)
            val bqpCuts = bqpGraph.separate(
                primal = primal,
                feasibilityTolerance = feasibilityTolerance,
                maxCuts = bqpCap,
                workLimit = bqpBudget,
                stop = stop,
                onWork = { workSpent += it },
                tuning = tuning,
                seenKeys = bqpSeenKeys,
            )
            for (cut in bqpCuts) {
                onBqpCut(cut)
                emitted++
            }
        }

        val remainingCuts = maxCuts - emitted
        val remainingWork = workLimit - workSpent
        if (hasRlt && remainingCuts > 0 && remainingWork > 0L && !stop()) {
            val n = canonical.size
            val lane = if (numericalMode) {
                val lo = DoubleArray(n) { Double.NEGATIVE_INFINITY }
                val hi = DoubleArray(n) { Double.POSITIVE_INFINITY }
                for (c in 0 until n) {
                    val rep = canonical[c]
                    val b = boxes[c]
                    if (b.lower > lo[rep]) lo[rep] = b.lower
                    if (b.upper < hi[rep]) hi[rep] = b.upper
                }
                NumericalRltLane(primal, lo, hi, isBinary, feasibilityTolerance, tuning)
            } else {
                val lo = arrayOfNulls<BigFraction>(n)
                val hi = arrayOfNulls<BigFraction>(n)
                for (c in 0 until n) {
                    val rep = canonical[c]
                    val b = exactBoxes[c]
                    val bLo = b.lower
                    val bHi = b.upper
                    if (bLo != null && (lo[rep] == null || bLo > lo[rep]!!)) lo[rep] = bLo
                    if (bHi != null && (hi[rep] == null || bHi < hi[rep]!!)) hi[rep] = bHi
                }
                ExactRltLane(primal, lo, hi, isBinary, maxLpBits, tuning)
            }
            val system = if (numericalMode) numericalSystem(stop) ?: return emitted else exactSystem
            val rltCuts = system.separate(
                lane,
                maxCuts = remainingCuts,
                workLimit = remainingWork,
                stop = stop,
                seenKeys = rltSeenKeys,
            )
            for (cut in rltCuts) {
                onRltCut(cut)
                emitted++
            }
        }
        return emitted
    }

    companion object {
        @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
        fun build(
            graph: SpatialExpressionGraph,
            hasOperatorSlack: Boolean,
        ): SpatialQuadraticCuts {
            val n = graph.numColumns
            val canonical = mirrorRepresentatives(graph)

            // 1. Identify globally binary canonical columns.
            val isBinary = BooleanArray(n)
            for (c in 0 until n) {
                if (graph.columns[c].isBinary) isBinary[canonical[c]] = true
            }

            // 2. Extract zero-slack bilinear products from `SpatialOpNode`s.
            val rltProducts = ArrayList<RltProductRep>()
            val bqpGraph = BqpGraphBuilder()
            val bqpProductCols = IntHashSet()
            for (op in graph.ops) {
                if (hasOperatorSlack && op.readsSlack) continue
                when (op.operator) {
                    NonlinearOperator.Product -> {
                        if (op.arguments.size != 2) continue
                        val a = canonical[op.arguments[0]]
                        val b = canonical[op.arguments[1]]
                        val r = canonical[op.result]
                        rltProducts.add(RltProductRep(minOf(a, b), maxOf(a, b), r))
                        if (a != b && isBinary[a] && isBinary[b]) {
                            bqpProductCols.add(op.result)
                            bqpGraph.add(a, b, r)
                        }
                    }
                    NonlinearOperator.Square -> {
                        if (op.arguments.size != 1) continue
                        val a = canonical[op.arguments[0]]
                        val r = canonical[op.result]
                        rltProducts.add(RltProductRep(a, a, r))
                    }
                    else -> Unit
                }
            }

            // 3. Extract canonicalized non-strict linear rows for RLT.
            val rltRows = ArrayList<RltLinearRow>()
            if (rltProducts.isNotEmpty()) {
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
                            rltRows.add(
                                RltLinearRow(
                                    cols = cols,
                                    coeffs = dblCoeffs,
                                    rhs = row.upper,
                                    coeffBoxes = coeffBoxes,
                                    rhsBox = RealBox(hiLo, hiHi),
                                    exactCoeffs = exactList,
                                    exactRhs = hi,
                                    readsSlack = row.readsSlack,
                                    rowSource = row,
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
                            val negDbl = DoubleArray(cols.size) { -dblCoeffs[it] }
                            val negBoxes = Array(cols.size) { coeffBoxes[it].negate() }
                            val negExact = exactList.map { it.negated() }
                            rltRows.add(
                                RltLinearRow(
                                    cols = cols,
                                    coeffs = negDbl,
                                    rhs = -row.lower,
                                    coeffBoxes = negBoxes,
                                    rhsBox = RealBox(negHiLo, negHiHi),
                                    exactCoeffs = negExact,
                                    exactRhs = negLo,
                                    readsSlack = row.readsSlack,
                                    rowSource = row,
                                ),
                            )
                        }
                    }
                }
            }

            return SpatialQuadraticCuts(
                canonical = canonical,
                isBinary = isBinary,
                bqpGraph = bqpGraph.build(),
                graph = graph,
                rows = rltRows,
                products = rltProducts,
                protectedProductColumns = bqpProductCols,
            )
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
    // The derived row survives backtracking. Include each source allowance over the full root box
    // before cancelling the sum, since the terms it removes still contribute to relative tolerance.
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
        // One defining equality per sum keeps the number of derived rows linear.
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

/**
 * Maps every column to one representative of the columns that zero-slack rows `a*x - a*y = 0` make equal to it,
 * a discrete one when there is one.
 */
internal fun mirrorRepresentatives(graph: SpatialExpressionGraph): IntArray {
    val parent = IntArray(graph.numColumns) { it }
    fun find(x: Int): Int {
        var r = x
        while (parent[r] != r) r = parent[r]
        var c = x
        while (c != r) {
            val next = parent[c]
            parent[c] = r
            c = next
        }
        return r
    }
    fun preferFirst(a: Int, b: Int): Boolean {
        val ka = graph.columns[a].kind
        val kb = graph.columns[b].kind
        if (ka != kb) return ka != BnbColumnKind.REAL
        return a < b
    }
    for (row in graph.linearRows) {
        if (row.readsSlack || row.strictLower || row.strictUpper || row.columns.size != 2) continue
        if (row.exactLower != BigFraction.ZERO || row.exactUpper != BigFraction.ZERO) continue
        val a0 = row.exactCoeff(0)
        if (row.columns[0] == row.columns[1] || a0.isZero || a0 != row.exactCoeff(1).negated()) continue
        val ra = find(row.columns[0])
        val rb = find(row.columns[1])
        if (preferFirst(ra, rb)) parent[rb] = ra else parent[ra] = rb
    }
    return IntArray(graph.numColumns) { find(it) }
}

internal fun rltCutOriginSlack(cut: RltCut, boxes: Array<RealBox>): Any? {
    if (!cut.readsSlack) return null
    val source = cut.rowSource as? SpatialLinearRow ?: return Double.POSITIVE_INFINITY
    val baseSlack = source.rowSlackInBox(boxes)
    if (!baseSlack.isFinite() || !cut.slackMultiplier.isFinite()) return Double.POSITIVE_INFINITY
    if (baseSlack <= 0.0) return null
    return (baseSlack * cut.slackMultiplier).nextUp()
}

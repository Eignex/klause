package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.lp.cut.BqpCut
import com.eignex.klause.lp.cut.BqpEdge
import com.eignex.klause.lp.cut.BqpProductGraph
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.RltCut
import com.eignex.klause.lp.cut.RltLinearRow
import com.eignex.klause.lp.cut.RltProductRep
import com.eignex.klause.lp.cut.RltSystem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextUp

// Extracts binary/discrete bilinear structure from a `SpatialExpressionGraph` (resolving zero-slack mirror
// equalities `c_i - r_i = 0` between discrete columns and their real product operands) and delegates BQP
// triangle/odd-cycle and RLT linear-row-product separation to `lp/cut`.
internal class SpatialQuadraticCuts private constructor(
    private val canonical: IntArray,
    private val isBinary: BooleanArray,
    private val bqpGraph: BqpProductGraph,
    private val rltSystem: RltSystem,
    val protectedProductColumns: IntHashSet,
) {
    val hasStructure: Boolean get() = !bqpGraph.isEmpty || !rltSystem.isEmpty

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
            val bqpBudget = if (rltSystem.isEmpty) workLimit else (workLimit / 2L).coerceAtLeast(1L)
            val bqpCap = if (rltSystem.isEmpty) maxCuts else maxOf(1, (maxCuts + 1) / 2)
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
        if (!rltSystem.isEmpty && remainingCuts > 0 && remainingWork > 0L && !stop()) {
            val n = canonical.size
            val rltCuts = if (numericalMode) {
                val lo = DoubleArray(n) { Double.NEGATIVE_INFINITY }
                val hi = DoubleArray(n) { Double.POSITIVE_INFINITY }
                for (c in 0 until n) {
                    val rep = canonical[c]
                    val b = boxes[c]
                    if (b.lower > lo[rep]) lo[rep] = b.lower
                    if (b.upper < hi[rep]) hi[rep] = b.upper
                }
                rltSystem.separateNumerical(
                    primal = primal,
                    lowerBounds = lo,
                    upperBounds = hi,
                    isBinary = isBinary,
                    feasibilityTolerance = feasibilityTolerance,
                    maxCuts = remainingCuts,
                    workLimit = remainingWork,
                    stop = stop,
                    tuning = tuning,
                    seenKeys = rltSeenKeys,
                )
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
                rltSystem.separateExact(
                    primal = primal,
                    lowerBounds = lo,
                    upperBounds = hi,
                    isBinary = isBinary,
                    maxBits = maxLpBits,
                    maxCuts = remainingCuts,
                    workLimit = remainingWork,
                    stop = stop,
                    tuning = tuning,
                    seenKeys = rltSeenKeys,
                )
            }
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
            val parent = IntArray(n) { it }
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
            fun union(a: Int, b: Int) {
                val ra = find(a)
                val rb = find(b)
                if (ra == rb) return
                if (preferFirst(ra, rb)) parent[rb] = ra else parent[ra] = rb
            }

            // 1. Canonicalize zero-slack exact mirror equalities `a*x - a*y = 0` (e.g. `c_i - r_i = 0`).
            for (row in graph.linearRows) {
                if (row.readsSlack || row.strictLower || row.strictUpper || row.columns.size != 2) continue
                if (row.exactLower != BigFraction.ZERO || row.exactUpper != BigFraction.ZERO) continue
                val c0 = row.columns[0]
                val c1 = row.columns[1]
                if (c0 == c1) continue
                val a0 = row.exactCoeff(0)
                val a1 = row.exactCoeff(1)
                if (!a0.isZero && a0 == a1.negated()) union(c0, c1)
            }
            val canonical = IntArray(n) { find(it) }

            // 2. Identify globally binary canonical columns.
            val isBinary = BooleanArray(n)
            for (c in 0 until n) {
                val spec = graph.columns[c]
                val binary = spec.kind == BnbColumnKind.BOOLEAN ||
                    (spec.kind == BnbColumnKind.INTEGER &&
                        spec.exactLower != null && spec.exactUpper != null &&
                        spec.exactLower >= BigFraction.ZERO && spec.exactUpper <= BigFraction.ONE)
                if (binary) isBinary[canonical[c]] = true
            }

            // 3. Extract zero-slack bilinear products from `SpatialOpNode`s.
            val rltProducts = ArrayList<RltProductRep>()
            val colToVertex = MutableIntIntMap()
            val vertexCols = IntArrayList()
            val bqpEdges = ArrayList<BqpEdge>()
            val bqpEdgeSeen = MutableLongIntMap()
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
                            val u = colToVertex.getOrDefault(a, -1).let { existing ->
                                if (existing >= 0) existing else vertexCols.size.also {
                                    vertexCols.add(a)
                                    colToVertex.put(a, it)
                                }
                            }
                            val v = colToVertex.getOrDefault(b, -1).let { existing ->
                                if (existing >= 0) existing else vertexCols.size.also {
                                    vertexCols.add(b)
                                    colToVertex.put(b, it)
                                }
                            }
                            val lo = minOf(u, v)
                            val hi = maxOf(u, v)
                            val key = (lo.toLong() shl 32) or (hi.toLong() and 0xFFFF_FFFFL)
                            if (!bqpEdgeSeen.containsKey(key)) {
                                bqpEdgeSeen.put(key, bqpEdges.size)
                                bqpEdges.add(BqpEdge(lo, hi, r))
                            }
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

            // 4. Extract canonicalized non-strict linear rows for RLT.
            val rltRows = ArrayList<RltLinearRow>()
            if (rltProducts.isNotEmpty()) {
                val mergedExact = MutableIntObjectMap<BigFraction>()
                for (row in graph.linearRows) {
                    mergedExact.clear()
                    for (k in row.columns.indices) {
                        val c = canonical[row.columns[k]]
                        val v = row.exactCoeff(k)
                        if (v.isZero) continue
                        val prev = mergedExact[c]
                        val next = if (prev == null) v else prev + v
                        if (next.isZero) mergedExact.remove(c) else mergedExact.put(c, next)
                    }
                    if (mergedExact.size < 2) continue
                    val cols = IntArray(mergedExact.size)
                    var out = 0
                    mergedExact.forEach { c, _ -> cols[out++] = c }
                    cols.sort()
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
                bqpGraph = BqpProductGraph(vertexCols.toIntArray(), bqpEdges),
                rltSystem = RltSystem(n, rltRows, rltProducts),
                protectedProductColumns = bqpProductCols,
            )
        }
    }
}

internal fun rltCutOriginSlack(cut: RltCut, boxes: Array<RealBox>): Any? {
    if (!cut.readsSlack) return null
    val source = cut.rowSource as? SpatialLinearRow ?: return Double.POSITIVE_INFINITY
    val baseSlack = source.rowSlackInBox(boxes)
    if (!baseSlack.isFinite() || !cut.slackMultiplier.isFinite()) return Double.POSITIVE_INFINITY
    if (baseSlack <= 0.0) return null
    return (baseSlack * cut.slackMultiplier).nextUp()
}

package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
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
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp

internal data class SpatialColumnSpec(
    val name: String,
    val kind: BnbColumnKind,
    val lower: Double = Double.NEGATIVE_INFINITY,
    val upper: Double = Double.POSITIVE_INFINITY,
    val exactLower: BigFraction? = lower.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) },
    val exactUpper: BigFraction? = upper.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) },
    val strictLower: Boolean = false,
    val strictUpper: Boolean = false,
    val isOriginal: Boolean = true,
    val realVarId: Int = -1,
    val intVarId: Int = -1,
    val boolVarId: Int = -1,
    val nominalLower: Double = lower,
    val nominalUpper: Double = upper,
) {
    fun numericalBox(): RealBox = RealBox(lower, upper)

    fun exactBox(): ExactBox = ExactBox(exactLower, exactUpper)
}

internal class SpatialLinearRow(
    val columns: IntArray,
    val coefficients: DoubleArray,
    val exactCoefficients: List<BigFraction>? = null,
    val lower: Double = Double.NEGATIVE_INFINITY,
    val upper: Double = Double.POSITIVE_INFINITY,
    val exactLower: BigFraction? = lower.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) },
    val exactUpper: BigFraction? = upper.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) },
    val strictLower: Boolean = false,
    val strictUpper: Boolean = false,
    val readsSlack: Boolean = false,
    val exactRowAbsTol: BigFraction = BigFraction.ZERO,
    val exactRowRelTol: BigFraction = BigFraction.ZERO,
) {
    init {
        require(columns.size == coefficients.size)
        require(exactCoefficients == null || exactCoefficients.size == columns.size)
    }

    val rowAbsTol: Double = if (!readsSlack || exactRowAbsTol.isZero) 0.0 else exactRowAbsTol.toOutwardUpperDouble()
    val rowRelTol: Double = if (!readsSlack || exactRowRelTol.isZero) 0.0 else exactRowRelTol.toOutwardUpperDouble()

    fun exactCoeff(index: Int): BigFraction =
        exactCoefficients?.get(index) ?: requireNotNull(BigFraction.ofDouble(coefficients[index]))

    fun coeffBox(index: Int): RealBox {
        val exact = exactCoefficients?.get(index) ?: return RealBox.point(coefficients[index])
        return RealBox(exact.toOutwardLowerDouble(), exact.toOutwardUpperDouble())
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun relaxedForLp(
        boxLower: (Int) -> BigFraction?,
        boxUpper: (Int) -> BigFraction?,
    ): List<SpatialLinearRow> {
        if (!readsSlack || (exactRowAbsTol.isZero && exactRowRelTol.isZero)) return listOf(this)
        val coeffs = List(columns.size) { exactCoeff(it) }
        val absS = exactRowAbsTol
        val relS = exactRowRelTol
        if (relS.isZero) {
            val effLo = exactLower?.let { if (strictLower) it else it - absS }
            val effHi = exactUpper?.let { if (strictUpper) it else it + absS }
            return listOf(copyWithExactBounds(coeffs, effLo, effHi, strictLower, strictUpper))
        }
        if (relS >= BigFraction.ONE) {
            val effLo = if (strictLower) exactLower else null
            val effHi = if (strictUpper) exactUpper else null
            return if (effLo == null && effHi == null) {
                emptyList()
            } else {
                listOf(copyWithExactBounds(coeffs, effLo, effHi, strictLower, strictUpper))
            }
        }
        var allBounded = true
        var allUnboundedSignDefinite = true
        var maxMag = BigFraction.ZERO
        var negExcess = BigFraction.ZERO
        var posExcess = BigFraction.ZERO
        val two = BigFraction.ofLong(2L)
        for (k in columns.indices) {
            val col = columns[k]
            val lo = boxLower(col)
            val hi = boxUpper(col)
            val a = coeffs[k]
            if (lo != null && hi != null) {
                if (allBounded) {
                    val t1 = a * lo
                    val t2 = a * hi
                    val tLo = minFraction(t1, t2)
                    val tHi = maxFraction(t1, t2)
                    maxMag += maxFraction(tLo.absFraction(), tHi.absFraction())
                    if (tLo.signum() < 0) negExcess += two * tLo.negated()
                    if (tHi.signum() > 0) posExcess += two * tHi
                }
            } else {
                allBounded = false
                val signDefinite = (lo != null && lo.signum() >= 0) || (hi != null && hi.signum() <= 0)
                if (!signDefinite) allUnboundedSignDefinite = false
            }
        }
        if (allBounded) {
            val onePlusRel = BigFraction.ONE + relS
            val oneMinusRel = BigFraction.ONE - relS
            val effLo = exactLower?.let { lo ->
                if (strictLower) {
                    lo
                } else {
                    val byMaxMag = lo - maxFraction(absS, relS * maxFraction(lo.absFraction(), maxMag))
                    val baseLo = minFraction(lo - absS, lo - relS * lo.absFraction())
                    val byNegExcess = minFraction(baseLo, (lo - relS * negExcess) * onePlusRel.reciprocal())
                    val byPosExcess = minFraction(baseLo, (lo - relS * posExcess) * oneMinusRel.reciprocal())
                    maxFraction(maxFraction(byMaxMag, byNegExcess), byPosExcess)
                }
            }
            val effHi = exactUpper?.let { hi ->
                if (strictUpper) {
                    hi
                } else {
                    val byMaxMag = hi + maxFraction(absS, relS * maxFraction(hi.absFraction(), maxMag))
                    val baseHi = maxFraction(hi + absS, hi + relS * hi.absFraction())
                    val byNegExcess = maxFraction(baseHi, (hi + relS * negExcess) * oneMinusRel.reciprocal())
                    val byPosExcess = maxFraction(baseHi, (hi + relS * posExcess) * onePlusRel.reciprocal())
                    minFraction(minFraction(byMaxMag, byNegExcess), byPosExcess)
                }
            }
            return listOf(copyWithExactBounds(coeffs, effLo, effHi, strictLower, strictUpper))
        }
        if (columns.size == 1) {
            val effLo = exactLower?.let { lo ->
                if (strictLower) lo else singleTermRelaxedLower(lo, absS, relS)
            }
            val effHi = exactUpper?.let { hi ->
                if (strictUpper) hi else singleTermRelaxedUpper(hi, absS, relS)
            }
            return listOf(copyWithExactBounds(coeffs, effLo, effHi, strictLower, strictUpper))
        }
        val rows = ArrayList<SpatialLinearRow>(2)
        if (exactUpper != null) {
            if (strictUpper) {
                rows.add(copyWithExactBounds(coeffs, null, exactUpper, lStrict = false, uStrict = true))
            } else if (allUnboundedSignDefinite) {
                val adjCoeffs = ArrayList<BigFraction>(columns.size)
                val adjDoubles = DoubleArray(columns.size)
                var boundedContrib = BigFraction.ZERO
                for (k in columns.indices) {
                    val col = columns[k]
                    val lo = boxLower(col)
                    val hi = boxUpper(col)
                    val a = coeffs[k]
                    val aMag = a.absFraction()
                    val c = when {
                        lo != null && lo.signum() >= 0 -> a - relS * aMag
                        hi != null && hi.signum() <= 0 -> a + relS * aMag
                        else -> {
                            boundedContrib += relS * aMag * maxFraction(
                                requireNotNull(lo).absFraction(),
                                requireNotNull(hi).absFraction(),
                            )
                            a
                        }
                    }
                    adjCoeffs.add(c)
                    adjDoubles[k] = c.toDouble()
                }
                val rhs = exactUpper + absS + relS * exactUpper.absFraction() + boundedContrib
                rows.add(
                    SpatialLinearRow(
                        columns = columns,
                        coefficients = adjDoubles,
                        exactCoefficients = adjCoeffs,
                        lower = Double.NEGATIVE_INFINITY,
                        upper = rhs.toOutwardUpperDouble(),
                        exactLower = null,
                        exactUpper = rhs,
                        strictLower = false,
                        strictUpper = false,
                    ),
                )
            }
        }
        if (exactLower != null) {
            if (strictLower) {
                rows.add(copyWithExactBounds(coeffs, exactLower, null, lStrict = true, uStrict = false))
            } else if (allUnboundedSignDefinite) {
                val adjCoeffs = ArrayList<BigFraction>(columns.size)
                val adjDoubles = DoubleArray(columns.size)
                var boundedContrib = BigFraction.ZERO
                for (k in columns.indices) {
                    val col = columns[k]
                    val lo = boxLower(col)
                    val hi = boxUpper(col)
                    val a = coeffs[k]
                    val aMag = a.absFraction()
                    val c = when {
                        lo != null && lo.signum() >= 0 -> a + relS * aMag
                        hi != null && hi.signum() <= 0 -> a - relS * aMag
                        else -> {
                            boundedContrib += relS * aMag * maxFraction(
                                requireNotNull(lo).absFraction(),
                                requireNotNull(hi).absFraction(),
                            )
                            a
                        }
                    }
                    adjCoeffs.add(c)
                    adjDoubles[k] = c.toDouble()
                }
                val rhs = exactLower - absS - relS * exactLower.absFraction() - boundedContrib
                rows.add(
                    SpatialLinearRow(
                        columns = columns,
                        coefficients = adjDoubles,
                        exactCoefficients = adjCoeffs,
                        lower = rhs.toOutwardLowerDouble(),
                        upper = Double.POSITIVE_INFINITY,
                        exactLower = rhs,
                        exactUpper = null,
                        strictLower = false,
                        strictUpper = false,
                    ),
                )
            }
        }
        return rows
    }

    private fun copyWithExactBounds(
        coeffs: List<BigFraction>,
        lo: BigFraction?,
        hi: BigFraction?,
        lStrict: Boolean,
        uStrict: Boolean,
    ): SpatialLinearRow = SpatialLinearRow(
        columns = columns,
        coefficients = coefficients,
        exactCoefficients = coeffs,
        lower = lo?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY,
        upper = hi?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY,
        exactLower = lo,
        exactUpper = hi,
        strictLower = lStrict,
        strictUpper = uStrict,
    )
}

private fun BigFraction.absFraction(): BigFraction = if (signum() < 0) negated() else this

private fun maxFraction(a: BigFraction, b: BigFraction): BigFraction = if (a >= b) a else b

private fun minFraction(a: BigFraction, b: BigFraction): BigFraction = if (a <= b) a else b

private fun singleTermRelaxedLower(lo: BigFraction, absS: BigFraction, relS: BigFraction): BigFraction {
    val byAbs = lo - absS
    val byRelBound = lo - relS * lo.absFraction()
    val byRelVal = if (lo.signum() >= 0) {
        lo * (BigFraction.ONE + relS).reciprocal()
    } else {
        lo * (BigFraction.ONE - relS).reciprocal()
    }
    return minFraction(minFraction(byAbs, byRelBound), byRelVal)
}

private fun singleTermRelaxedUpper(hi: BigFraction, absS: BigFraction, relS: BigFraction): BigFraction {
    val byAbs = hi + absS
    val byRelBound = hi + relS * hi.absFraction()
    val byRelVal = if (hi.signum() >= 0) {
        hi * (BigFraction.ONE - relS).reciprocal()
    } else {
        hi * (BigFraction.ONE + relS).reciprocal()
    }
    return maxFraction(maxFraction(byAbs, byRelBound), byRelVal)
}

internal fun BigFraction.toOutwardLowerDouble(): Double {
    val d = toDouble()
    if (!d.isFinite()) return Double.NEGATIVE_INFINITY
    val exact = BigFraction.ofDouble(d)
    return if (exact != null && exact > this) d.nextDown() else d
}

internal fun BigFraction.toOutwardUpperDouble(): Double {
    val d = toDouble()
    if (!d.isFinite()) return Double.POSITIVE_INFINITY
    val exact = BigFraction.ofDouble(d)
    return if (exact != null && exact < this) d.nextUp() else d
}

internal fun BigFraction.toInwardLowerDouble(): Double {
    val d = toDouble()
    if (!d.isFinite()) return d
    val exact = BigFraction.ofDouble(d)
    return if (exact != null && exact < this) d.nextUp() else d
}

internal fun BigFraction.toInwardUpperDouble(): Double {
    val d = toDouble()
    if (!d.isFinite()) return d
    val exact = BigFraction.ofDouble(d)
    return if (exact != null && exact > this) d.nextDown() else d
}

internal class SpatialOpNode(
    val id: Int,
    val operator: NonlinearOperator,
    val arguments: IntArray,
    val result: Int,
)

internal class SpatialObjective(
    val coefficients: DoubleArray,
    val exactCoefficients: List<BigFraction>? = null,
    val constant: Double = 0.0,
    val exactConstant: BigFraction = BigFraction.ofDouble(constant) ?: BigFraction.ZERO,
) {
    fun evaluateNumerical(point: DoubleArray): Double {
        var total = constant
        val limit = minOf(coefficients.size, point.size)
        for (i in 0 until limit) {
            val c = coefficients[i]
            if (c != 0.0) total += c * point[i]
        }
        return total
    }

    fun exactCoeff(index: Int): BigFraction =
        exactCoefficients?.get(index) ?: (BigFraction.ofDouble(coefficients[index]) ?: BigFraction.ZERO)
}

internal class SpatialGuardedRow(
    val activatorColumn: Int,
    val activeWhenTrue: Boolean,
    val row: SpatialLinearRow,
)

/**
 * Immutable expression graph for unified spatial branch-and-bound over Boolean, integer, and real
 * columns. Linear real columns that never participate in a [SpatialOpNode] remain LP-only and are
 * never spatially branched on.
 */
internal class SpatialExpressionGraph(
    val columns: List<SpatialColumnSpec>,
    val linearRows: List<SpatialLinearRow>,
    val ops: List<SpatialOpNode>,
    val objective: SpatialObjective?,
    val guardedRows: List<SpatialGuardedRow> = emptyList(),
) {
    val numColumns: Int get() = columns.size

    /** Columns that appear as an argument to at least one nonlinear operator (candidates for spatial branching). */
    val isNonlinearArgument: BooleanArray = BooleanArray(columns.size).also { mask ->
        for (op in ops) {
            for (arg in op.arguments) {
                if (arg in mask.indices) mask[arg] = true
            }
        }
    }

    /** Columns that appear as an argument or result of any nonlinear operator. */
    val isNonlinearColumn: BooleanArray = BooleanArray(columns.size).also { mask ->
        for (op in ops) {
            for (arg in op.arguments) {
                if (arg in mask.indices) mask[arg] = true
            }
            if (op.result in mask.indices) mask[op.result] = true
        }
    }

    val opsByColumn: Array<IntArray>
    val rowsByColumn: Array<IntArray>
    val topologicalOps: IntArray

    init {
        val opLists = Array(columns.size) { IntArrayList() }
        for ((idx, op) in ops.withIndex()) {
            val seen = IntHashSet()
            for (arg in op.arguments) {
                if (arg in opLists.indices && seen.add(arg)) opLists[arg].add(idx)
            }
            if (op.result in opLists.indices && seen.add(op.result)) opLists[op.result].add(idx)
        }
        opsByColumn = Array(columns.size) { opLists[it].toIntArray() }

        val rowLists = Array(columns.size) { IntArrayList() }
        for ((idx, row) in linearRows.withIndex()) {
            for (col in row.columns) {
                if (col in rowLists.indices) rowLists[col].add(idx)
            }
        }
        rowsByColumn = Array(columns.size) { rowLists[it].toIntArray() }

        topologicalOps = computeTopologicalOrder()
    }

    private fun computeTopologicalOrder(): IntArray {
        val nOps = ops.size
        if (nOps == 0) return IntArray(0)
        val producer = IntArray(columns.size) { -1 }
        for ((idx, op) in ops.withIndex()) {
            if (op.result in producer.indices && producer[op.result] < 0) {
                producer[op.result] = idx
            }
        }
        val inDegree = IntArray(nOps)
        val dependents = Array(nOps) { IntArrayList() }
        for ((idx, op) in ops.withIndex()) {
            val seen = IntHashSet()
            for (arg in op.arguments) {
                val prod = if (arg in producer.indices) producer[arg] else -1
                if (prod >= 0 && prod != idx && seen.add(prod)) {
                    dependents[prod].add(idx)
                    inDegree[idx]++
                }
            }
        }
        val queue = IntArrayDeque(initialCapacity = nOps.coerceAtLeast(8))
        for (i in 0 until nOps) if (inDegree[i] == 0) queue.addLast(i)
        val order = IntArray(nOps)
        var out = 0
        while (queue.isNotEmpty()) {
            val cur = queue.removeFirst()
            order[out++] = cur
            val deps = dependents[cur]
            for (k in 0 until deps.size) {
                val next = deps[k]
                inDegree[next]--
                if (inDegree[next] == 0) queue.addLast(next)
            }
        }
        // Any cycle members (e.g. implicit reciprocal/root links) follow in source order.
        if (out < nOps) {
            val placed = BooleanArray(nOps)
            for (i in 0 until out) placed[order[i]] = true
            for (i in 0 until nOps) if (!placed[i]) order[out++] = i
        }
        return order
    }

    /**
     * Evaluate all operator results forward in topological order from [point] using point enclosures
     * from [NonlinearFunctionTable], returning a repaired copy of [point] where dependent result
     * columns are updated to their operator midpoints when defined and finite.
     */
    fun repairForwardNumerical(point: DoubleArray, stop: ExecutionControl = ExecutionControl.Never): DoubleArray {
        val repaired = point.copyOf(numColumns)
        for (opIndex in topologicalOps) {
            if (stop()) break
            val op = ops[opIndex]
            val argBoxes = List(op.arguments.size) { idx ->
                val v = repaired[op.arguments[idx]]
                if (v.isFinite()) RealBox.point(v) else RealBox.ENTIRE
            }
            val img = NonlinearFunctionTable.forwardNumerical(op.operator, argBoxes) { stop.charge(1L) }
            if (!img.isEmpty && img.isBounded) {
                val mid = img.midpoint()
                if (mid.isFinite()) {
                    val colSpec = columns[op.result]
                    repaired[op.result] = mid.coerceIn(colSpec.lower, colSpec.upper)
                }
            }
        }
        return repaired
    }

    /** The least value the objective can take over [boxes], rounded down; `-Infinity` without an objective. */
    fun objectiveLowerBound(boxes: Array<RealBox>): Double {
        val terms = objective ?: return Double.NEGATIVE_INFINITY
        var total = terms.exactConstant.toOutwardLowerDouble()
        for (c in terms.coefficients.indices) {
            if (terms.coefficients[c] == 0.0 && terms.exactCoefficients?.get(c)?.isZero != false) continue
            val coefficient = terms.exactCoefficients?.get(c)?.let {
                RealBox(it.toOutwardLowerDouble(), it.toOutwardUpperDouble())
            } ?: RealBox.point(terms.coefficients[c])
            total = (total + coefficient.timesOutward(boxes[c]).lower).nextDown()
        }
        return if (total.isNaN()) Double.NEGATIVE_INFINITY else total
    }

    /**
     * Build the base [ExactLpModel] containing all structural columns and linear rows (with no
     * nonlinear estimators yet — those are added per node as scoped local rows).
     */
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    fun buildBaseLpModel(numericalMode: Boolean = true): ExactLpModel? {
        val n = columns.size
        if (n == 0) return null
        val colBuilders = Array(n) { ArrayList<ExactLpEntry>() }
        val rhsList = ArrayList<ExactLpNumber>()
        val rowMeta = ArrayList<ExactLpRow>()
        val slackCols = ArrayList<ExactLpColumn>()
        val zero = ExactLpNumber.of(0L)
        val zeroSide = ExactLpSide(zero)

        fun appendRow(
            cols: IntArray,
            coeffs: List<BigFraction>,
            rhs: BigFraction,
            slackBounds: ExactLpBounds,
            strict: Boolean,
        ): Boolean {
            val merged = MutableIntObjectMap<BigFraction>(cols.size)
            for (k in cols.indices) {
                val c = cols[k]
                val v = coeffs[k]
                if (v.isZero) continue
                val prev = merged[c]
                val next = if (prev == null) v else prev + v
                if (next.isZero) merged.remove(c) else merged.put(c, next)
            }
            if (merged.isEmpty()) return true
            val rowIdx = rhsList.size
            val sortedCols = IntArray(merged.size)
            var idx = 0
            merged.forEach { c, _ -> sortedCols[idx++] = c }
            sortedCols.sort()
            for (c in sortedCols) {
                colBuilders[c].add(ExactLpEntry(rowIdx, ExactLpNumber.of(merged.getValue(c))))
            }
            rhsList.add(ExactLpNumber.of(rhs))
            rowMeta.add(ExactLpRow(global = true, strict = strict))
            slackCols.add(ExactLpColumn(slackBounds, integral = false))
            return true
        }

        for (rawRow in linearRows) {
            val lpRows = if (numericalMode) {
                rawRow.relaxedForLp({ columns[it].exactLower }, { columns[it].exactUpper })
            } else {
                listOf(rawRow)
            }
            for (row in lpRows) {
                val coeffs = List(row.columns.size) { row.exactCoeff(it) }
                val lo = row.exactLower
                val hi = row.exactUpper
                when {
                    lo != null && hi != null && lo == hi -> {
                        appendRow(row.columns, coeffs, hi, ExactLpBounds(zeroSide, zeroSide), strict = false)
                    }
                    lo != null && hi != null -> {
                        val span = hi - lo
                        if (span.signum() < 0) return null
                        if (row.strictLower || row.strictUpper) {
                            appendRow(
                                row.columns,
                                coeffs,
                                hi,
                                ExactLpBounds(lower = ExactLpSide(zero, row.strictUpper), upper = null),
                                strict = row.strictUpper,
                            )
                            val negCoeffs = coeffs.map { it.negated() }
                            appendRow(
                                row.columns,
                                negCoeffs,
                                lo.negated(),
                                ExactLpBounds(lower = ExactLpSide(zero, row.strictLower), upper = null),
                                strict = row.strictLower,
                            )
                        } else {
                            appendRow(
                                row.columns,
                                coeffs,
                                hi,
                                ExactLpBounds(lower = zeroSide, upper = ExactLpSide(ExactLpNumber.of(span))),
                                strict = false,
                            )
                        }
                    }
                    hi != null -> {
                        appendRow(
                            row.columns,
                            coeffs,
                            hi,
                            ExactLpBounds(lower = ExactLpSide(zero, row.strictUpper), upper = null),
                            strict = row.strictUpper,
                        )
                    }
                    lo != null -> {
                        val negCoeffs = coeffs.map { it.negated() }
                        appendRow(
                            row.columns,
                            negCoeffs,
                            lo.negated(),
                            ExactLpBounds(lower = ExactLpSide(zero, row.strictLower), upper = null),
                            strict = row.strictLower,
                        )
                    }
                }
            }
        }

        // ExactLpModel requires m >= 1; if there are no linear rows yet, add a trivial non-binding row 0 <= 0 on col 0.
        if (rhsList.isEmpty()) {
            colBuilders[0].add(ExactLpEntry(0, ExactLpNumber.of(1L)))
            rhsList.add(zero)
            rowMeta.add(ExactLpRow(global = true, strict = false))
            slackCols.add(ExactLpColumn(ExactLpBounds(lower = null, upper = null), integral = false))
        }

        val allColumns = ArrayList<ExactLpColumn>(n + slackCols.size)
        for (spec in columns) {
            val loSide = spec.exactLower?.let { ExactLpSide(ExactLpNumber.of(it), spec.strictLower) }
            val hiSide = spec.exactUpper?.let { ExactLpSide(ExactLpNumber.of(it), spec.strictUpper) }
            allColumns.add(
                ExactLpColumn(
                    bounds = ExactLpBounds(loSide, hiSide),
                    integral = spec.kind != BnbColumnKind.REAL,
                ),
            )
        }
        allColumns.addAll(slackCols)

        val costs = ArrayList<ExactLpNumber>(allColumns.size)
        for (j in 0 until n) {
            val c = objective?.let { if (j < it.coefficients.size) it.exactCoeff(j) else BigFraction.ZERO }
                ?: BigFraction.ZERO
            costs.add(ExactLpNumber.of(c))
        }
        repeat(slackCols.size) { costs.add(zero) }

        val exactObj = ExactLpObjective(
            costs = costs,
            constant = ExactLpNumber.of(objective?.exactConstant ?: BigFraction.ZERO),
            sense = Sense.MINIMIZE,
        )
        return ExactLpModel(
            matrix = colBuilders.toList(),
            rhs = rhsList,
            columns = allColumns,
            rows = rowMeta,
            objective = exactObj,
        )
    }
}

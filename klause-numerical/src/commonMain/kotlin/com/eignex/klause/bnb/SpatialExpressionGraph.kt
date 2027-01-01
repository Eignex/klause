package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.affineValue
import com.eignex.klause.ir.nonlinear.NonlinearOperator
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
import com.eignex.klause.util.numeric.toOutwardLowerDouble
import com.eignex.klause.util.numeric.toOutwardUpperDouble
import com.eignex.klause.util.outwardAddUpper
import com.eignex.klause.util.rows.addTerm
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.sortedKeys
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

@InternalKlauseApi
data class SpatialColumnSpec(
    val name: String,
    val kind: BnbColumnKind,
    val lower: Double = Double.NEGATIVE_INFINITY,
    val upper: Double = Double.POSITIVE_INFINITY,
    val exactLower: BigFraction? = lower.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) },
    val exactUpper: BigFraction? = upper.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) },
    val strictLower: Boolean = false,
    val strictUpper: Boolean = false,
    val intVarId: Int = -1,
    val boolVarId: Int = -1,
) {
    val isBinary: Boolean
        get() = kind == BnbColumnKind.BOOLEAN ||
            (kind == BnbColumnKind.INTEGER && exactLower != null && exactUpper != null &&
                exactLower >= BigFraction.ZERO && exactUpper <= BigFraction.ONE)

    fun numericalBox(): RealBox = RealBox(lower, upper)
}

@InternalKlauseApi
class SpatialLinearRow(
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
    val quotientDivisorCol: Int = -1,
) {
    init {
        require(columns.size == coefficients.size)
        require(exactCoefficients == null || exactCoefficients.size == columns.size)
    }

    val rowAbsTol: Double = if (!readsSlack || exactRowAbsTol.isZero) 0.0 else exactRowAbsTol.toOutwardUpperDouble()
    val rowRelTol: Double = if (!readsSlack || exactRowRelTol.isZero) 0.0 else exactRowRelTol.toOutwardUpperDouble()

    fun effectiveRowAbsTol(boxes: Array<RealBox>): Double = when {
        !readsSlack || rowAbsTol <= 0.0 -> 0.0
        quotientDivisorCol < 0 -> rowAbsTol
        else -> scaleAbsTolByDivisorBox(rowAbsTol, boxes[quotientDivisorCol])
    }

    fun effectiveRowAbsTolAt(point: DoubleArray): Double = when {
        !readsSlack || rowAbsTol <= 0.0 -> 0.0
        quotientDivisorCol < 0 -> rowAbsTol
        else -> scaleAbsTolByDivisor(rowAbsTol, abs(point[quotientDivisorCol]), outward = false)
    }

    fun exactCoeff(index: Int): BigFraction =
        exactCoefficients?.get(index) ?: requireNotNull(BigFraction.ofDouble(coefficients[index]))

    fun coeffBox(index: Int): RealBox {
        val exact = exactCoefficients?.get(index) ?: return RealBox.point(coefficients[index])
        return RealBox(exact.toOutwardLowerDouble(), exact.toOutwardUpperDouble())
    }

    fun rowSlackInBox(boxes: Array<RealBox>): Double {
        val effAbs = effectiveRowAbsTol(boxes)
        if (!readsSlack || (effAbs <= 0.0 && rowRelTol <= 0.0)) return 0.0
        if (rowRelTol >= 1.0) return Double.POSITIVE_INFINITY
        if (rowRelTol <= 0.0) return effAbs
        var maxMag = 0.0
        for (k in columns.indices) {
            val coeff = coeffBox(k)
            if (coeff.isPoint && coeff.lower == 0.0) continue
            val term = coeff.timesOutward(boxes[columns[k]])
            if (!term.lower.isFinite() || !term.upper.isFinite()) return Double.POSITIVE_INFINITY
            maxMag = outwardAddUpper(maxMag, maxOf(abs(term.lower), abs(term.upper)))
        }
        val rhsMag = maxOf(
            if (lower.isFinite()) abs(lower) else 0.0,
            if (upper.isFinite()) abs(upper) else 0.0,
        )
        return maxOf(effAbs, (rowRelTol * maxOf(rhsMag, maxMag)).nextUp())
    }
}

private fun scaleAbsTolByDivisor(absTol: Double, maxDivMag: Double, outward: Boolean): Double = when {
    !maxDivMag.isFinite() || maxDivMag >= 1.0 -> absTol
    maxDivMag == 0.0 -> 0.0
    outward -> (absTol * maxDivMag).nextUp()
    else -> absTol * maxDivMag
}

private fun scaleAbsTolByDivisorBox(absTol: Double, divBox: RealBox): Double = scaleAbsTolByDivisor(
    absTol,
    if (divBox.isBounded) maxOf(abs(divBox.lower), abs(divBox.upper)) else Double.POSITIVE_INFINITY,
    outward = true,
)

@InternalKlauseApi
class SpatialBaseLpModel(
    val model: ExactLpModel,
    val rowSources: List<SpatialLinearRow?>,
)

@InternalKlauseApi
class SpatialOpNode(
    val id: Int,
    val operator: NonlinearOperator,
    val arguments: IntArray,
    val result: Int,
    val readsSlack: Boolean = true,
    val quotientDivisorArg: Int = -1,
) {
    val isQuotientProduct: Boolean
        get() = quotientDivisorArg >= 0 && operator == NonlinearOperator.Product && arguments.size == 2

    val quotientDivisorColumn: Int get() = arguments[quotientDivisorArg]

    val quotientResultColumn: Int get() = arguments[1 - quotientDivisorArg]

    fun effectiveOperatorAbsTol(boxes: Array<RealBox>, operatorAbsTol: Double): Double = when {
        !readsSlack || operatorAbsTol <= 0.0 -> 0.0
        quotientDivisorArg < 0 -> operatorAbsTol
        else -> scaleAbsTolByDivisorBox(operatorAbsTol, boxes[arguments[quotientDivisorArg]])
    }
}

@InternalKlauseApi
class SpatialObjective(
    val coefficients: DoubleArray,
    val exactCoefficients: List<BigFraction>? = null,
    val constant: Double = 0.0,
    val exactConstant: BigFraction = BigFraction.ofDouble(constant) ?: BigFraction.ZERO,
) {
    fun evaluateNumerical(point: DoubleArray): Double = affineValue(coefficients, constant, point)

    fun exactCoeff(index: Int): BigFraction =
        exactCoefficients?.get(index) ?: (BigFraction.ofDouble(coefficients[index]) ?: BigFraction.ZERO)
}

@InternalKlauseApi
class SpatialGuardedRow(
    val activatorColumn: Int,
    val activeWhenTrue: Boolean,
    val row: SpatialLinearRow,
) {
    // Whether the activator's whole box selects the row.
    fun activeIn(box: RealBox): Boolean = if (activeWhenTrue) box.lower >= 0.5 else box.upper <= 0.5

    fun activeAt(activator: Double): Boolean = if (activeWhenTrue) activator >= 0.5 else activator < 0.5
}

/**
 * Linear definition `x[targetColumn] = constant + sum_k coefficients[k] * x[columns[k]]` eliminated
 * during numerical spatial presolve, replayed in reverse order to reconstruct source coordinates.
 */
@InternalKlauseApi
class EliminatedLinearDef(
    val targetColumn: Int,
    val columns: IntArray,
    val coefficients: DoubleArray,
    val constant: Double,
)

/**
 * Immutable expression graph for unified spatial branch-and-bound over Boolean, integer, and real
 * columns. Linear real columns that never participate in a [SpatialOpNode] remain LP-only and are
 * never spatially branched on.
 */
@InternalKlauseApi
class SpatialExpressionGraph(
    val columns: List<SpatialColumnSpec>,
    val linearRows: List<SpatialLinearRow>,
    val ops: List<SpatialOpNode>,
    val objective: SpatialObjective?,
    val guardedRows: List<SpatialGuardedRow> = emptyList(),
    val eliminatedProducts: List<Triple<Int, Int, Int>> = emptyList(),
    val eliminatedLinearDefs: List<EliminatedLinearDef> = emptyList(),
) {
    val numColumns: Int get() = columns.size

    // Marks the placeholder columns that presolve substituted out; their bounds say nothing about the source.
    fun eliminatedColumns(): BooleanArray = BooleanArray(numColumns).also { mask ->
        for (def in eliminatedLinearDefs) if (def.targetColumn in mask.indices) mask[def.targetColumn] = true
        for ((_, _, product) in eliminatedProducts) if (product in mask.indices) mask[product] = true
    }

    fun withColumns(newColumns: List<SpatialColumnSpec>): SpatialExpressionGraph {
        require(newColumns.size == columns.size) { "column count mismatch: ${newColumns.size} != ${columns.size}" }
        return SpatialExpressionGraph(
            columns = newColumns,
            linearRows = linearRows,
            ops = ops,
            objective = objective,
            guardedRows = guardedRows,
            eliminatedProducts = eliminatedProducts,
            eliminatedLinearDefs = eliminatedLinearDefs,
        )
    }

    /** Columns that appear as an argument to at least one nonlinear operator (candidates for spatial branching). */
    val isNonlinearArgument: BooleanArray = BooleanArray(columns.size).also { mask ->
        for (op in ops) {
            for (arg in op.arguments) {
                if (arg in mask.indices) mask[arg] = true
            }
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
            if (row.quotientDivisorCol in rowLists.indices && row.quotientDivisorCol !in row.columns) {
                rowLists[row.quotientDivisorCol].add(idx)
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
            val produced = if (op.isQuotientProduct) op.quotientResultColumn else op.result
            if (produced in producer.indices && producer[produced] < 0) {
                producer[produced] = idx
            }
        }
        val inDegree = IntArray(nOps)
        val dependents = Array(nOps) { IntArrayList() }
        for ((idx, op) in ops.withIndex()) {
            val seen = IntHashSet()
            fun addInput(col: Int) {
                val prod = if (col in producer.indices) producer[col] else -1
                if (prod >= 0 && prod != idx && seen.add(prod)) {
                    dependents[prod].add(idx)
                    inDegree[idx]++
                }
            }
            if (op.isQuotientProduct) {
                addInput(op.result)
                addInput(op.quotientDivisorColumn)
            } else {
                for (arg in op.arguments) addInput(arg)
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
            if (op.isQuotientProduct) {
                val num = repaired[op.result]
                val div = repaired[op.quotientDivisorColumn]
                if (num.isFinite() && div.isFinite() && div != 0.0) {
                    val quot = num / div
                    if (quot.isFinite()) {
                        val quotCol = op.quotientResultColumn
                        val colSpec = columns[quotCol]
                        repaired[quotCol] = quot.coerceIn(colSpec.lower, colSpec.upper)
                    }
                }
                continue
            }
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
        for ((colA, colB, colW) in eliminatedProducts) {
            if (stop()) break
            val prod = repaired[colA] * repaired[colB]
            if (prod.isFinite()) {
                val colSpec = columns[colW]
                repaired[colW] = prod.coerceIn(colSpec.lower, colSpec.upper)
            }
        }
        for (idx in eliminatedLinearDefs.indices.reversed()) {
            if (stop()) break
            val def = eliminatedLinearDefs[idx]
            var v = def.constant
            for (k in def.columns.indices) v += def.coefficients[k] * repaired[def.columns[k]]
            if (v.isFinite()) {
                repaired[def.targetColumn] = v
            }
        }
        return repaired
    }

    /** Reconstruct eliminated linear-alias coordinates on a homogeneous recession direction. */
    fun reconstructDirection(direction: DoubleArray): DoubleArray {
        if (eliminatedLinearDefs.isEmpty() || direction.size < numColumns) return direction
        val out = direction.copyOf()
        for (idx in eliminatedLinearDefs.indices.reversed()) {
            val def = eliminatedLinearDefs[idx]
            var d = 0.0
            for (k in def.columns.indices) d += def.coefficients[k] * out[def.columns[k]]
            if (d.isFinite()) out[def.targetColumn] = d
        }
        return out
    }

    /** The only column with a nonzero objective coefficient, or `-1`. */
    fun singleObjectiveColumn(): Int {
        val terms = objective ?: return -1
        var single = -1
        for (c in terms.coefficients.indices) {
            if (terms.coefficients[c] == 0.0 && terms.exactCoefficients?.get(c)?.isZero != false) continue
            if (single >= 0) return -1
            single = c
        }
        return single
    }

    /** The free real column that is the whole objective and that a single linear row alone defines, or `-1`. */
    fun epigraphColumn(): Int {
        val column = singleObjectiveColumn()
        if (column < 0) return -1
        val spec = columns[column]
        val free = spec.kind == BnbColumnKind.REAL && !spec.lower.isFinite() && !spec.upper.isFinite()
        val definedByRow = rowsByColumn[column].size == 1 && opsByColumn[column].isEmpty() &&
            guardedRows.none { it.activatorColumn == column || column in it.row.columns }
        return if (free && definedByRow) column else -1
    }

    /** Largest magnitude a propagated bound may have to enter the node LP, scaled to the declared bounds. */
    fun maxFbbtLpBound(): Double {
        var largest = SPATIAL_FBBT_LP_BOUND_BASE
        for (column in columns) {
            if (column.lower.isFinite()) largest = maxOf(largest, abs(column.lower))
            if (column.upper.isFinite()) largest = maxOf(largest, abs(column.upper))
        }
        return (largest * SPATIAL_FBBT_LP_BOUND_SCALE).coerceAtMost(SPATIAL_FBBT_LP_BOUND_CAP)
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
     * Build the base [ExactLpModel] containing all structural columns and linear rows as written (with no
     * nonlinear estimators yet — those are added per node as scoped local rows).
     */
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    fun buildBaseLpModelWithRows(): SpatialBaseLpModel? {
        val n = columns.size
        if (n == 0) return null
        val colBuilders = Array(n) { ArrayList<ExactLpEntry>() }
        val rhsList = ArrayList<ExactLpNumber>()
        val rowMeta = ArrayList<ExactLpRow>()
        val slackCols = ArrayList<ExactLpColumn>()
        val rowSources = ArrayList<SpatialLinearRow?>()
        val zero = ExactLpNumber.of(0L)
        val zeroSide = ExactLpSide(zero)

        fun appendRow(
            cols: IntArray,
            coeffs: List<BigFraction>,
            rhs: BigFraction,
            slackBounds: ExactLpBounds,
            strict: Boolean,
            sourceRow: SpatialLinearRow?,
        ) {
            val merged = MutableIntObjectMap<BigFraction>(cols.size)
            for (k in cols.indices) merged.addTerm(cols[k], coeffs[k])
            if (merged.isEmpty()) return
            val rowIdx = rhsList.size
            for (c in merged.sortedKeys()) {
                colBuilders[c].add(ExactLpEntry(rowIdx, ExactLpNumber.of(merged.getValue(c))))
            }
            rhsList.add(ExactLpNumber.of(rhs))
            rowMeta.add(ExactLpRow(global = true, strict = strict))
            slackCols.add(ExactLpColumn(slackBounds, integral = false))
            rowSources.add(sourceRow)
        }

        fun appendOneSided(row: SpatialLinearRow, coeffs: List<BigFraction>, rhs: BigFraction, strict: Boolean) {
            appendRow(row.columns, coeffs, rhs, ExactLpBounds(lower = ExactLpSide(zero, strict), upper = null), strict,
                row.takeIf { it.readsSlack && !strict })
        }

        for (row in linearRows) {
            val coeffs = List(row.columns.size) { row.exactCoeff(it) }
            val lo = row.exactLower
            val hi = row.exactUpper
            if (lo != null && hi != null && hi < lo) return null
            if (lo != null && hi != null && (lo == hi || !(row.strictLower || row.strictUpper))) {
                val range = ExactLpBounds(lower = zeroSide, upper = ExactLpSide(ExactLpNumber.of(hi - lo)))
                appendRow(row.columns, coeffs, hi, range, strict = false, row.takeIf { it.readsSlack })
                continue
            }
            if (hi != null) appendOneSided(row, coeffs, hi, row.strictUpper)
            if (lo != null) appendOneSided(row, coeffs.map { it.negated() }, lo.negated(), row.strictLower)
        }

        // ExactLpModel requires m >= 1; if there are no linear rows yet, add a trivial non-binding row 0 <= 0 on col 0.
        if (rhsList.isEmpty()) {
            colBuilders[0].add(ExactLpEntry(0, ExactLpNumber.of(1L)))
            rhsList.add(zero)
            rowMeta.add(ExactLpRow(global = true, strict = false))
            slackCols.add(ExactLpColumn(ExactLpBounds(lower = null, upper = null), integral = false))
            rowSources.add(null)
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
        val model = ExactLpModel(
            matrix = colBuilders.toList(),
            rhs = rhsList,
            columns = allColumns,
            rows = rowMeta,
            objective = exactObj,
        )
        return SpatialBaseLpModel(model, rowSources)
    }
}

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
import com.eignex.util.numbers.BigFraction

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
) {
    init {
        require(columns.size == coefficients.size)
        require(exactCoefficients == null || exactCoefficients.size == columns.size)
    }

    fun exactCoeff(index: Int): BigFraction =
        exactCoefficients?.get(index) ?: requireNotNull(BigFraction.ofDouble(coefficients[index]))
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
            val seen = HashSet<Int>()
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
            val seen = HashSet<Int>()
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

    /**
     * Build the base [ExactLpModel] containing all structural columns and linear rows (with no
     * nonlinear estimators yet — those are added per node as scoped local rows).
     */
    fun buildBaseLpModel(): ExactLpModel? {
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
            val merged = LinkedHashMap<Int, BigFraction>()
            for (k in cols.indices) {
                val c = cols[k]
                val v = coeffs[k]
                if (v.isZero) continue
                val prev = merged[c]
                val next = if (prev == null) v else prev + v
                if (next.isZero) merged.remove(c) else merged[c] = next
            }
            if (merged.isEmpty()) return true
            val rowIdx = rhsList.size
            val sortedCols = merged.keys.sorted()
            for (c in sortedCols) {
                colBuilders[c].add(ExactLpEntry(rowIdx, ExactLpNumber.of(merged.getValue(c))))
            }
            rhsList.add(ExactLpNumber.of(rhs))
            rowMeta.add(ExactLpRow(global = true, strict = strict))
            slackCols.add(ExactLpColumn(slackBounds, integral = false))
            return true
        }

        for (row in linearRows) {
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

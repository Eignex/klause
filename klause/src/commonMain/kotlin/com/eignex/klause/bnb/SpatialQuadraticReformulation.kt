package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.numericalQuotientBox
import com.eignex.klause.arithmetic.nonlinear.outwardAddUpper
import com.eignex.klause.arithmetic.quadratic.NumericalConvexQpSolver
import com.eignex.klause.arithmetic.quadratic.NumericalQpLinearRow
import com.eignex.klause.arithmetic.quadratic.NumericalQpProblem
import com.eignex.klause.arithmetic.quadratic.NumericalQpPsdCheck
import com.eignex.klause.arithmetic.quadratic.PsdBlockResult
import com.eignex.klause.arithmetic.quadratic.QP_EIGEN_MAX_RELATIVE_RESIDUAL
import com.eignex.klause.arithmetic.quadratic.QP_EIGEN_ZERO_TOL
import com.eignex.klause.arithmetic.quadratic.QP_IPM_MAX_KKT_DIM
import com.eignex.klause.arithmetic.quadratic.QP_MAX_DENSE_COMPONENT_DIM
import com.eignex.klause.arithmetic.quadratic.SparseSymmetricMatrix
import com.eignex.klause.arithmetic.quadratic.pivotedLdltPsd
import com.eignex.klause.arithmetic.quadratic.symmetricEigen
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.toOutwardLowerDouble
import com.eignex.klause.util.toOutwardUpperDouble
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.nextDown
import kotlin.math.nextUp

internal enum class EstimatorNeed {
    BOTH,
    UNDER_ONLY,
    OVER_ONLY,
}

internal class DirectConvexQpOutcome(
    val fullPoint: DoubleArray,
    val primalObjective: Double,
    val certifiedDualBound: Double?,
    val iterations: Int,
    val converged: Boolean,
)

/**
 * Represents either a direct linear objective (`objRowIdx == -1`) or an objective indirected through
 * a single free real column `objCol` defined by a single zero-slack equality row `objRowIdx`:
 * `sum_{k != objCol} a_k x_k + a_obj * objCol == b`, minimizing `c_obj * objCol + objConst`.
 */
private class ObjectiveBinding(
    val objCol: Int,
    val objRowIdx: Int,
    val cObj: Double,
    val aObj: Double,
    val effectiveCoeffs: MutableIntDoubleMap,
    val effectiveCoeffErrors: MutableIntDoubleMap,
    val effectiveConstant: Double,
    val effectiveConstantError: Double = 0.0,
    val objRowSlack: Double = 0.0,
)

private fun exactFractionBox(value: BigFraction): RealBox =
    RealBox(value.toOutwardLowerDouble(), value.toOutwardUpperDouble())

private fun boxCenter(box: RealBox): Double =
    if (box.isPoint) box.lower else box.midpoint()

private fun boxHalfWidth(box: RealBox, mid: Double): Double =
    if (box.isPoint && mid == box.lower) 0.0 else max(box.upper - mid, mid - box.lower).nextUp()

private fun addErrorUpper(a: Double, b: Double): Double = when {
    a == 0.0 -> b
    b == 0.0 -> a
    else -> outwardAddUpper(a, b)
}

private val SpatialOpNode.rightFactor: Int
    get() = if (operator == NonlinearOperator.Square) arguments[0] else arguments[1]

/** Upper-triangle Hessian entries of `sum_k coeff_k * x_a * x_b`, in the order the products were added. */
private class HessianTerms {
    private val rows = IntArrayList()
    private val cols = IntArrayList()
    private val values = ArrayList<Double>()
    val size: Int get() = values.size

    fun row(index: Int): Int = rows[index]

    fun column(index: Int): Int = cols[index]

    fun add(a: Int, b: Int, coeff: Double) {
        rows.add(minOf(a, b))
        cols.add(maxOf(a, b))
        values.add(if (a == b) 2.0 * coeff else coeff)
    }

    fun build(dimension: Int): SparseSymmetricMatrix = SparseSymmetricMatrix.fromUpperEntries(
        dimension, rows.toIntArray(), cols.toIntArray(), DoubleArray(values.size) { values[it] },
    )
}

/** Visits each Hessian row the source error [coeffErr] of one product `coeff * x_a * x_b` reaches. */
private inline fun forEachRowError(a: Int, b: Int, coeffErr: Double, visit: (Int, Double) -> Unit) {
    if (coeffErr > 0.0 && a == b) {
        visit(a, (2.0 * coeffErr).nextUp())
    } else if (coeffErr > 0.0) {
        visit(a, coeffErr)
        visit(b, coeffErr)
    }
}

/** The squares that replace the products of one row or objective, and how far they can overstate it. */
private class QuadraticRewrite {
    val removedColumns = IntHashSet()
    val squareColumns = IntArrayList()
    val squareWeights = ArrayList<Double>()
    var delta = 0.0
    var changed = false
}

/** This row with [rewrite]'s squares, scaled by [scale], in place of its removed columns; null when one overflows. */
private fun SpatialLinearRow.rewritten(
    rewrite: QuadraticRewrite,
    scale: Double,
    lower: Double = this.lower,
    upper: Double = this.upper,
    exactLower: BigFraction? = this.exactLower,
    exactUpper: BigFraction? = this.exactUpper,
): SpatialLinearRow? {
    val newCols = IntArrayList(columns.size + rewrite.squareColumns.size)
    val newCoeffs = ArrayList<Double>(columns.size + rewrite.squareColumns.size)
    val newExact = ArrayList<BigFraction>(columns.size + rewrite.squareColumns.size)
    for (k in columns.indices) {
        val c = columns[k]
        if (c in rewrite.removedColumns) continue
        newCols.add(c)
        newCoeffs.add(coefficients[k])
        newExact.add(exactCoeff(k))
    }
    for (i in 0 until rewrite.squareColumns.size) {
        val coeff = rewrite.squareWeights[i] * scale
        newExact.add(BigFraction.ofDouble(coeff) ?: return null)
        newCols.add(rewrite.squareColumns[i])
        newCoeffs.add(coeff)
    }
    return SpatialLinearRow(
        columns = newCols.toIntArray(),
        coefficients = DoubleArray(newCoeffs.size) { newCoeffs[it] },
        exactCoefficients = newExact,
        lower = lower,
        upper = upper,
        exactLower = exactLower,
        exactUpper = exactUpper,
        strictLower = strictLower,
        strictUpper = strictUpper,
        readsSlack = readsSlack,
        exactRowAbsTol = exactRowAbsTol,
        exactRowRelTol = exactRowRelTol,
    )
}

private fun SpatialObjective.resized(
    size: Int,
    constant: Double = this.constant,
    exactConstant: BigFraction = this.exactConstant,
): SpatialObjective = SpatialObjective(
    coefficients = coefficients.copyOf(size),
    exactCoefficients = exactCoefficients?.let { list -> List(size) { list.getOrElse(it) { BigFraction.ZERO } } },
    constant = constant,
    exactConstant = exactConstant,
)

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun extractObjectiveBinding(
    graph: SpatialExpressionGraph,
    allowObjRowSlack: Boolean = false,
): ObjectiveBinding? {
    val objective = graph.objective ?: return null
    val coeffs = objective.coefficients
    var singleCol = -1
    var nonzeroCount = 0
    for (c in coeffs.indices) {
        if (coeffs[c] != 0.0 || objective.exactCoefficients?.get(c)?.isZero == false) {
            singleCol = c
            nonzeroCount++
        }
    }
    if (nonzeroCount == 1 && singleCol >= 0) {
        val spec = graph.columns[singleCol]
        val rows = graph.rowsByColumn[singleCol]
        val ops = graph.opsByColumn[singleCol]
        val inGuarded = graph.guardedRows.any { g ->
            g.activatorColumn == singleCol || g.row.columns.any { it == singleCol }
        }
        if (spec.kind == BnbColumnKind.REAL &&
            !spec.lower.isFinite() && !spec.upper.isFinite() &&
            rows.size == 1 && ops.isEmpty() && !inGuarded
        ) {
            val rowIdx = rows[0]
            val row = graph.linearRows[rowIdx]
            if ((!row.readsSlack || allowObjRowSlack) && row.lower.isFinite() && row.lower == row.upper &&
                row.exactLower == row.exactUpper
            ) {
                var aObjBox = RealBox.point(0.0)
                var aObjDbl = 0.0
                for (k in row.columns.indices) {
                    if (row.columns[k] == singleCol) {
                        val b = row.coeffBox(k)
                        aObjBox = if (aObjBox.isPoint && aObjBox.lower == 0.0) b else aObjBox.plusOutward(b)
                        aObjDbl += row.coefficients[k]
                    }
                }
                if (aObjBox.isBounded && !(0.0 in aObjBox) && aObjDbl != 0.0 && aObjDbl.isFinite()) {
                    val cObjBox = objective.exactCoefficients?.get(singleCol)?.let(::exactFractionBox)
                        ?: RealBox.point(coeffs[singleCol])
                    val cObj = coeffs[singleCol]
                    val scaleBox = when {
                        aObjBox.isPoint && aObjBox.lower == -1.0 -> cObjBox
                        aObjBox.isPoint && aObjBox.lower == 1.0 -> cObjBox.negate()
                        else -> numericalQuotientBox(cObjBox.negate(), aObjBox)
                    }
                    if (scaleBox.isBounded) {
                        val eff = MutableIntDoubleMap(row.columns.size)
                        val effErr = MutableIntDoubleMap(row.columns.size)
                        val mergedBoxes = MutableIntObjectMap<RealBox>(row.columns.size)
                        for (k in row.columns.indices) {
                            val col = row.columns[k]
                            if (col == singleCol) continue
                            val b = row.coeffBox(k)
                            if (b.isPoint && b.lower == 0.0) continue
                            val prev = mergedBoxes[col]
                            mergedBoxes.put(col, if (prev == null) b else prev.plusOutward(b))
                        }
                        var boxOk = true
                        mergedBoxes.forEach { col, coeffBox ->
                            if (!boxOk) return@forEach
                            val prodBox = when {
                                scaleBox.isPoint && scaleBox.lower == 1.0 -> coeffBox
                                scaleBox.isPoint && scaleBox.lower == -1.0 -> coeffBox.negate()
                                else -> coeffBox.timesOutward(scaleBox)
                            }
                            if (!prodBox.isBounded) {
                                boxOk = false
                                return@forEach
                            }
                            val mid = boxCenter(prodBox)
                            if (!mid.isFinite()) {
                                boxOk = false
                                return@forEach
                            }
                            val err = boxHalfWidth(prodBox, mid)
                            eff.put(col, mid)
                            if (err > 0.0) effErr.put(col, err)
                        }
                        if (!boxOk) return null
                        val rhsBox = row.exactLower?.let(::exactFractionBox) ?: RealBox.point(row.lower)
                        val rhsScaled = when {
                            aObjBox.isPoint && aObjBox.lower == -1.0 -> rhsBox.negate()
                            aObjBox.isPoint && aObjBox.lower == 1.0 -> rhsBox
                            else -> numericalQuotientBox(rhsBox, aObjBox)
                        }
                        val rhsContrib = when {
                            cObjBox.isPoint && cObjBox.lower == 1.0 -> rhsScaled
                            cObjBox.isPoint && cObjBox.lower == -1.0 -> rhsScaled.negate()
                            else -> cObjBox.timesOutward(rhsScaled)
                        }
                        val baseConstBox = exactFractionBox(objective.exactConstant)
                        val constBox = when {
                            rhsContrib.isPoint && rhsContrib.lower == 0.0 -> baseConstBox
                            baseConstBox.isPoint && baseConstBox.lower == 0.0 -> rhsContrib
                            else -> baseConstBox.plusOutward(rhsContrib)
                        }
                        if (constBox.isBounded) {
                            val constMid = boxCenter(constBox)
                            val constErr = boxHalfWidth(constBox, constMid)
                            val slack = if (row.readsSlack) {
                                val boxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
                                val rawSlack = row.rowSlackInBox(boxes)
                                val scaleMag = max(abs(scaleBox.lower), abs(scaleBox.upper))
                                if (rawSlack.isFinite()) (rawSlack * scaleMag).nextUp() else Double.POSITIVE_INFINITY
                            } else {
                                0.0
                            }
                            return ObjectiveBinding(
                                objCol = singleCol,
                                objRowIdx = rowIdx,
                                cObj = cObj,
                                aObj = aObjDbl,
                                effectiveCoeffs = eff,
                                effectiveCoeffErrors = effErr,
                                effectiveConstant = constMid,
                                effectiveConstantError = constErr,
                                objRowSlack = slack,
                            )
                        }
                    }
                }
            }
        }
    }
    val eff = MutableIntDoubleMap(nonzeroCount.coerceAtLeast(1))
    val effErr = MutableIntDoubleMap(nonzeroCount.coerceAtLeast(1))
    for (c in coeffs.indices) {
        val exact = objective.exactCoefficients?.get(c)
        if (exact != null) {
            if (exact.isZero) continue
            val box = exactFractionBox(exact)
            if (!box.isBounded) return null
            val mid = boxCenter(box)
            val err = boxHalfWidth(box, mid)
            eff.put(c, mid)
            if (err > 0.0) effErr.put(c, err)
        } else if (coeffs[c] != 0.0) {
            eff.put(c, coeffs[c])
        }
    }
    val constBox = exactFractionBox(objective.exactConstant)
    val constMid = if (constBox.isBounded) boxCenter(constBox) else objective.constant
    val constErr = if (constBox.isBounded) boxHalfWidth(constBox, constMid) else 0.0
    return ObjectiveBinding(-1, -1, 1.0, -1.0, eff, effErr, constMid, constErr)
}

/**
 * Returns true when the declared bounds on [op]'s result column do not restrict the operator's image
 * over its argument columns' declared boxes (including bounds derived by presolve interval propagation).
 */
private fun isRedundantOpResultBound(op: SpatialOpNode, graph: SpatialExpressionGraph): Boolean {
    val resSpec = graph.columns[op.result]
    if (!resSpec.lower.isFinite() && !resSpec.upper.isFinite()) return true
    val argBoxes = List(op.arguments.size) { graph.columns[op.arguments[it]].numericalBox() }
    val img = NonlinearFunctionTable.forwardNumerical(op.operator, argBoxes)
    if (img.isEmpty) return false
    val loRedundant = !resSpec.lower.isFinite() || (img.lower.isFinite() && resSpec.lower <= img.lower)
    val hiRedundant = !resSpec.upper.isFinite() || (img.upper.isFinite() && resSpec.upper >= img.upper)
    return loRedundant && hiRedundant
}

/**
 * Attempts to recognize [graph] as a pure continuous numerical convex QP and solve it directly in
 * pure binary64 using [NumericalConvexQpSolver] (zero exact arithmetic).
 */
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
internal fun trySolveDirectNumericalConvexQp(
    graph: SpatialExpressionGraph,
    feasibilityTolerance: Double,
    stop: ExecutionControl,
    hasOperatorSlack: Boolean = false,
): DirectConvexQpOutcome? {
    if (stop() || graph.ops.isEmpty() || graph.guardedRows.isNotEmpty()) return null
    for (spec in graph.columns) {
        if (spec.kind != BnbColumnKind.REAL) return null
    }
    val binding = extractObjectiveBinding(graph, allowObjRowSlack = true) ?: return null

    // Every op must be a zero-slack Product or Square whose result column is exclusive to the objective.
    val producerOp = IntArray(graph.numColumns) { -1 }
    val isProductResult = BooleanArray(graph.numColumns)
    for ((idx, op) in graph.ops.withIndex()) {
        if (hasOperatorSlack && op.readsSlack) return null
        if (op.operator != NonlinearOperator.Product && op.operator != NonlinearOperator.Square) return null
        val res = op.result
        if (producerOp[res] >= 0) return null
        if (graph.isNonlinearArgument[res]) return null
        if (!isRedundantOpResultBound(op, graph)) return null
        // Result column may appear only in the objective-defining row (if indirected) or in no linear rows (if direct).
        val rows = graph.rowsByColumn[res]
        if (binding.objRowIdx >= 0) {
            if (rows.size != 1 || rows[0] != binding.objRowIdx) return null
        } else {
            if (rows.isNotEmpty()) return null
        }
        producerOp[res] = idx
        isProductResult[res] = true
    }

    // Build mapping from decision columns (excluding product result columns and objCol) to QP variables 0..n-1.
    val colToQp = IntArray(graph.numColumns) { -1 }
    val qpToCol = IntArrayList(graph.numColumns)
    for (c in 0 until graph.numColumns) {
        if (c == binding.objCol || isProductResult[c]) continue
        colToQp[c] = qpToCol.size
        qpToCol.add(c)
    }
    val n = qpToCol.size
    if (n == 0) return null

    // Decline before Hessian assembly and convexity checks if the KKT system exceeds the direct IPM cap.
    var estimatedKkt = 0
    for (q in 0 until n) {
        val spec = graph.columns[qpToCol[q]]
        if (!(spec.lower.isFinite() && spec.lower == spec.upper)) estimatedKkt++
    }
    for (rowIdx in graph.linearRows.indices) {
        if (rowIdx == binding.objRowIdx) continue
        val row = graph.linearRows[rowIdx]
        if (!row.lower.isFinite() && !row.upper.isFinite()) continue
        estimatedKkt += if (row.lower.isFinite() && row.lower == row.upper) 1 else 2
        if (estimatedKkt > QP_IPM_MAX_KKT_DIM) return null
    }
    if (estimatedKkt > QP_IPM_MAX_KKT_DIM) return null

    // Extract linear costs, symmetric Hessian H (in 0.5 * x^T H x + c^T x + d), and outward source-rounding errors.
    val linearCosts = DoubleArray(n)
    val linearCostSourceErr = DoubleArray(n)
    val hessianSourceErr = DoubleArray(n)
    var anyLinearErr = false
    var anyHessianErr = false
    val terms = HessianTerms()
    var badValue = false
    binding.effectiveCoeffs.forEach { col, coeff ->
        if (!coeff.isFinite()) {
            badValue = true
            return@forEach
        }
        val coeffErr = binding.effectiveCoeffErrors.getOrDefault(col, 0.0)
        val opIdx = producerOp[col]
        if (opIdx >= 0) {
            val op = graph.ops[opIdx]
            val a = colToQp[op.arguments[0]]
            val b = colToQp[op.rightFactor]
            if (a < 0 || b < 0) {
                badValue = true
                return@forEach
            }
            terms.add(a, b, coeff)
            forEachRowError(a, b, coeffErr) { row, err ->
                hessianSourceErr[row] = addErrorUpper(hessianSourceErr[row], err)
                anyHessianErr = true
            }
        } else {
            val q = colToQp[col]
            if (q < 0) {
                badValue = true
                return@forEach
            }
            linearCosts[q] += coeff
            if (coeffErr > 0.0) {
                linearCostSourceErr[q] = addErrorUpper(linearCostSourceErr[q], coeffErr)
                anyLinearErr = true
            }
        }
    }
    if (badValue || terms.size == 0) return null
    val hessian = terms.build(n)
    if (hessian.nnzUpper == 0) return null

    val psdCheck = NumericalConvexQpSolver.checkConvexity(
        hessian = hessian,
        stop = stop,
        maxComponentDim = QP_MAX_DENSE_COMPONENT_DIM,
        hessianSourceErr = if (anyHessianErr) hessianSourceErr else null,
    )
    val psd = (psdCheck as? NumericalQpPsdCheck.Convex)?.decomposition ?: return null

    val varLower = DoubleArray(n) { graph.columns[qpToCol[it]].lower }
    val varUpper = DoubleArray(n) { graph.columns[qpToCol[it]].upper }
    val boxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
    val qpRows = ArrayList<NumericalQpLinearRow>(graph.linearRows.size)
    for (rowIdx in graph.linearRows.indices) {
        if (rowIdx == binding.objRowIdx) continue
        val row = graph.linearRows[rowIdx]
        val cols = IntArray(row.columns.size)
        val coeffs = DoubleArray(row.columns.size)
        var coeffErrs: DoubleArray? = null
        for (k in row.columns.indices) {
            val origCol = row.columns[k]
            val q = colToQp[origCol]
            if (q < 0) return null
            cols[k] = q
            val cBox = row.coeffBox(k)
            val cMid = if (cBox.isPoint) row.coefficients[k] else boxCenter(cBox)
            coeffs[k] = cMid
            val cErr = boxHalfWidth(cBox, cMid)
            if (cErr > 0.0) {
                val errs = coeffErrs ?: DoubleArray(row.columns.size).also { coeffErrs = it }
                errs[k] = cErr
            }
        }
        val loErr = row.exactLower?.let { exact ->
            val b = exactFractionBox(exact)
            if (b.isPoint) 0.0 else max(abs(b.upper - row.lower), abs(row.lower - b.lower)).nextUp()
        } ?: 0.0
        val hiErr = row.exactUpper?.let { exact ->
            val b = exactFractionBox(exact)
            if (b.isPoint) 0.0 else max(abs(b.upper - row.upper), abs(row.upper - b.lower)).nextUp()
        } ?: 0.0
        val rhsErr = max(loErr, hiErr)
        val baseSlack = if (row.readsSlack) row.rowSlackInBox(boxes) else 0.0
        val totalSlack = addErrorUpper(baseSlack, rhsErr)
        qpRows.add(
            NumericalQpLinearRow(
                columns = cols,
                coefficients = coeffs,
                lower = row.lower,
                upper = row.upper,
                rowSlack = totalSlack,
                coeffSourceErr = coeffErrs,
            ),
        )
    }

    val qpProblem = NumericalQpProblem(
        numVars = n,
        hessian = hessian,
        linearCosts = linearCosts,
        constant = binding.effectiveConstant,
        varLower = varLower,
        varUpper = varUpper,
        rows = qpRows,
        hessianSourceErr = if (anyHessianErr) hessianSourceErr else null,
        linearCostSourceErr = if (anyLinearErr) linearCostSourceErr else null,
        constantSourceErr = binding.effectiveConstantError,
    )
    val solution = NumericalConvexQpSolver.solve(qpProblem, psd, feasibilityTolerance, stop) ?: return null

    // Reconstruct full graph column vector (decision cols + product result cols + optional objCol).
    val fullPoint = DoubleArray(graph.numColumns)
    for (q in 0 until n) {
        fullPoint[qpToCol[q]] = solution.primal[q]
    }
    for (op in graph.ops) {
        val v = if (op.operator == NonlinearOperator.Square) {
            val a = fullPoint[op.arguments[0]]
            a * a
        } else {
            fullPoint[op.arguments[0]] * fullPoint[op.arguments[1]]
        }
        if (!v.isFinite()) return null
        fullPoint[op.result] = v
    }
    if (binding.objCol >= 0) {
        val objRow = graph.linearRows[binding.objRowIdx]
        var sumOther = 0.0
        for (k in objRow.columns.indices) {
            val col = objRow.columns[k]
            if (col != binding.objCol) sumOther += objRow.coefficients[k] * fullPoint[col]
        }
        val objVal = (objRow.lower - sumOther) / binding.aObj
        if (!objVal.isFinite()) return null
        fullPoint[binding.objCol] = objVal
    }
    val adjustedDualBound = solution.certifiedDualBound?.let { rawDual ->
        when {
            binding.objRowSlack <= 0.0 -> rawDual
            !binding.objRowSlack.isFinite() -> null
            else -> (rawDual - binding.objRowSlack).nextDown().takeIf { it.isFinite() }
        }
    }
    return DirectConvexQpOutcome(
        fullPoint = fullPoint,
        primalObjective = solution.primalObjective,
        certifiedDualBound = adjustedDualBound,
        iterations = solution.iterations,
        converged = solution.converged,
    )
}

/**
 * Computes per-operator estimator direction requirements (`UNDER_ONLY`, `OVER_ONLY`, or `BOTH`)
 * so monotonic quadratic/nonlinear results skip redundant relaxation cuts.
 *
 * Columns in [protectedColumns] (such as binary product columns referenced by BQP or RLT cuts)
 * keep `BOTH` so cutting planes with mixed signs retain both McCormick sides.
 */
@Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
internal fun computeOperatorMonotonicity(
    graph: SpatialExpressionGraph,
    protectedColumns: IntHashSet = IntHashSet(),
): Array<EstimatorNeed> {
    val numOps = graph.ops.size
    if (numOps == 0) return emptyArray()
    val binding = extractObjectiveBinding(graph)
    val producerCount = IntArray(graph.numColumns)
    for (op in graph.ops) producerCount[op.result]++

    val guardedCols = IntHashSet()
    for (g in graph.guardedRows) {
        guardedCols.add(g.activatorColumn)
        for (col in g.row.columns) guardedCols.add(col)
    }

    // Single linear pass over all non-objective linear rows to record per-column monotonicity needs in O(nnz).
    val rowNeedUnder = BooleanArray(graph.numColumns)
    val rowNeedOver = BooleanArray(graph.numColumns)
    val mergedRow = MutableIntDoubleMap()
    for (rowIdx in graph.linearRows.indices) {
        if (binding != null && rowIdx == binding.objRowIdx) continue
        val row = graph.linearRows[rowIdx]
        val hasHi = row.upper.isFinite()
        val hasLo = row.lower.isFinite()
        if (!hasHi && !hasLo) continue
        mergedRow.clear()
        for (k in row.columns.indices) {
            val col = row.columns[k]
            mergedRow.put(col, mergedRow.getOrDefault(col, 0.0) + row.coefficients[k])
        }
        mergedRow.forEach { col, coeff ->
            if (coeff == 0.0) return@forEach
            if (hasHi) {
                if (coeff > 0.0) rowNeedUnder[col] = true else rowNeedOver[col] = true
            }
            if (hasLo) {
                if (coeff > 0.0) rowNeedOver[col] = true else rowNeedUnder[col] = true
            }
        }
    }

    return Array(numOps) { idx ->
        val op = graph.ops[idx]
        val w = op.result
        if (graph.isNonlinearArgument[w] || producerCount[w] > 1 || w in protectedColumns || w in guardedCols) {
            return@Array EstimatorNeed.BOTH
        }
        var needUnder = rowNeedUnder[w]
        var needOver = rowNeedOver[w]
        val spec = graph.columns[w]
        // w >= lo is tightened by overestimators (lo <= over); w <= hi is tightened by underestimators (under <= hi).
        if (spec.lower.isFinite() && (op.operator != NonlinearOperator.Square || spec.lower > 0.0)) {
            needOver = true
        }
        if (spec.upper.isFinite()) needUnder = true

        if (binding != null) {
            val effObj = binding.effectiveCoeffs.getOrDefault(w, 0.0)
            if (effObj > 0.0) needUnder = true
            else if (effObj < 0.0) needOver = true
        } else {
            val directObj = graph.objective?.coefficients?.getOrNull(w) ?: 0.0
            if (directObj > 0.0) needUnder = true
            else if (directObj < 0.0) needOver = true
        }

        when {
            needUnder && !needOver -> EstimatorNeed.UNDER_ONLY
            needOver && !needUnder -> EstimatorNeed.OVER_ONLY
            else -> EstimatorNeed.BOTH
        }
    }
}

/**
 * Numerical quadratic reformulation pass on [SpatialExpressionGraph]:
 * - Decomposes exclusive quadratic objective blocks (and one-sided quadratic constraint blocks) into
 *   connected components.
 * - Replaces non-binary PSD blocks (size >= 2) via complete-pivoting LDL^T with univariate convex
 *   `Square` ops (`z_p = l_p^T x`, `s_p = z_p^2 >= 0`), yielding globally valid convex tangents even on
 *   open variables while collapsing O(k^2) bilinear products to at most k squares.
 * - Replaces dense bounded continuous indefinite objective blocks (`k <= maxEigenDim`, `ops > 2k`) via
 *   cyclic Jacobi eigendecomposition with at most k univariate `Square` ops.
 * - Preserves binary-only product blocks intact for BQP and RLT cutting planes, and records every
 *   eliminated product in [SpatialExpressionGraph.eliminatedProducts] for point reconstruction.
 */
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
internal fun reformulateNumericalQuadratics(
    graph: SpatialExpressionGraph,
    stop: ExecutionControl,
    maxEigenDim: Int = 64,
    hasOperatorSlack: Boolean = false,
): SpatialExpressionGraph {
    if (stop() || graph.ops.isEmpty()) return graph

    val producerOp = IntArray(graph.numColumns) { -1 }
    val producerCount = IntArray(graph.numColumns)
    for ((idx, op) in graph.ops.withIndex()) {
        producerCount[op.result]++
        if (producerOp[op.result] < 0) producerOp[op.result] = idx
    }
    val guardedCols = IntHashSet()
    for (g in graph.guardedRows) {
        guardedCols.add(g.activatorColumn)
        for (col in g.row.columns) guardedCols.add(col)
    }

    fun isExclusiveQuadResult(col: Int, allowedRowIdx: Int, checkObjectiveUnused: Boolean = false): Boolean {
        val opIdx = producerOp[col]
        if (opIdx < 0 || producerCount[col] != 1) return false
        val op = graph.ops[opIdx]
        if (hasOperatorSlack && op.readsSlack) return false
        if (op.operator != NonlinearOperator.Product && op.operator != NonlinearOperator.Square) return false
        if (graph.isNonlinearArgument[col] || col in guardedCols) return false
        if (checkObjectiveUnused && (graph.objective?.coefficients?.getOrNull(col) ?: 0.0) != 0.0) return false
        if (!isRedundantOpResultBound(op, graph)) return false
        val rows = graph.rowsByColumn[col]
        return if (allowedRowIdx >= 0) {
            rows.size == 1 && rows[0] == allowedRowIdx
        } else {
            rows.isEmpty()
        }
    }

    fun isBinarySpec(spec: SpatialColumnSpec): Boolean =
        spec.kind == BnbColumnKind.BOOLEAN ||
            (spec.kind == BnbColumnKind.INTEGER && spec.lower >= 0.0 && spec.upper <= 1.0)

    // Real mirrors of binary/integer columns (e.g. `c_i - r_i = 0` from QuadraticSourceLowering) count as discrete.
    val mirror = mirrorRepresentatives(graph)
    val mirrorIsBinary = BooleanArray(graph.numColumns)
    val mirrorIsDiscrete = BooleanArray(graph.numColumns)
    for (c in 0 until graph.numColumns) {
        val rep = mirror[c]
        val spec = graph.columns[c]
        if (spec.kind != BnbColumnKind.REAL) mirrorIsDiscrete[rep] = true
        if (isBinarySpec(spec)) mirrorIsBinary[rep] = true
    }
    fun isBinaryCol(col: Int): Boolean = mirrorIsBinary[mirror[col]]
    fun isDiscreteCol(col: Int): Boolean = mirrorIsDiscrete[mirror[col]]

    val columns = graph.columns.toMutableList()
    val linearRows = graph.linearRows.toMutableList()
    val removedOps = BooleanArray(graph.ops.size)
    val addedOps = ArrayList<SpatialOpNode>()
    val eliminatedProducts = graph.eliminatedProducts.toMutableList()
    var changed = false
    var nextOpId = graph.ops.size

    fun addLinearAux(nodes: IntArray, weights: DoubleArray): Int {
        val zCol = columns.size
        columns.add(SpatialColumnSpec("_qform_z$zCol", BnbColumnKind.REAL))
        val rowCols = IntArrayList(nodes.size + 1)
        val rowCoeffs = ArrayList<Double>(nodes.size + 1)
        val exactCoeffs = ArrayList<BigFraction>(nodes.size + 1)
        for (i in nodes.indices) {
            val w = weights[i]
            if (w == 0.0) continue
            val bf = BigFraction.ofDouble(w) ?: return -1
            rowCols.add(nodes[i])
            rowCoeffs.add(w)
            exactCoeffs.add(bf)
        }
        rowCols.add(zCol)
        rowCoeffs.add(-1.0)
        exactCoeffs.add(BigFraction.MINUS_ONE)
        linearRows.add(
            SpatialLinearRow(
                columns = rowCols.toIntArray(),
                coefficients = DoubleArray(rowCoeffs.size) { rowCoeffs[it] },
                exactCoefficients = exactCoeffs,
                lower = 0.0,
                upper = 0.0,
                exactLower = BigFraction.ZERO,
                exactUpper = BigFraction.ZERO,
            ),
        )
        return zCol
    }

    fun addSquareOp(zCol: Int): Int {
        val sCol = columns.size
        columns.add(
            SpatialColumnSpec(
                name = "_qform_s$sCol",
                kind = BnbColumnKind.REAL,
                lower = 0.0,
                upper = Double.POSITIVE_INFINITY,
                exactLower = BigFraction.ZERO,
                exactUpper = null,
            ),
        )
        addedOps.add(SpatialOpNode(nextOpId++, NonlinearOperator.Square, intArrayOf(zCol), sCol, readsSlack = false))
        return sCol
    }

    fun retireProductResult(opIdx: Int) {
        removedOps[opIdx] = true
        val op = graph.ops[opIdx]
        val colA = op.arguments[0]
        val colB = op.rightFactor
        val colW = op.result
        eliminatedProducts.add(Triple(colA, colB, colW))
        val spec = columns[colW]
        val fixed = 0.0.coerceIn(spec.lower, spec.upper)
        val exactFixed = BigFraction.ofDouble(fixed) ?: BigFraction.ZERO
        columns[colW] = spec.copy(
            lower = fixed,
            upper = fixed,
            exactLower = exactFixed,
            exactUpper = exactFixed,
        )
    }

    // How far `0.5 * x^T R x` can move over the box, for a residual R with the given absolute row sums.
    fun residualBoxDelta(
        nodes: IntArray,
        baseRowSums: DoubleArray?,
        sourceErr: MutableIntDoubleMap,
        rowOf: IntArray,
        coalesceErr: DoubleArray?,
    ): Double? {
        var delta = 0.0
        for (i in nodes.indices) {
            val source = addErrorUpper(sourceErr.getOrDefault(nodes[i], 0.0), coalesceErr?.get(rowOf[i]) ?: 0.0)
            val r = addErrorUpper(baseRowSums?.get(i) ?: 0.0, source)
            if (r <= 0.0) continue
            val spec = columns[nodes[i]]
            if (!spec.lower.isFinite() || !spec.upper.isFinite()) return null
            val maxX = max(abs(spec.lower), abs(spec.upper))
            val term = (0.5 * r * maxX * maxX).nextUp()
            if (!term.isFinite()) return null
            delta = (delta + term).nextUp()
        }
        return delta
    }

    // Replaces the products of one block with a weighted square per mode, or leaves every list as it was when a
    // weight or factor has no finite value.
    fun replaceProducts(
        rewrite: QuadraticRewrite,
        products: IntArrayList,
        nodes: IntArray,
        modes: DoubleArray,
        vectors: Array<DoubleArray>,
        sign: Double,
        zeroCut: Double,
        delta: Double,
    ) {
        val savedCols = columns.size
        val savedRows = linearRows.size
        val savedOps = addedOps.size
        val savedNextOpId = nextOpId
        val newSCols = IntArrayList(modes.size)
        val newSWeights = ArrayList<Double>(modes.size)
        for (p in modes.indices) {
            if (abs(modes[p]) <= zeroCut) continue
            val weight = 0.5 * modes[p] * sign
            val exact = if (weight.isFinite()) BigFraction.ofDouble(weight) else null
            val zCol = if (exact == null) -1 else addLinearAux(nodes, vectors[p])
            if (zCol < 0) {
                while (columns.size > savedCols) columns.removeAt(columns.lastIndex)
                while (linearRows.size > savedRows) linearRows.removeAt(linearRows.lastIndex)
                while (addedOps.size > savedOps) addedOps.removeAt(addedOps.lastIndex)
                nextOpId = savedNextOpId
                return
            }
            newSCols.add(addSquareOp(zCol))
            newSWeights.add(weight)
        }
        for (i in 0 until products.size) {
            rewrite.removedColumns.add(graph.ops[products[i]].result)
            retireProductResult(products[i])
        }
        for (i in 0 until newSCols.size) {
            rewrite.squareColumns.add(newSCols[i])
            rewrite.squareWeights.add(newSWeights[i])
        }
        if (delta > 0.0) rewrite.delta = (rewrite.delta + delta).nextUp()
        rewrite.changed = true
    }

    fun splitIndefiniteBlock(
        rewrite: QuadraticRewrite,
        products: IntArrayList,
        nodes: IntArray,
        dense: Array<DoubleArray>,
        sourceErr: MutableIntDoubleMap,
        rowOf: IntArray,
        coalesceErr: DoubleArray?,
    ) {
        val eig = symmetricEigen(dense, stop) ?: return
        var delta = residualBoxDelta(nodes, eig.rowResidualSums, sourceErr, rowOf, coalesceErr) ?: return
        var maxXSq = 1.0
        for (v in nodes) {
            val m = max(abs(columns[v].lower), abs(columns[v].upper))
            maxXSq = max(maxXSq, m * m)
        }
        val zeroCut = QP_EIGEN_ZERO_TOL * eig.matrixInfNorm
        // Any discarded negative eigenmode raises the relaxation unless its box worst case is
        // absorbed into `delta`; check total `delta` before retiring the original products.
        for (p in eig.eigenvalues.indices) {
            val lam = eig.eigenvalues[p]
            if (abs(lam) <= zeroCut && lam < 0.0) {
                val vec = eig.eigenvectors[p]
                var linMax = 0.0
                for (i in nodes.indices) {
                    val xMax = max(abs(columns[nodes[i]].lower), abs(columns[nodes[i]].upper))
                    val term = (abs(vec[i]) * xMax).nextUp()
                    linMax = (linMax + term).nextUp()
                }
                val modeBound = (0.5 * abs(lam) * (linMax * linMax).nextUp()).nextUp()
                if (!modeBound.isFinite()) return
                delta = (delta + modeBound).nextUp()
            }
        }
        if (!delta.isFinite() || delta > QP_EIGEN_MAX_RELATIVE_RESIDUAL * max(1.0, eig.matrixInfNorm * maxXSq)) return
        replaceProducts(rewrite, products, nodes, eig.eigenvalues, eig.eigenvectors, 1.0, zeroCut, delta)
    }

    // Reformulates the products of one row or objective, block by block. `columnOf` maps Hessian rows to columns.
    fun rewriteBlocks(
        products: IntArrayList,
        terms: HessianTerms,
        columnOf: IntArray,
        sourceErr: MutableIntDoubleMap,
        sign: Double,
        splitIndefinite: Boolean,
    ): QuadraticRewrite {
        val rewrite = QuadraticRewrite()
        val hessian = terms.build(columnOf.size)
        val components = hessian.connectedComponents(stop) ?: return rewrite
        val scratch = IntArray(columnOf.size) { -1 }
        val componentOf = IntArray(columnOf.size) { -1 }
        for (cIdx in components.indices) {
            for (v in components[cIdx]) componentOf[v] = cIdx
        }
        val compOpLists = Array(components.size) { IntArrayList() }
        val compHasBoundaryOp = BooleanArray(components.size)
        for (k in 0 until products.size) {
            val cA = componentOf[terms.row(k)]
            val cB = componentOf[terms.column(k)]
            if (cA >= 0 && cA == cB) {
                compOpLists[cA].add(products[k])
            } else {
                if (cA >= 0) compHasBoundaryOp[cA] = true
                if (cB >= 0) compHasBoundaryOp[cB] = true
            }
        }
        for (cIdx in components.indices) {
            if (stop()) break
            if (compHasBoundaryOp[cIdx]) continue
            val rows = components[cIdx]
            if (rows.size < 2 || rows.size > QP_MAX_DENSE_COMPONENT_DIM) continue
            val nodes = IntArray(rows.size) { columnOf[rows[it]] }
            // Preserve binary-only blocks so BQP triangle/odd-cycle and RLT cuts keep their product graph.
            if (nodes.all { isBinaryCol(it) }) continue
            val compOps = compOpLists[cIdx]
            if (compOps.isEmpty()) continue
            val dense = hessian.extractDenseBlock(rows, scratch)
            val coalesceErr = hessian.coalesceRowErrors
            val psd = pivotedLdltPsd(dense, stop, allowGershgorinShift = true)
            if (psd is PsdBlockResult.PositiveSemidefinite) {
                val base = if (psd.gershgorinCertifiedPsd) null else psd.rowResidualSums
                val delta = residualBoxDelta(nodes, base, sourceErr, rows, coalesceErr) ?: continue
                // Pivots are kept whatever their size, so no mode falls under the cut.
                replaceProducts(rewrite, compOps, nodes, psd.pivots, psd.factors, sign, zeroCut = -1.0, delta)
            } else if (splitIndefinite && psd == PsdBlockResult.Indefinite &&
                nodes.size <= maxEigenDim &&
                compOps.size > 2 * nodes.size &&
                nodes.all {
                    !isDiscreteCol(it) &&
                        columns[it].lower.isFinite() && columns[it].upper.isFinite()
                }
            ) {
                splitIndefiniteBlock(rewrite, compOps, nodes, dense, sourceErr, rows, coalesceErr)
            }
        }
        return rewrite
    }

    // --- Part 1: Objective quadratic reformulation ---
    val binding = extractObjectiveBinding(graph)
    var updatedObjective = graph.objective
    if (binding != null) {
        val directObjCoeffs = if (binding.objRowIdx < 0) graph.objective?.coefficients?.copyOf() else null
        val quadOpsInObj = IntArrayList()
        val terms = HessianTerms()
        val objSourceErr = MutableIntDoubleMap()
        binding.effectiveCoeffs.forEach { col, coeff ->
            if (coeff != 0.0 && coeff.isFinite() && isExclusiveQuadResult(col, binding.objRowIdx)) {
                val op = graph.ops[producerOp[col]]
                quadOpsInObj.add(producerOp[col])
                terms.add(op.arguments[0], op.rightFactor, coeff)
                val coeffErr = binding.effectiveCoeffErrors.getOrDefault(col, 0.0)
                forEachRowError(op.arguments[0], op.rightFactor, coeffErr) { row, err ->
                    objSourceErr.put(row, addErrorUpper(objSourceErr.getOrDefault(row, 0.0), err))
                }
            }
        }
        val rewrite = if (quadOpsInObj.size >= 2) {
            val identity = IntArray(graph.numColumns) { it }
            rewriteBlocks(quadOpsInObj, terms, identity, objSourceErr, sign = 1.0, splitIndefinite = true)
        } else null
        if (rewrite != null && rewrite.changed) {
            changed = true
            val objective = updatedObjective
            if (binding.objRowIdx >= 0) {
                linearRows[binding.objRowIdx] = linearRows[binding.objRowIdx]
                    .rewritten(rewrite, scale = -binding.aObj / binding.cObj) ?: return graph
                if (rewrite.delta > 0.0 && objective != null) {
                    val nextConst = (objective.constant - rewrite.delta).nextDown()
                    val nextExact = BigFraction.ofDouble(nextConst) ?: objective.exactConstant
                    updatedObjective = objective.resized(columns.size, nextConst, nextExact)
                }
            } else if (directObjCoeffs != null && objective != null) {
                val resized = DoubleArray(columns.size)
                for (c in directObjCoeffs.indices) {
                    if (c !in rewrite.removedColumns) resized[c] = directObjCoeffs[c]
                }
                for (i in 0 until rewrite.squareColumns.size) {
                    resized[rewrite.squareColumns[i]] += rewrite.squareWeights[i]
                }
                val nextConst = if (rewrite.delta > 0.0) {
                    (objective.constant - rewrite.delta).nextDown()
                } else objective.constant
                val nextExact = BigFraction.ofDouble(nextConst) ?: objective.exactConstant
                updatedObjective = SpatialObjective(resized, constant = nextConst, exactConstant = nextExact)
            }
        }
    }

    // --- Part 2: One-sided convex quadratic constraint reformulation ---
    val origRowCount = graph.linearRows.size
    val rowSourceErr = MutableIntDoubleMap()
    val localMap = MutableIntIntMap()
    val localToGlobal = IntArrayList()
    fun localId(globalCol: Int): Int {
        val existing = localMap.getOrDefault(globalCol, -1)
        if (existing >= 0) return existing
        val id = localToGlobal.size
        localToGlobal.add(globalCol)
        localMap.put(globalCol, id)
        return id
    }
    for (rowIdx in 0 until origRowCount) {
        if (stop()) break
        if (binding != null && rowIdx == binding.objRowIdx) continue
        val row = linearRows[rowIdx]
        // Relative source row slack depends on the sum of original term magnitudes; skip rows with
        // nonzero relative slack so quadratic cancellation cannot shrink the permitted tolerance band.
        if (row.readsSlack && row.rowRelTol > 0.0) continue
        val hasLo = row.lower.isFinite()
        val hasHi = row.upper.isFinite()
        if (hasLo == hasHi) continue // skip equalities and doubly-bounded/free rows
        // Sign flips so the constraint reads `sum_k signedCoeff * x_k <= rhs`.
        val rowSign = if (hasHi) 1.0 else -1.0
        val quadOpsInRow = IntArrayList()
        val terms = HessianTerms()
        rowSourceErr.clear()
        localMap.clear()
        localToGlobal.clear()
        for (k in row.columns.indices) {
            val col = row.columns[k]
            if (!isExclusiveQuadResult(col, rowIdx, checkObjectiveUnused = true)) continue
            val opIdx = producerOp[col]
            if (removedOps[opIdx]) continue
            val cBox = row.coeffBox(k)
            val cMid = if (cBox.isPoint) row.coefficients[k] else boxCenter(cBox)
            val coeff = cMid * rowSign
            if (coeff != 0.0 && coeff.isFinite()) {
                val op = graph.ops[opIdx]
                quadOpsInRow.add(opIdx)
                terms.add(localId(op.arguments[0]), localId(op.rightFactor), coeff)
                forEachRowError(op.arguments[0], op.rightFactor, boxHalfWidth(cBox, cMid)) { source, err ->
                    rowSourceErr.put(source, addErrorUpper(rowSourceErr.getOrDefault(source, 0.0), err))
                }
            }
        }
        if (quadOpsInRow.size < 2) continue
        val rewrite = rewriteBlocks(
            quadOpsInRow, terms, localToGlobal.toIntArray(), rowSourceErr, rowSign, splitIndefinite = false,
        )
        if (!rewrite.changed) continue
        val newLo = if (hasLo && rewrite.delta > 0.0) (row.lower - rewrite.delta).nextDown() else row.lower
        val newHi = if (hasHi && rewrite.delta > 0.0) (row.upper + rewrite.delta).nextUp() else row.upper
        linearRows[rowIdx] = row.rewritten(
            rewrite,
            scale = 1.0,
            lower = newLo,
            upper = newHi,
            exactLower = if (hasLo && rewrite.delta > 0.0) BigFraction.ofDouble(newLo) else row.exactLower,
            exactUpper = if (hasHi && rewrite.delta > 0.0) BigFraction.ofDouble(newHi) else row.exactUpper,
        ) ?: continue
        changed = true
    }

    if (!changed) return graph

    val finalOps = ArrayList<SpatialOpNode>(graph.ops.size + addedOps.size)
    for (idx in graph.ops.indices) {
        if (!removedOps[idx]) {
            val op = graph.ops[idx]
            finalOps.add(SpatialOpNode(finalOps.size, op.operator, op.arguments, op.result, op.readsSlack))
        }
    }
    for (op in addedOps) {
        finalOps.add(SpatialOpNode(finalOps.size, op.operator, op.arguments, op.result, op.readsSlack))
    }
    val finalObjective = updatedObjective?.let { obj ->
        if (obj.coefficients.size < columns.size) obj.resized(columns.size) else obj
    }
    return SpatialExpressionGraph(
        columns = columns,
        linearRows = linearRows,
        ops = finalOps,
        objective = finalObjective,
        guardedRows = graph.guardedRows,
        eliminatedProducts = eliminatedProducts,
        eliminatedLinearDefs = graph.eliminatedLinearDefs,
    )
}

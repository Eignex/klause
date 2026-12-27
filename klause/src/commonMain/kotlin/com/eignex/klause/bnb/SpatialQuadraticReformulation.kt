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
    val hRows = IntArrayList()
    val hCols = IntArrayList()
    val hVals = ArrayList<Double>()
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
            val b = if (op.operator == NonlinearOperator.Square) a else colToQp[op.arguments[1]]
            if (a < 0 || b < 0) {
                badValue = true
                return@forEach
            }
            if (a == b) {
                hRows.add(a)
                hCols.add(a)
                hVals.add(2.0 * coeff)
                if (coeffErr > 0.0) {
                    hessianSourceErr[a] = addErrorUpper(hessianSourceErr[a], (2.0 * coeffErr).nextUp())
                    anyHessianErr = true
                }
            } else {
                hRows.add(minOf(a, b))
                hCols.add(maxOf(a, b))
                hVals.add(coeff)
                if (coeffErr > 0.0) {
                    hessianSourceErr[a] = addErrorUpper(hessianSourceErr[a], coeffErr)
                    hessianSourceErr[b] = addErrorUpper(hessianSourceErr[b], coeffErr)
                    anyHessianErr = true
                }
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
    if (badValue || hVals.isEmpty()) return null
    val hessian = SparseSymmetricMatrix.fromUpperEntries(
        n,
        hRows.toIntArray(),
        hCols.toIntArray(),
        DoubleArray(hVals.size) { hVals[it] },
    )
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

    // Resolve zero-slack exact mirror equalities `a*c0 - a*c1 = 0` (e.g. `c_i - r_i = 0` from
    // QuadraticSourceLowering) so real mirrors of binary/integer columns are recognized accurately.
    val mirrorParent = IntArray(graph.numColumns) { it }
    fun findMirror(x: Int): Int {
        var r = x
        while (mirrorParent[r] != r) r = mirrorParent[r]
        var cur = x
        while (cur != r) {
            val nxt = mirrorParent[cur]
            mirrorParent[cur] = r
            cur = nxt
        }
        return r
    }
    for (row in graph.linearRows) {
        if (row.readsSlack || row.strictLower || row.strictUpper || row.columns.size != 2) continue
        if (row.exactLower != BigFraction.ZERO || row.exactUpper != BigFraction.ZERO) continue
        val c0 = row.columns[0]
        val c1 = row.columns[1]
        if (c0 == c1) continue
        val a0 = row.exactCoeff(0)
        val a1 = row.exactCoeff(1)
        if (!a0.isZero && a0 == a1.negated()) {
            val r0 = findMirror(c0)
            val r1 = findMirror(c1)
            if (r0 != r1) mirrorParent[r1] = r0
        }
    }
    val mirrorIsBinary = BooleanArray(graph.numColumns)
    val mirrorIsDiscrete = BooleanArray(graph.numColumns)
    for (c in 0 until graph.numColumns) {
        val rep = findMirror(c)
        val spec = graph.columns[c]
        if (spec.kind != BnbColumnKind.REAL) mirrorIsDiscrete[rep] = true
        if (isBinarySpec(spec)) mirrorIsBinary[rep] = true
    }
    fun isBinaryCol(col: Int): Boolean = mirrorIsBinary[findMirror(col)]
    fun isDiscreteCol(col: Int): Boolean = mirrorIsDiscrete[findMirror(col)]

    val columns = graph.columns.toMutableList()
    val linearRows = graph.linearRows.toMutableList()
    val removedOps = BooleanArray(graph.ops.size)
    val addedOps = ArrayList<SpatialOpNode>()
    val eliminatedProducts = graph.eliminatedProducts.toMutableList()
    var objConstantShift = 0.0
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
        val colB = if (op.operator == NonlinearOperator.Square) colA else op.arguments[1]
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

    fun residualBoxDelta(nodes: IntArray, rowResidualSums: DoubleArray): Double? {
        var delta = 0.0
        for (i in nodes.indices) {
            val r = rowResidualSums[i]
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

    // --- Part 1: Objective quadratic reformulation ---
    val binding = extractObjectiveBinding(graph)
    val directObjCoeffs = if (binding != null && binding.objRowIdx < 0) {
        graph.objective?.coefficients?.copyOf()
    } else null
    val extraObjRowCols = IntArrayList()
    val extraObjRowCoeffs = ArrayList<Double>()
    val removedObjCols = IntHashSet()

    if (binding != null) {
        val quadOpsInObj = IntArrayList()
        val quadWeights = ArrayList<Double>()
        val objSourceErr = DoubleArray(graph.numColumns)
        binding.effectiveCoeffs.forEach { col, coeff ->
            if (coeff != 0.0 && coeff.isFinite() && isExclusiveQuadResult(col, binding.objRowIdx)) {
                val opIdx = producerOp[col]
                quadOpsInObj.add(opIdx)
                quadWeights.add(coeff)
                val coeffErr = binding.effectiveCoeffErrors.getOrDefault(col, 0.0)
                if (coeffErr > 0.0) {
                    val op = graph.ops[opIdx]
                    val a = op.arguments[0]
                    val b = if (op.operator == NonlinearOperator.Square) a else op.arguments[1]
                    if (a == b) {
                        objSourceErr[a] = addErrorUpper(objSourceErr[a], (2.0 * coeffErr).nextUp())
                    } else {
                        objSourceErr[a] = addErrorUpper(objSourceErr[a], coeffErr)
                        objSourceErr[b] = addErrorUpper(objSourceErr[b], coeffErr)
                    }
                }
            }
        }
        if (quadOpsInObj.size >= 2) {
            val hRows = IntArrayList(quadOpsInObj.size)
            val hCols = IntArrayList(quadOpsInObj.size)
            val hVals = ArrayList<Double>(quadOpsInObj.size)
            for (k in 0 until quadOpsInObj.size) {
                val op = graph.ops[quadOpsInObj[k]]
                val coeff = quadWeights[k]
                val a = op.arguments[0]
                val b = if (op.operator == NonlinearOperator.Square) a else op.arguments[1]
                if (a == b) {
                    hRows.add(a)
                    hCols.add(a)
                    hVals.add(2.0 * coeff)
                } else {
                    hRows.add(minOf(a, b))
                    hCols.add(maxOf(a, b))
                    hVals.add(coeff)
                }
            }
            val hessian = SparseSymmetricMatrix.fromUpperEntries(
                graph.numColumns,
                hRows.toIntArray(),
                hCols.toIntArray(),
                DoubleArray(hVals.size) { hVals[it] },
            )
            val components = hessian.connectedComponents(stop)
            if (components != null) {
                val globalToLocal = IntArray(graph.numColumns) { -1 }
                val colToComp = IntArray(graph.numColumns) { -1 }
                for (cIdx in components.indices) {
                    for (v in components[cIdx]) colToComp[v] = cIdx
                }
                val compOpLists = Array(components.size) { IntArrayList() }
                val compHasBoundaryOp = BooleanArray(components.size)
                for (k in 0 until quadOpsInObj.size) {
                    val op = graph.ops[quadOpsInObj[k]]
                    val cA = colToComp[op.arguments[0]]
                    val cB = if (op.operator == NonlinearOperator.Square) cA else colToComp[op.arguments[1]]
                    if (cA >= 0 && cA == cB) {
                        compOpLists[cA].add(quadOpsInObj[k])
                    } else {
                        if (cA >= 0) compHasBoundaryOp[cA] = true
                        if (cB >= 0) compHasBoundaryOp[cB] = true
                    }
                }
                for (cIdx in components.indices) {
                    if (stop()) break
                    if (compHasBoundaryOp[cIdx]) continue
                    val nodes = components[cIdx]
                    if (nodes.size < 2 || nodes.size > QP_MAX_DENSE_COMPONENT_DIM) continue
                    // Preserve binary-only blocks so BQP triangle/odd-cycle and RLT cuts keep their product graph.
                    if (nodes.all { isBinaryCol(it) }) continue
                    val compOps = compOpLists[cIdx]
                    if (compOps.isEmpty()) continue
                    val dense = hessian.extractDenseBlock(nodes, globalToLocal)
                    val psd = pivotedLdltPsd(dense, stop, allowGershgorinShift = true)
                    val coalErr = hessian.coalesceRowErrors
                    if (psd is PsdBlockResult.PositiveSemidefinite) {
                        val combinedResid = DoubleArray(nodes.size) { local ->
                            val base = if (psd.gershgorinCertifiedPsd) 0.0 else psd.rowResidualSums[local]
                            val col = nodes[local]
                            val src = addErrorUpper(objSourceErr[col], coalErr?.get(col) ?: 0.0)
                            addErrorUpper(base, src)
                        }
                        val delta = residualBoxDelta(nodes, combinedResid) ?: continue
                        val savedCols = columns.size
                        val savedRows = linearRows.size
                        val savedOps = addedOps.size
                        val savedNextOpId = nextOpId
                        val newSCols = IntArrayList(psd.rank)
                        val newSWeights = ArrayList<Double>(psd.rank)
                        var ok = true
                        for (p in 0 until psd.rank) {
                            val halfD = 0.5 * psd.pivots[p]
                            if (!halfD.isFinite() || BigFraction.ofDouble(halfD) == null) {
                                ok = false
                                break
                            }
                            val zCol = addLinearAux(nodes, psd.factors[p])
                            if (zCol < 0) {
                                ok = false
                                break
                            }
                            val sCol = addSquareOp(zCol)
                            newSCols.add(sCol)
                            newSWeights.add(halfD)
                        }
                        if (!ok) {
                            while (columns.size > savedCols) columns.removeAt(columns.lastIndex)
                            while (linearRows.size > savedRows) linearRows.removeAt(linearRows.lastIndex)
                            while (addedOps.size > savedOps) addedOps.removeAt(addedOps.lastIndex)
                            nextOpId = savedNextOpId
                            continue
                        }
                        for (i in 0 until compOps.size) {
                            val opIdx = compOps[i]
                            removedObjCols.add(graph.ops[opIdx].result)
                            retireProductResult(opIdx)
                        }
                        for (i in 0 until newSCols.size) {
                            extraObjRowCols.add(newSCols[i])
                            extraObjRowCoeffs.add(newSWeights[i])
                        }
                        if (delta > 0.0) objConstantShift = (objConstantShift + delta).nextUp()
                        changed = true
                    } else if (psd == PsdBlockResult.Indefinite &&
                        nodes.size <= maxEigenDim &&
                        compOps.size > 2 * nodes.size &&
                        nodes.all {
                            !isDiscreteCol(it) &&
                                columns[it].lower.isFinite() && columns[it].upper.isFinite()
                        }
                    ) {
                        val eig = symmetricEigen(dense, stop) ?: continue
                        val combinedResid = DoubleArray(nodes.size) { local ->
                            val col = nodes[local]
                            val src = addErrorUpper(objSourceErr[col], coalErr?.get(col) ?: 0.0)
                            addErrorUpper(eig.rowResidualSums[local], src)
                        }
                        var delta = residualBoxDelta(nodes, combinedResid) ?: continue
                        var maxXSq = 1.0
                        for (v in nodes) {
                            val m = max(abs(columns[v].lower), abs(columns[v].upper))
                            maxXSq = max(maxXSq, m * m)
                        }
                        val zeroCut = QP_EIGEN_ZERO_TOL * eig.matrixInfNorm
                        // Any discarded negative eigenmode raises the relaxation unless its box worst case is
                        // absorbed into `delta`; check total `delta` before retiring the original products.
                        var droppedValid = true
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
                                if (!modeBound.isFinite()) {
                                    droppedValid = false
                                    break
                                }
                                delta = (delta + modeBound).nextUp()
                            }
                        }
                        if (!droppedValid || !delta.isFinite() ||
                            delta > QP_EIGEN_MAX_RELATIVE_RESIDUAL * max(1.0, eig.matrixInfNorm * maxXSq)
                        ) {
                            continue
                        }
                        val savedCols = columns.size
                        val savedRows = linearRows.size
                        val savedOps = addedOps.size
                        val savedNextOpId = nextOpId
                        val newSCols = IntArrayList(nodes.size)
                        val newSWeights = ArrayList<Double>(nodes.size)
                        var ok = true
                        for (p in eig.eigenvalues.indices) {
                            val lam = eig.eigenvalues[p]
                            if (abs(lam) <= zeroCut) continue
                            val halfLam = 0.5 * lam
                            if (!halfLam.isFinite() || BigFraction.ofDouble(halfLam) == null) {
                                ok = false
                                break
                            }
                            val zCol = addLinearAux(nodes, eig.eigenvectors[p])
                            if (zCol < 0) {
                                ok = false
                                break
                            }
                            val sCol = addSquareOp(zCol)
                            newSCols.add(sCol)
                            newSWeights.add(halfLam)
                        }
                        if (!ok) {
                            while (columns.size > savedCols) columns.removeAt(columns.lastIndex)
                            while (linearRows.size > savedRows) linearRows.removeAt(linearRows.lastIndex)
                            while (addedOps.size > savedOps) addedOps.removeAt(addedOps.lastIndex)
                            nextOpId = savedNextOpId
                            continue
                        }
                        for (i in 0 until compOps.size) {
                            val opIdx = compOps[i]
                            removedObjCols.add(graph.ops[opIdx].result)
                            retireProductResult(opIdx)
                        }
                        for (i in 0 until newSCols.size) {
                            extraObjRowCols.add(newSCols[i])
                            extraObjRowCoeffs.add(newSWeights[i])
                        }
                        if (delta > 0.0) objConstantShift = (objConstantShift + delta).nextUp()
                        changed = true
                    }
                }
            }
        }
    }

    // Apply objective row / direct objective updates if any objective blocks were reformulated.
    var updatedObjective = graph.objective
    if (changed && binding != null) {
        if (binding.objRowIdx >= 0) {
            val origRow = linearRows[binding.objRowIdx]
            val backScale = -binding.aObj / binding.cObj
            val newCols = IntArrayList(origRow.columns.size + extraObjRowCols.size)
            val newCoeffs = ArrayList<Double>(origRow.columns.size + extraObjRowCols.size)
            val newExact = ArrayList<BigFraction>(origRow.columns.size + extraObjRowCols.size)
            for (k in origRow.columns.indices) {
                val c = origRow.columns[k]
                if (c in removedObjCols) continue
                newCols.add(c)
                newCoeffs.add(origRow.coefficients[k])
                newExact.add(origRow.exactCoeff(k))
            }
            for (i in 0 until extraObjRowCols.size) {
                val coeff = extraObjRowCoeffs[i] * backScale
                val bf = BigFraction.ofDouble(coeff) ?: return graph
                newCols.add(extraObjRowCols[i])
                newCoeffs.add(coeff)
                newExact.add(bf)
            }
            linearRows[binding.objRowIdx] = SpatialLinearRow(
                columns = newCols.toIntArray(),
                coefficients = DoubleArray(newCoeffs.size) { newCoeffs[it] },
                exactCoefficients = newExact,
                lower = origRow.lower,
                upper = origRow.upper,
                exactLower = origRow.exactLower,
                exactUpper = origRow.exactUpper,
                strictLower = origRow.strictLower,
                strictUpper = origRow.strictUpper,
                readsSlack = origRow.readsSlack,
                exactRowAbsTol = origRow.exactRowAbsTol,
                exactRowRelTol = origRow.exactRowRelTol,
            )
            if (objConstantShift > 0.0 && updatedObjective != null) {
                val nextConst = (updatedObjective.constant - objConstantShift).nextDown()
                val nextExact = BigFraction.ofDouble(nextConst) ?: updatedObjective.exactConstant
                updatedObjective = SpatialObjective(
                    coefficients = updatedObjective.coefficients.copyOf(columns.size),
                    exactCoefficients = updatedObjective.exactCoefficients?.let { list ->
                        List(columns.size) { if (it < list.size) list[it] else BigFraction.ZERO }
                    },
                    constant = nextConst,
                    exactConstant = nextExact,
                )
            }
        } else if (directObjCoeffs != null && updatedObjective != null) {
            val resized = DoubleArray(columns.size)
            for (c in directObjCoeffs.indices) {
                if (c !in removedObjCols) resized[c] = directObjCoeffs[c]
            }
            for (i in 0 until extraObjRowCols.size) {
                resized[extraObjRowCols[i]] += extraObjRowCoeffs[i]
            }
            val nextConst = if (objConstantShift > 0.0) {
                (updatedObjective.constant - objConstantShift).nextDown()
            } else updatedObjective.constant
            val nextExact = BigFraction.ofDouble(nextConst) ?: updatedObjective.exactConstant
            updatedObjective = SpatialObjective(resized, constant = nextConst, exactConstant = nextExact)
        }
    }

    // --- Part 2: One-sided convex quadratic constraint reformulation ---
    val origRowCount = graph.linearRows.size
    val rowSourceErr = MutableIntDoubleMap()
    val localMap = MutableIntIntMap()
    val localToGlobal = IntArrayList()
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
        val quadWeights = ArrayList<Double>()
        val quadErrs = ArrayList<Double>()
        for (k in row.columns.indices) {
            val col = row.columns[k]
            if (!isExclusiveQuadResult(col, rowIdx, checkObjectiveUnused = true)) continue
            val opIdx = producerOp[col]
            if (removedOps[opIdx]) continue
            val cBox = row.coeffBox(k)
            val cMid = if (cBox.isPoint) row.coefficients[k] else boxCenter(cBox)
            val coeff = cMid * rowSign
            if (coeff != 0.0 && coeff.isFinite()) {
                quadOpsInRow.add(opIdx)
                quadWeights.add(coeff)
                quadErrs.add(boxHalfWidth(cBox, cMid))
            }
        }
        if (quadOpsInRow.size < 2) continue
        rowSourceErr.clear()
        localMap.clear()
        localToGlobal.clear()
        fun localId(globalCol: Int): Int {
            val existing = localMap.getOrDefault(globalCol, -1)
            if (existing >= 0) return existing
            val id = localToGlobal.size
            localToGlobal.add(globalCol)
            localMap.put(globalCol, id)
            return id
        }
        val hRows = IntArrayList(quadOpsInRow.size)
        val hCols = IntArrayList(quadOpsInRow.size)
        val hVals = ArrayList<Double>(quadOpsInRow.size)
        for (k in 0 until quadOpsInRow.size) {
            val op = graph.ops[quadOpsInRow[k]]
            val coeff = quadWeights[k]
            val cErr = quadErrs[k]
            val ga = op.arguments[0]
            val gb = if (op.operator == NonlinearOperator.Square) ga else op.arguments[1]
            val a = localId(ga)
            val b = if (ga == gb) a else localId(gb)
            if (a == b) {
                hRows.add(a)
                hCols.add(a)
                hVals.add(2.0 * coeff)
                if (cErr > 0.0) {
                    rowSourceErr.put(ga, addErrorUpper(rowSourceErr.getOrDefault(ga, 0.0), (2.0 * cErr).nextUp()))
                }
            } else {
                hRows.add(minOf(a, b))
                hCols.add(maxOf(a, b))
                hVals.add(coeff)
                if (cErr > 0.0) {
                    rowSourceErr.put(ga, addErrorUpper(rowSourceErr.getOrDefault(ga, 0.0), cErr))
                    rowSourceErr.put(gb, addErrorUpper(rowSourceErr.getOrDefault(gb, 0.0), cErr))
                }
            }
        }
        val localDim = localToGlobal.size
        val hessian = SparseSymmetricMatrix.fromUpperEntries(
            localDim,
            hRows.toIntArray(),
            hCols.toIntArray(),
            DoubleArray(hVals.size) { hVals[it] },
        )
        val components = hessian.connectedComponents(stop) ?: continue
        val localScratch = IntArray(localDim) { -1 }
        val localToComp = IntArray(localDim) { -1 }
        for (cIdx in components.indices) {
            for (v in components[cIdx]) localToComp[v] = cIdx
        }
        val compOpLists = Array(components.size) { IntArrayList() }
        val compHasBoundaryOp = BooleanArray(components.size)
        for (k in 0 until quadOpsInRow.size) {
            val op = graph.ops[quadOpsInRow[k]]
            val localA = localMap.getOrDefault(op.arguments[0], -1)
            val localB = if (op.operator == NonlinearOperator.Square) {
                localA
            } else {
                localMap.getOrDefault(op.arguments[1], -1)
            }
            val cA = if (localA >= 0) localToComp[localA] else -1
            val cB = if (localB >= 0) localToComp[localB] else -1
            if (cA >= 0 && cA == cB) {
                compOpLists[cA].add(quadOpsInRow[k])
            } else {
                if (cA >= 0) compHasBoundaryOp[cA] = true
                if (cB >= 0) compHasBoundaryOp[cB] = true
            }
        }
        val removedRowCols = IntHashSet()
        val extraRowCols = IntArrayList()
        val extraRowCoeffs = ArrayList<Double>()
        var rowDelta = 0.0
        var rowChanged = false
        for (cIdx in components.indices) {
            if (stop()) break
            if (compHasBoundaryOp[cIdx]) continue
            val localNodes = components[cIdx]
            if (localNodes.size < 2 || localNodes.size > QP_MAX_DENSE_COMPONENT_DIM) continue
            val nodes = IntArray(localNodes.size) { localToGlobal[localNodes[it]] }
            if (nodes.all { isBinaryCol(it) }) continue
            val compOps = compOpLists[cIdx]
            if (compOps.isEmpty()) continue
            val dense = hessian.extractDenseBlock(localNodes, localScratch)
            val psd = pivotedLdltPsd(dense, stop, allowGershgorinShift = true)
            if (psd !is PsdBlockResult.PositiveSemidefinite) continue
            val rowCoalErr = hessian.coalesceRowErrors
            val combinedResid = DoubleArray(nodes.size) { local ->
                val base = if (psd.gershgorinCertifiedPsd) 0.0 else psd.rowResidualSums[local]
                val src = addErrorUpper(
                    rowSourceErr.getOrDefault(nodes[local], 0.0),
                    rowCoalErr?.get(localNodes[local]) ?: 0.0,
                )
                addErrorUpper(base, src)
            }
            val delta = residualBoxDelta(nodes, combinedResid) ?: continue
            val savedCols = columns.size
            val savedRows = linearRows.size
            val savedOps = addedOps.size
            val savedNextOpId = nextOpId
            val newSCols = IntArrayList(psd.rank)
            val newSWeights = ArrayList<Double>(psd.rank)
            var ok = true
            for (p in 0 until psd.rank) {
                val halfD = 0.5 * psd.pivots[p] * rowSign
                if (!halfD.isFinite() || BigFraction.ofDouble(halfD) == null) {
                    ok = false
                    break
                }
                val zCol = addLinearAux(nodes, psd.factors[p])
                if (zCol < 0) {
                    ok = false
                    break
                }
                val sCol = addSquareOp(zCol)
                newSCols.add(sCol)
                newSWeights.add(halfD)
            }
            if (!ok) {
                while (columns.size > savedCols) columns.removeAt(columns.lastIndex)
                while (linearRows.size > savedRows) linearRows.removeAt(linearRows.lastIndex)
                while (addedOps.size > savedOps) addedOps.removeAt(addedOps.lastIndex)
                nextOpId = savedNextOpId
                continue
            }
            for (i in 0 until compOps.size) {
                val opIdx = compOps[i]
                removedRowCols.add(graph.ops[opIdx].result)
                retireProductResult(opIdx)
            }
            for (i in 0 until newSCols.size) {
                extraRowCols.add(newSCols[i])
                extraRowCoeffs.add(newSWeights[i])
            }
            if (delta > 0.0) rowDelta = (rowDelta + delta).nextUp()
            rowChanged = true
        }
        if (rowChanged) {
            val newCols = IntArrayList(row.columns.size + extraRowCols.size)
            val newCoeffs = ArrayList<Double>(row.columns.size + extraRowCols.size)
            val newExact = ArrayList<BigFraction>(row.columns.size + extraRowCols.size)
            for (k in row.columns.indices) {
                val c = row.columns[k]
                if (c in removedRowCols) continue
                newCols.add(c)
                newCoeffs.add(row.coefficients[k])
                newExact.add(row.exactCoeff(k))
            }
            var ok = true
            for (i in 0 until extraRowCols.size) {
                val coeff = extraRowCoeffs[i]
                val bf = BigFraction.ofDouble(coeff)
                if (bf == null) {
                    ok = false
                    break
                }
                newCols.add(extraRowCols[i])
                newCoeffs.add(coeff)
                newExact.add(bf)
            }
            if (!ok) continue
            val newLo = if (hasLo && rowDelta > 0.0) (row.lower - rowDelta).nextDown() else row.lower
            val newHi = if (hasHi && rowDelta > 0.0) (row.upper + rowDelta).nextUp() else row.upper
            val newExactLo = if (hasLo && rowDelta > 0.0) BigFraction.ofDouble(newLo) else row.exactLower
            val newExactHi = if (hasHi && rowDelta > 0.0) BigFraction.ofDouble(newHi) else row.exactUpper
            linearRows[rowIdx] = SpatialLinearRow(
                columns = newCols.toIntArray(),
                coefficients = DoubleArray(newCoeffs.size) { newCoeffs[it] },
                exactCoefficients = newExact,
                lower = newLo,
                upper = newHi,
                exactLower = newExactLo,
                exactUpper = newExactHi,
                strictLower = row.strictLower,
                strictUpper = row.strictUpper,
                readsSlack = row.readsSlack,
                exactRowAbsTol = row.exactRowAbsTol,
                exactRowRelTol = row.exactRowRelTol,
            )
            changed = true
        }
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
        if (obj.coefficients.size < columns.size) {
            SpatialObjective(
                coefficients = obj.coefficients.copyOf(columns.size),
                exactCoefficients = obj.exactCoefficients?.let { list ->
                    List(columns.size) { if (it < list.size) list[it] else BigFraction.ZERO }
                },
                constant = obj.constant,
                exactConstant = obj.exactConstant,
            )
        } else obj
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

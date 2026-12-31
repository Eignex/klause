package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.outwardAddLower
import com.eignex.klause.arithmetic.nonlinear.outwardAddUpper
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.isExactProduct
import com.eignex.klause.util.isExactSum
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.collections.sortedKeys
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

internal sealed interface SpatialNumericalPresolveResult {
    data object Infeasible : SpatialNumericalPresolveResult
    data class Reduced(val graph: SpatialExpressionGraph) : SpatialNumericalPresolveResult
}

/**
 * Pure binary64 nonlinear presolve over a [SpatialExpressionGraph]:
 * 1. Root numerical FBBT ([SpatialPropagator.propagateNumerical]) to tighten variable boxes and detect
 *    infeasibility before convex QP detection, quadratic reformulation, or spatial B&B.
 * 2. Safe zero-rounding linear-equality substitution:
 *    - Exact 2-variable aliases `x_k = x_j` (substituted into linear rows, guarded rows, nonlinear ops,
 *      and objective, collapsing `Product(x_j, x_j)` into convex `Square(x_j)`).
 *    - Exact 2-variable negations `x_k = -x_j` when `x_k` only enters linear rows, objective, `Square`,
 *      or `Abs` (`Square(-x) = Square(x)`, `Abs(-x) = Abs(x)`).
 *    - Free real linear-only definitions `x_k = rhs - sum_{j != k} a_j x_j` (with `|a_k| == 1` and small
 *      fill-in) when every substituted coefficient and RHS is verified exact in binary64 via TwoSum /
 *      Dekker exact-product checks (zero exact-rational fallback).
 */
internal object SpatialNumericalPresolve {
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun presolve(
        graph: SpatialExpressionGraph,
        integralityTol: Double = lpIntegralityTolerance(),
        operatorAbsTol: Double = 0.0,
        operatorRelTol: Double = 0.0,
        stop: ExecutionControl = ExecutionControl.Never,
        tuning: BnbTuning = BnbTuning.DEFAULT,
    ): SpatialNumericalPresolveResult {
        if (stop() || graph.numColumns == 0) return SpatialNumericalPresolveResult.Reduced(graph)
        val n = graph.numColumns

        fun tightenedBoxes(source: SpatialExpressionGraph): Array<RealBox>? {
            val boxes = Array(n) { source.columns[it].numericalBox() }
            val outcome = SpatialPropagator.propagateNumerical(
                graph = source,
                boxes = boxes,
                integralityTol = integralityTol,
                operatorAbsTol = operatorAbsTol,
                operatorRelTol = operatorRelTol,
                stop = stop,
                tuning = tuning,
            )
            return boxes.takeIf { outcome !is SpatialPropagationResult.Conflict }
        }
        val boxes = tightenedBoxes(graph) ?: return SpatialNumericalPresolveResult.Infeasible
        if (stop()) return SpatialNumericalPresolveResult.Reduced(graph)

        val maxLpBits = tuning.spatialMaxLpBits
        val maxFbbtLpBound = graph.maxFbbtLpBound()
        // Keep a single-use free objective epigraph column unbounded and un-eliminated so downstream
        // objective binding (direct convex QP and quadratic reformulation) keeps the exact defining row.
        val freeObjCol = graph.epigraphColumn()

        fun representableBound(value: Double): BigFraction? {
            if (!value.isFinite() || abs(value) > maxFbbtLpBound) return null
            val bf = BigFraction.ofDouble(value) ?: return null
            return bf.takeIf { it.maxBitLength() <= maxLpBits }
        }

        // The columns of `source` with every bound the boxes improve and the LP can represent, or null when none is.
        fun tightenedSpecs(source: SpatialExpressionGraph, boxes: Array<RealBox>): ArrayList<SpatialColumnSpec>? {
            var anyTight = false
            val specs = ArrayList<SpatialColumnSpec>(n)
            for (c in 0 until n) {
                val orig = source.columns[c]
                val nextBox = boxes[c]
                val eligible = c != freeObjCol
                val loBf = if (eligible && nextBox.lower > orig.lower) representableBound(nextBox.lower) else null
                val hiBf = if (eligible && nextBox.upper < orig.upper) representableBound(nextBox.upper) else null
                if (loBf == null && hiBf == null) {
                    specs.add(orig)
                    continue
                }
                anyTight = true
                specs.add(
                    orig.copy(
                        lower = if (loBf != null) nextBox.lower else orig.lower,
                        upper = if (hiBf != null) nextBox.upper else orig.upper,
                        exactLower = loBf ?: orig.exactLower,
                        exactUpper = hiBf ?: orig.exactUpper,
                        strictLower = loBf == null && orig.strictLower,
                        strictUpper = hiBf == null && orig.strictUpper,
                    ),
                )
            }
            return specs.takeIf { anyTight }
        }
        val rootSpecs = tightenedSpecs(graph, boxes)
        val boxesChanged = rootSpecs != null
        val colSpecs = rootSpecs ?: ArrayList(graph.columns)

        // Track column roles so substitutions only touch eligible real variables.
        val isOpResult = BooleanArray(n)
        val isGuardedActivator = BooleanArray(n)
        val isInGuardedRow = BooleanArray(n)
        val isInNonEvenOp = BooleanArray(n)
        val isInAnyOp = BooleanArray(n)
        for (op in graph.ops) {
            isOpResult[op.result] = true
            isInAnyOp[op.result] = true
            val evenSymmetric = op.operator == NonlinearOperator.Square || op.operator == NonlinearOperator.Abs
            for (arg in op.arguments) {
                isInAnyOp[arg] = true
                if (!evenSymmetric) isInNonEvenOp[arg] = true
            }
        }
        for (g in graph.guardedRows) {
            isGuardedActivator[g.activatorColumn] = true
            for (c in g.row.columns) isInGuardedRow[c] = true
        }

        val rows = ArrayList<SpatialLinearRow?>(graph.linearRows)
        val isQuotientDivisor = BooleanArray(n)
        val rowsByCol = Array(n) { IntArrayList() }
        for (rIdx in rows.indices) {
            val r = rows[rIdx] ?: continue
            if (r.quotientDivisorCol in isQuotientDivisor.indices) isQuotientDivisor[r.quotientDivisorCol] = true
            for (c in r.columns) rowsByCol[c].add(rIdx)
        }
        val rowVisitStamp = IntArray(rows.size)
        var visitToken = 0
        val ops = ArrayList<SpatialOpNode>(graph.ops)
        val guardedRows = ArrayList<SpatialGuardedRow?>(graph.guardedRows)
        val guardedByCol = Array(n) { IntArrayList() }
        for (gIdx in guardedRows.indices) {
            val g = guardedRows[gIdx] ?: continue
            for (c in g.row.columns) guardedByCol[c].add(gIdx)
        }
        val guardedVisitStamp = IntArray(guardedRows.size)
        var guardedVisitToken = 0
        var objCoeffs = graph.objective?.coefficients?.copyOf()
        var objExact = graph.objective?.exactCoefficients?.toMutableList()
        var objConst = graph.objective?.constant ?: 0.0
        var objExactConst = graph.objective?.exactConstant ?: BigFraction.ZERO
        val eliminated = BooleanArray(n)
        val eliminatedDefs = ArrayList<EliminatedLinearDef>(graph.eliminatedLinearDefs)
        var substitutedAny = false

        fun rowExactBinary64(row: SpatialLinearRow): Boolean {
            if (row.readsSlack || row.strictLower || row.strictUpper) return false
            if (!row.lower.isFinite() || row.lower != row.upper) return false
            if (row.exactLower != null && row.exactUpper != null && row.exactLower != row.exactUpper) return false
            if (row.exactLower != null && !isExactly(row.lower, row.exactLower)) return false
            return hasExactCoefficients(row)
        }

        fun substituteRow(
            row: SpatialLinearRow,
            target: Int,
            repCols: IntArray,
            repCoeffs: DoubleArray,
            repConst: Double,
        ): SpatialLinearRow? {
            var foundIdx = -1
            for (k in row.columns.indices) {
                if (row.columns[k] == target) {
                    foundIdx = k
                    break
                }
            }
            if (foundIdx < 0) return row
            if (row.quotientDivisorCol == target) return null
            // Skip rows with relative tolerance slack because term cancellation could tighten the row's slack.
            if (row.readsSlack && row.rowRelTol > 0.0) return null
            // Refuse substitution if this row has non-dyadic exact coefficients to avoid losing source accuracy.
            if (!hasExactCoefficients(row)) return null
            val coeffTarget = row.coefficients[foundIdx]
            val merged = MutableIntDoubleMap(row.columns.size + repCols.size)
            fun accumulate(col: Int, v: Double): Boolean {
                val sum = if (merged.containsKey(col)) {
                    exactAddOrNull(merged.getOrDefault(col, 0.0), v) ?: return false
                } else {
                    v
                }
                if (sum == 0.0) merged.remove(col) else merged.put(col, sum)
                return true
            }
            for (k in row.columns.indices) {
                if (k == foundIdx) continue
                val v = row.coefficients[k]
                if (v != 0.0 && !accumulate(row.columns[k], v)) return null
            }
            for (j in repCols.indices) {
                val prod = exactMulOrNull(coeffTarget, repCoeffs[j]) ?: return null
                if (prod != 0.0 && !accumulate(repCols[j], prod)) return null
            }
            val constShift = exactMulOrNull(coeffTarget, repConst) ?: return null
            val newLo = if (row.lower.isFinite()) {
                exactAddOrNull(row.lower, -constShift) ?: return null
            } else {
                row.lower
            }
            val newHi = if (row.upper.isFinite()) {
                exactAddOrNull(row.upper, -constShift) ?: return null
            } else {
                row.upper
            }
            if (constShift != 0.0) {
                if (row.exactLower != null && !isExactly(row.lower, row.exactLower)) return null
                if (row.exactUpper != null && !isExactly(row.upper, row.exactUpper)) return null
            }
            val outCols = merged.sortedKeys()
            if (outCols.isEmpty() && row.quotientDivisorCol >= 0 && (newLo != 0.0 || newHi != 0.0)) return null
            val outCoeffs = DoubleArray(outCols.size) { merged.getOrDefault(outCols[it], 0.0) }
            val nextExactLo = if (constShift == 0.0) {
                row.exactLower
            } else {
                newLo.takeIf { it.isFinite() }?.let(BigFraction::ofDouble)
            }
            val nextExactHi = if (constShift == 0.0) {
                row.exactUpper
            } else {
                newHi.takeIf { it.isFinite() }?.let(BigFraction::ofDouble)
            }
            return SpatialLinearRow(
                columns = outCols,
                coefficients = outCoeffs,
                exactCoefficients = null,
                lower = newLo,
                upper = newHi,
                exactLower = nextExactLo,
                exactUpper = nextExactHi,
                strictLower = row.strictLower,
                strictUpper = row.strictUpper,
                readsSlack = row.readsSlack,
                exactRowAbsTol = row.exactRowAbsTol,
                exactRowRelTol = row.exactRowRelTol,
                quotientDivisorCol = row.quotientDivisorCol,
            )
        }

        fun trySubstituteObjective(
            target: Int,
            repCols: IntArray,
            repCoeffs: DoubleArray,
            repConst: Double,
        ): Boolean {
            val coeffs = objCoeffs ?: return true
            if (target >= coeffs.size || coeffs[target] == 0.0) return true
            val ex = objExact
            if (ex != null) {
                if (!isExactly(coeffs[target], ex[target])) return false
                for (c in repCols) if (!isExactly(coeffs[c], ex[c])) return false
            }
            val cTarget = coeffs[target]
            val newValues = DoubleArray(repCols.size)
            for (j in repCols.indices) {
                val prod = exactMulOrNull(cTarget, repCoeffs[j]) ?: return false
                val sum = exactAddOrNull(coeffs[repCols[j]], prod) ?: return false
                newValues[j] = sum
            }
            val constShift = exactMulOrNull(cTarget, repConst) ?: return false
            val newConst = exactAddOrNull(objConst, constShift) ?: return false
            if (constShift != 0.0 && !isExactly(objConst, objExactConst)) return false
            coeffs[target] = 0.0
            if (ex != null) ex[target] = BigFraction.ZERO
            for (j in repCols.indices) {
                val col = repCols[j]
                coeffs[col] = newValues[j]
                if (ex != null) ex[col] = BigFraction.ofDouble(newValues[j]) ?: return false
            }
            objConst = newConst
            if (constShift != 0.0) {
                objExactConst = BigFraction.ofDouble(newConst) ?: return false
            }
            return true
        }

        // Every row but `defining` that holds `target`, with it substituted; null when one cannot be.
        fun substituteIncidentRows(
            defining: Int,
            target: Int,
            repCols: IntArray,
            repCoeffs: DoubleArray,
            repConst: Double,
        ): List<Pair<Int, SpatialLinearRow>>? {
            val nextRows = ArrayList<Pair<Int, SpatialLinearRow>>()
            val stamp = ++visitToken
            val incidentRows = rowsByCol[target]
            for (k in 0 until incidentRows.size) {
                val i = incidentRows[k]
                if (i == defining || rowVisitStamp[i] == stamp) continue
                rowVisitStamp[i] = stamp
                val r = rows[i] ?: continue
                if (target !in r.columns) continue
                nextRows.add(i to (substituteRow(r, target, repCols, repCoeffs, repConst) ?: return null))
            }
            return nextRows
        }

        // Stores substituted rows; false when an emptied row is contradictory.
        fun commitRows(nextRows: List<Pair<Int, SpatialLinearRow>>, repCols: IntArray): Boolean {
            for ((i, sub) in nextRows) {
                if (sub.columns.isEmpty()) {
                    if (isEmptyRowInfeasible(sub)) return false
                    rows[i] = null
                } else {
                    rows[i] = sub
                    for (rc in repCols) rowsByCol[rc].add(i)
                }
            }
            return true
        }

        // Pass 1: 2-variable exact alias (`x_k = x_j`) and negation (`x_k = -x_j`) substitution.
        for (rIdx in rows.indices) {
            if (stop()) break
            val row = rows[rIdx] ?: continue
            if (row.columns.size != 2 || row.lower != 0.0 || !rowExactBinary64(row)) continue
            val c0 = row.columns[0]
            val c1 = row.columns[1]
            if (c0 == c1 || eliminated[c0] || eliminated[c1]) continue
            val a0 = row.coefficients[0]
            val a1 = row.coefficients[1]
            if (a0 == 0.0 || a1 == 0.0) continue
            val sign = when {
                a0 == -a1 -> 1.0
                a0 == a1 -> -1.0
                else -> continue
            }
            fun canEliminate(col: Int, into: Int): Boolean {
                if (col == freeObjCol || into == freeObjCol || colSpecs[col].kind != BnbColumnKind.REAL) return false
                if (isOpResult[col] || isGuardedActivator[col] || isQuotientDivisor[col]) return false
                if (sign < 0.0 && (isInNonEvenOp[col] || isInGuardedRow[col])) return false
                // Never turn `y = f(x)` into a self-referential op `y = f(y)`.
                if (isOpResult[into]) {
                    for (op in ops) {
                        if (op.result == into && col in op.arguments) return false
                    }
                }
                return true
            }
            val target: Int
            val keep: Int
            when {
                canEliminate(c1, c0) -> {
                    target = c1
                    keep = c0
                }
                canEliminate(c0, c1) -> {
                    target = c0
                    keep = c1
                }
                else -> continue
            }
            // Intersect target bounds (flipped when sign < 0) into keep bounds.
            val tSpec = colSpecs[target]
            val kSpec = colSpecs[keep]
            val mappedLo = if (sign > 0.0) tSpec.lower else -tSpec.upper
            val mappedHi = if (sign > 0.0) tSpec.upper else -tSpec.lower
            val mappedExactLo = if (sign > 0.0) tSpec.exactLower else tSpec.exactUpper?.negated()
            val mappedExactHi = if (sign > 0.0) tSpec.exactUpper else tSpec.exactLower?.negated()
            val mappedStrictLo = if (sign > 0.0) tSpec.strictLower else tSpec.strictUpper
            val mappedStrictHi = if (sign > 0.0) tSpec.strictUpper else tSpec.strictLower
            val merged = kSpec.intersected(mappedLo, mappedHi, mappedStrictLo, mappedStrictHi)
                ?: return SpatialNumericalPresolveResult.Infeasible
            val repCols = intArrayOf(keep)
            val repCoeffs = doubleArrayOf(sign)
            // Dry-run every incident row substitution before mutating state.
            val nextRows = substituteIncidentRows(rIdx, target, repCols, repCoeffs, 0.0) ?: continue
            val nextGuarded = ArrayList<Pair<Int, SpatialGuardedRow>>()
            var allOk = true
            val gStamp = ++guardedVisitToken
            val incidentGuarded = guardedByCol[target]
            for (k in 0 until incidentGuarded.size) {
                val gIdx = incidentGuarded[k]
                if (guardedVisitStamp[gIdx] == gStamp) continue
                guardedVisitStamp[gIdx] = gStamp
                val g = guardedRows[gIdx] ?: continue
                if (target !in g.row.columns) continue
                val sub = substituteRow(g.row, target, repCols, repCoeffs, 0.0)
                if (sub == null) {
                    allOk = false
                    break
                }
                nextGuarded.add(gIdx to SpatialGuardedRow(g.activatorColumn, g.activeWhenTrue, sub))
            }
            if (!allOk) continue
            if (!trySubstituteObjective(target, repCols, repCoeffs, 0.0)) continue

            if (!commitRows(nextRows, repCols)) return SpatialNumericalPresolveResult.Infeasible
            for ((gIdx, subG) in nextGuarded) {
                if (subG.row.columns.isEmpty()) {
                    if (isEmptyRowInfeasible(subG.row)) {
                        // Activating this guard produces a contradictory constant row; force the guard inactive.
                        val actCol = subG.activatorColumn
                        val actSpec = colSpecs[actCol]
                        val forced = if (subG.activeWhenTrue) 0.0 else 1.0
                        val forcedExact = if (subG.activeWhenTrue) BigFraction.ZERO else BigFraction.ONE
                        if (forced < actSpec.lower || forced > actSpec.upper) {
                            return SpatialNumericalPresolveResult.Infeasible
                        }
                        colSpecs[actCol] = actSpec.pinned(forced, forcedExact)
                    }
                    guardedRows[gIdx] = null
                } else {
                    guardedRows[gIdx] = subG
                    guardedByCol[keep].add(gIdx)
                }
            }
            for (opIdx in ops.indices) {
                val op = ops[opIdx]
                if (target !in op.arguments) continue
                val newArgs = IntArray(op.arguments.size) { k ->
                    if (op.arguments[k] == target) keep else op.arguments[k]
                }
                val newOp = if (op.operator == NonlinearOperator.Product && newArgs[0] == newArgs[1]) {
                    val divArg = if (op.quotientDivisorArg >= 0) 0 else -1
                    SpatialOpNode(
                        op.id, NonlinearOperator.Square, intArrayOf(newArgs[0]), op.result, op.readsSlack, divArg,
                    )
                } else {
                    SpatialOpNode(op.id, op.operator, newArgs, op.result, op.readsSlack, op.quotientDivisorArg)
                }
                ops[opIdx] = newOp
            }
            // Re-read colSpecs[keep] in case forced-inactive guarded row handling above tightened keep.
            val curKSpec = colSpecs[keep]
            val narrowed = curKSpec.intersected(merged.lower, merged.upper, merged.strictLower, merged.strictUpper)
                ?: return SpatialNumericalPresolveResult.Infeasible
            val newExactLo = when {
                curKSpec.exactLower == null -> mappedExactLo
                mappedExactLo == null -> curKSpec.exactLower
                mappedExactLo > curKSpec.exactLower -> mappedExactLo
                else -> curKSpec.exactLower
            }
            val newExactHi = when {
                curKSpec.exactUpper == null -> mappedExactHi
                mappedExactHi == null -> curKSpec.exactUpper
                mappedExactHi < curKSpec.exactUpper -> mappedExactHi
                else -> curKSpec.exactUpper
            }
            colSpecs[keep] = narrowed.copy(exactLower = newExactLo, exactUpper = newExactHi)
            // Pin eliminated column to 0 in the LP so it carries zero degrees of freedom; reconstruction restores it.
            colSpecs[target] = tSpec.pinned(0.0, BigFraction.ZERO)
            rows[rIdx] = null
            eliminated[target] = true
            if (isInAnyOp[target]) isInAnyOp[keep] = true
            if (isInNonEvenOp[target]) isInNonEvenOp[keep] = true
            if (isInGuardedRow[target]) isInGuardedRow[keep] = true
            eliminatedDefs.add(EliminatedLinearDef(target, repCols, repCoeffs, 0.0))
            substitutedAny = true
        }

        // Pass 2: Small-fill free real linear-only variable substitution `x_k = rhs - sum a_j x_j` with |a_k| == 1.
        val rowUseCounts = IntArray(n)
        for (r in rows) {
            if (r == null) continue
            for (c in r.columns) rowUseCounts[c]++
        }
        val maxSubArity = tuning.spatialPresolveMaxSubstitutionRowArity
        val maxSubUses = tuning.spatialPresolveMaxSubstitutionRowUses
        for (rIdx in rows.indices) {
            if (stop()) break
            val row = rows[rIdx] ?: continue
            val m = row.columns.size
            if (m < 2 || m > maxSubArity || !rowExactBinary64(row)) continue
            var targetPos = -1
            for (k in 0 until m) {
                val col = row.columns[k]
                if (col == freeObjCol || eliminated[col]) continue
                if (abs(row.coefficients[k]) != 1.0) continue
                val spec = colSpecs[col]
                if (spec.kind != BnbColumnKind.REAL || spec.lower.isFinite() || spec.upper.isFinite()) continue
                if (isInAnyOp[col] || isGuardedActivator[col] || isInGuardedRow[col] || isQuotientDivisor[col]) {
                    continue
                }
                if (rowUseCounts[col] > maxSubUses) continue
                targetPos = k
                break
            }
            if (targetPos < 0) continue
            val target = row.columns[targetPos]
            val pivotSign = row.coefficients[targetPos] // +1.0 or -1.0
            val repCols = IntArray(m - 1)
            val repCoeffs = DoubleArray(m - 1)
            var out = 0
            for (k in 0 until m) {
                if (k == targetPos) continue
                repCols[out] = row.columns[k]
                repCoeffs[out] = -row.coefficients[k] * pivotSign
                out++
            }
            val repConst = row.lower * pivotSign
            val nextRows = substituteIncidentRows(rIdx, target, repCols, repCoeffs, repConst) ?: continue
            if (!trySubstituteObjective(target, repCols, repCoeffs, repConst)) continue
            if (!commitRows(nextRows, repCols)) return SpatialNumericalPresolveResult.Infeasible
            colSpecs[target] = colSpecs[target].pinned(0.0, BigFraction.ZERO)
            rows[rIdx] = null
            eliminated[target] = true
            eliminatedDefs.add(EliminatedLinearDef(target, repCols, repCoeffs, repConst))
            substitutedAny = true
        }

        if (!boxesChanged && !substitutedAny) return SpatialNumericalPresolveResult.Reduced(graph)

        val finalRows = ArrayList<SpatialLinearRow>(rows.size)
        for (r in rows) if (r != null) finalRows.add(r)
        val finalGuarded = ArrayList<SpatialGuardedRow>(guardedRows.size)
        for (g in guardedRows) if (g != null) finalGuarded.add(g)
        val finalObj = graph.objective?.let {
            SpatialObjective(
                coefficients = objCoeffs ?: it.coefficients,
                exactCoefficients = objExact,
                constant = objConst,
                exactConstant = objExactConst,
            )
        }
        var reduced = SpatialExpressionGraph(
            columns = colSpecs,
            linearRows = finalRows,
            ops = ops,
            objective = finalObj,
            guardedRows = finalGuarded,
            eliminatedProducts = graph.eliminatedProducts,
            eliminatedLinearDefs = eliminatedDefs,
        )

        // Re-run FBBT after substitutions (e.g. newly collapsed Square ops or intersected alias bounds).
        if (substitutedAny && !stop()) {
            val boxes2 = tightenedBoxes(reduced) ?: return SpatialNumericalPresolveResult.Infeasible
            tightenedSpecs(reduced, boxes2)?.let { specs ->
                reduced = SpatialExpressionGraph(
                    columns = specs,
                    linearRows = reduced.linearRows,
                    ops = reduced.ops,
                    objective = reduced.objective,
                    guardedRows = reduced.guardedRows,
                    eliminatedProducts = reduced.eliminatedProducts,
                    eliminatedLinearDefs = reduced.eliminatedLinearDefs,
                )
            }
        }
        return SpatialNumericalPresolveResult.Reduced(reduced)
    }
}

/** This column with its double bounds cut to the given ones, or null when nothing is left; exact bounds stay. */
private fun SpatialColumnSpec.intersected(
    otherLower: Double,
    otherUpper: Double,
    otherStrictLower: Boolean,
    otherStrictUpper: Boolean,
): SpatialColumnSpec? {
    val lo = maxOf(lower, otherLower)
    val hi = minOf(upper, otherUpper)
    val strictLo = when {
        otherLower > lower -> otherStrictLower
        lower > otherLower -> strictLower
        else -> strictLower || otherStrictLower
    }
    val strictHi = when {
        otherUpper < upper -> otherStrictUpper
        upper < otherUpper -> strictUpper
        else -> strictUpper || otherStrictUpper
    }
    if (lo > hi || (lo == hi && (strictLo || strictHi))) return null
    return copy(lower = lo, upper = hi, strictLower = strictLo, strictUpper = strictHi)
}

private fun SpatialColumnSpec.pinned(value: Double, exact: BigFraction): SpatialColumnSpec = copy(
    lower = value,
    upper = value,
    exactLower = exact,
    exactUpper = exact,
    strictLower = false,
    strictUpper = false,
)

private fun isExactly(value: Double, exact: BigFraction): Boolean = BigFraction.ofDouble(value) == exact

private fun hasExactCoefficients(row: SpatialLinearRow): Boolean {
    val exact = row.exactCoefficients ?: return true
    return row.coefficients.indices.all { isExactly(row.coefficients[it], exact[it]) }
}

private fun isEmptyRowInfeasible(row: SpatialLinearRow): Boolean {
    val effLo = if (row.lower.isFinite() && row.readsSlack && !row.strictLower) {
        outwardAddLower(row.lower, -row.rowAbsTol)
    } else {
        row.lower
    }
    val effHi = if (row.upper.isFinite() && row.readsSlack && !row.strictUpper) {
        outwardAddUpper(row.upper, row.rowAbsTol)
    } else {
        row.upper
    }
    val loConflict = effLo.isFinite() && (0.0 < effLo || (row.strictLower && 0.0 == effLo))
    val hiConflict = effHi.isFinite() && (0.0 > effHi || (row.strictUpper && 0.0 == effHi))
    return loConflict || hiConflict
}

private fun exactAddOrNull(a: Double, b: Double): Double? = (a + b).takeIf { isExactSum(a, b, it) }

private fun exactMulOrNull(a: Double, b: Double): Double? = (a * b).takeIf { isExactProduct(a, b, it) }

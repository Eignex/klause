package com.eignex.klause.lp.cut

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ExactCutRow
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactRounding
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.ModelCut
import com.eignex.klause.lp.engine.NumericalCutRow
import com.eignex.klause.lp.engine.NumericalRounding
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.TableauCutRequest
import com.eignex.klause.lp.engine.TableauRowSource
import com.eignex.klause.lp.engine.cutEfficacy
import com.eignex.klause.lp.engine.integerTableauCuts
import com.eignex.klause.lp.engine.inwardLower
import com.eignex.klause.lp.engine.inwardUpper
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.minusProductUp
import com.eignex.klause.lp.engine.mixedIntegerTableauCuts
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.klause.util.TWO_POW_63
import com.eignex.klause.util.sortedNonzeroRowColumns
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

// Unified model-level cut separator in `lp/cut` supporting both pure-integer and mixed-integer
// `ExactLpModel`s under exact or numerical (float) mode:
//
// 1. Tableau Gomory + MIR cuts via `integerTableauCuts` (pure-integer) or `mixedIntegerTableauCuts`
//    (general mixed-integer / fractional / open-bound models), reusing the live basis when available.
// 2. Mixed-integer rounding (MIR) cuts over single active rows (Marchand & Wolsey, 2001) using
//    directed binary64 enclosures in numerical mode (zero exact fallback) or exact rational rounding
//    in exact mode.
// 3. Generalized single-node flow-cover cuts over continuous or integer fixed-charge rows.
// 4. Tight shared-variable row-pair aggregations: weighted 2-row c-MIR (eliminating shared positive
//    continuous variables) and `{0, 1/2}`-Chvátal-Gomory cuts on pure-integer pairs.
// 5. Efficacy ranking and orthogonality filtering via `selectNonparallelCuts`.
internal object ModelCutSeparator {
    @Suppress("LongParameterList")
    fun separate(
        exactModel: ExactLpModel,
        lpModel: LpModel?,
        basis: Basis?,
        primal: DoubleArray,
        numericalMode: Boolean,
        globalBoundsOnly: Boolean,
        maxCuts: Int? = null,
        workLimit: Long? = null,
        stop: ExecutionControl = ExecutionControl.Never,
        onWork: (Long) -> Unit = {},
        feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
        tuning: CutTuning = CutTuning.DEFAULT,
        live: TableauRowSource? = null,
    ): List<ModelCut> {
        val cutLimit = maxCuts ?: tuning.modelCutMaxCuts
        val maxWork = workLimit ?: tuning.modelCutWorkLimit
        if (cutLimit <= 0 || exactModel.n == 0 || exactModel.m == 0 || stop()) return emptyList()
        val integralityTol = lpIntegralityTolerance(feasibilityTolerance)
        val efficacyFloor = minCutEfficacy(feasibilityTolerance, tuning.minCutEfficacy)
        var spent = 0L
        fun charge(amount: Long): Boolean {
            spent += amount
            onWork(amount)
            return spent < maxWork && !stop()
        }

        val candidates = ArrayList<ModelCut>()

        // 1. Tableau Gomory + MIR cuts (pure-integer exact path, falling back to generalized mixed-integer GMI).
        if (lpModel != null && basis != null && charge(1L)) {
            val tableauStop = ExecutionControl { stop() || spent >= maxWork }
            val tableauCharge: (Long) -> Unit = { w ->
                spent += w
                onWork(w)
            }
            val tableau = integerTableauCuts(
                model = lpModel,
                basis = basis,
                primal = primal,
                request = TableauCutRequest(
                    gomoryCuts = maxOf(4, cutLimit / 2),
                    mirCuts = maxOf(4, cutLimit / 2),
                    cancellation = tableauStop,
                    charge = tableauCharge,
                ),
                feasibilityTolerance = feasibilityTolerance,
                live = live,
            )
            var tableauAdded = 0
            for (cut in tableau.gomory + tableau.mir) {
                toModelCut(cut, primal, globalBoundsOnly, efficacyFloor)?.let {
                    candidates.add(it)
                    tableauAdded++
                }
            }
            if (tableauAdded == 0 && !tableauStop()) {
                val mixed = mixedIntegerTableauCuts(
                    model = lpModel,
                    basis = basis,
                    primal = primal,
                    maxCuts = maxOf(4, cutLimit),
                    numericalMode = numericalMode,
                    globalBoundsOnly = globalBoundsOnly,
                    feasibilityTolerance = feasibilityTolerance,
                    minEfficacy = efficacyFloor,
                    maxExactBits = tuning.modelCutMaxExactBits,
                    cancellation = tableauStop,
                    charge = tableauCharge,
                    live = live,
                )
                candidates.addAll(mixed.cuts)
            }
        }

        // Extract active/tight rows once and share them across single-row MIR, flow-cover, and pair aggregation.
        val rows = if (charge(1L)) {
            extractRows(exactModel, primal, numericalMode, integralityTol, tuning, ::charge)
        } else {
            emptyList()
        }

        if (rows.isNotEmpty()) {
            // 2. Single-row MIR cuts (handles both pure-integer and mixed-integer models).
            if (candidates.size < tuning.modelCutMaxCandidates && charge(1L)) {
                separateRowMir(
                    exactModel, rows, primal, numericalMode, globalBoundsOnly, candidates,
                    integralityTol = integralityTol, efficacyFloor = efficacyFloor,
                    tuning = tuning, charge = ::charge,
                )
            }

            // 3. Generalized continuous/integer fixed-charge flow-cover cuts.
            if (candidates.size < tuning.modelCutMaxCandidates && charge(1L)) {
                val covers = if (numericalMode) {
                    NumericalFlowCovers(exactModel, primal)
                } else {
                    ExactFlowCovers(exactModel, primal, tuning.modelCutMaxExactBits)
                }
                covers.separate(rows, globalBoundsOnly, candidates, efficacyFloor, tuning, ::charge)
            }

            // 4. Tight shared-variable pair aggregations (weighted c-MIR + {0, 1/2}-CG).
            if (candidates.size < tuning.modelCutMaxCandidates && charge(1L)) {
                separateAggregatedPairs(
                    exactModel, rows, primal, numericalMode, globalBoundsOnly, candidates,
                    integralityTol = integralityTol, efficacyFloor = efficacyFloor,
                    tuning = tuning, charge = ::charge,
                )
            }
        }

        if (candidates.isEmpty()) return emptyList()
        candidates.sortByDescending { it.efficacy }
        return selectNonparallelCuts(candidates, cutLimit, tuning.modelCutMaxCosine, cosine = ::cutCosine)
    }

    private fun toModelCut(
        cut: Cut,
        primal: DoubleArray,
        global: Boolean,
        efficacyFloor: Double,
    ): ModelCut? {
        val terms = cut.terms
        val size = terms.size
        if (size == 0) return null
        val flip = cut.rel == Relation.GE
        val cols = IntArray(size) { terms.columnAt(it) }
        val coeffs = DoubleArray(size) { idx ->
            val v = terms.coefficientAt(idx).toDouble()
            if (flip) -v else v
        }
        val rhs = if (flip) -cut.rhs.toDouble() else cut.rhs.toDouble()
        var lhs = 0.0
        var normSq = 0.0
        for (i in 0 until size) {
            val c = coeffs[i]
            val col = cols[i]
            if (col in primal.indices) lhs += c * primal[col]
            normSq += c * c
        }
        val efficacy = cutEfficacy(lhs, rhs, normSq, efficacyFloor) ?: return null
        val exactCoeffs = List(size) { idx ->
            val v = terms.coefficientAt(idx)
            BigFraction.ofLong(if (flip) -v else v)
        }
        val exactRhs = BigFraction.ofLong(if (flip) -cut.rhs else cut.rhs)
        return ModelCut(
            columns = cols,
            coefficients = coeffs,
            rhs = rhs,
            efficacy = efficacy,
            global = global && cut.global,
            integerCut = cut,
            exactCoefficients = exactCoeffs,
            exactRhs = exactRhs,
        )
    }

    private class RowData(
        val rowIndex: Int,
        val cols: IntArray,
        val coeffs: DoubleArray,
        val rhs: Double,
        val rhsDown: Double,
        val slack: Double,
        val exactCoeffs: List<BigFraction>?,
        val exactRhs: BigFraction?,
        val exactIntCoeffs: LongArray?,
        val exactIntRhs: Long?,
        val global: Boolean,
        val pureInteger: Boolean,
        val hasFracInt: Boolean,
    )

    @Suppress("LongParameterList", "CyclomaticComplexMethod")
    private fun extractRows(
        model: ExactLpModel,
        primal: DoubleArray,
        numericalMode: Boolean,
        integralityTol: Double,
        tuning: CutTuning,
        charge: (Long) -> Boolean,
    ): List<RowData> {
        val m = model.m
        val n = model.n
        val rowCols = Array(m) { IntArrayList() }
        val rowVals = Array(m) { ArrayList<Double>() }
        val rowExactVals = if (!numericalMode) Array(m) { ArrayList<BigFraction>() } else null
        val rowInvalid = BooleanArray(m)
        for (col in 0 until n) {
            val entries = model.columnEntries(col)
            if (!charge(1L + entries.size)) return emptyList()
            val hasOrigin = !model.column(col).origin.value.isZero
            for (e in entries) {
                if (hasOrigin) {
                    rowInvalid[e.row] = true
                    continue
                }
                if (e.number.value.isZero) continue
                val a = e.number.approximation
                if (a == 0.0 || !a.isFinite()) {
                    rowInvalid[e.row] = true
                    continue
                }
                rowCols[e.row].add(col)
                rowVals[e.row].add(a)
                rowExactVals?.get(e.row)?.add(e.number.value)
            }
        }
        val all = ArrayList<RowData>()
        for (r in 0 until m) {
            if (!charge(1L)) break
            if (rowInvalid[r]) continue
            val cols = rowCols[r]
            if (cols.size < 2 || cols.size > tuning.modelCutMaxRowWidth) continue
            val rhsExact = model.rhs(r).value
            val rhsVal = model.rhs(r).approximation
            if (!rhsVal.isFinite()) continue
            val slack = model.column(n + r).bounds
            val slackLoExact = slack.lower?.number?.value
            val slackHiExact = slack.upper?.number?.value
            val slackLo = slack.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY
            val slackHi = slack.upper?.number?.approximation ?: Double.POSITIVE_INFINITY
            if (slack.lower?.strict == true || slack.upper?.strict == true) continue
            val colArr = cols.toIntArray()
            val valArr = DoubleArray(colArr.size) { rowVals[r][it] }
            val exactArr = rowExactVals?.get(r)
            var hasFracInt = false
            var pureInt = true
            var activity = 0.0
            for (idx in colArr.indices) {
                val col = colArr[idx]
                val v = if (col in primal.indices) primal[col] else 0.0
                activity += valArr[idx] * v
                if (model.column(col).integral) {
                    val f = v - floor(v)
                    if (f > integralityTol && f < 1.0 - integralityTol) hasFracInt = true
                } else {
                    pureInt = false
                }
            }
            // Keep 2-term rows even without a fractional integer (e.g. VUB rows y - u*x <= 0 for flow covers),
            // and keep all wider rows that contain a fractional integer or continuous flow variable.
            if (!hasFracInt && colArr.size > 2 && pureInt) continue
            val rowGlobal = model.row(r).global
            val intCoeffsPos = if (pureInt) {
                extractExactIntCoeffs(valArr, exactArr, numericalMode, negate = false, tuning.modelCutMaxIntCoeff)
            } else null
            // Row is A_r x + s_r = b_r, with slackLo <= s_r <= slackHi:
            // s_r >= slackLo  =>  A_r x <= b_r - slackLo
            if (slackLo.isFinite() && slackLoExact != null) {
                val leRaw = rhsVal - slackLo
                val leExactZeroOp = slackLo == 0.0 || rhsVal == 0.0
                val leRhs = if (leExactZeroOp) leRaw else leRaw.nextUp()
                val leRhsDown = if (leExactZeroOp) leRaw else leRaw.nextDown()
                val leExact = if (!numericalMode) rhsExact - slackLoExact else null
                val leIntRhs = if (intCoeffsPos != null) {
                    exactIntDiff(rhsVal, slackLo, rhsExact, slackLoExact, numericalMode, tuning.modelCutMaxIntRhs)
                } else null
                if (leRhs.isFinite() && leRhsDown.isFinite()) {
                    all.add(
                        RowData(
                            r, colArr, valArr, leRhs, leRhsDown, (leRaw - activity).coerceAtLeast(0.0),
                            exactArr, leExact, intCoeffsPos, leIntRhs,
                            rowGlobal, pureInt, hasFracInt,
                        ),
                    )
                }
            }
            // s_r <= slackHi  =>  -A_r x <= slackHi - b_r
            if (slackHi.isFinite() && slackHiExact != null) {
                val negVals = DoubleArray(valArr.size) { -valArr[it] }
                val geRaw = slackHi - rhsVal
                val geExactZeroOp = slackHi == 0.0 || rhsVal == 0.0
                val geRhs = if (geExactZeroOp) geRaw else geRaw.nextUp()
                val geRhsDown = if (geExactZeroOp) geRaw else geRaw.nextDown()
                val geExactCoeffs = exactArr?.map { it.negated() }
                val geExactRhs = if (!numericalMode) slackHiExact - rhsExact else null
                val intCoeffsNeg = if (pureInt) {
                    extractExactIntCoeffs(valArr, exactArr, numericalMode, negate = true, tuning.modelCutMaxIntCoeff)
                } else null
                val geIntRhs = if (intCoeffsNeg != null) {
                    exactIntDiff(slackHi, rhsVal, slackHiExact, rhsExact, numericalMode, tuning.modelCutMaxIntRhs)
                } else null
                if (geRhs.isFinite() && geRhsDown.isFinite()) {
                    all.add(
                        RowData(
                            r, colArr, negVals, geRhs, geRhsDown, (geRaw + activity).coerceAtLeast(0.0),
                            geExactCoeffs, geExactRhs, intCoeffsNeg, geIntRhs,
                            rowGlobal, pureInt, hasFracInt,
                        ),
                    )
                }
            }
        }
        // Prioritize tight/active rows first so bounded MIR/pair passes inspect binding rows rather than
        // loose rows appearing early in row order.
        all.sortBy { it.slack }
        return all
    }

    private fun extractExactIntCoeffs(
        vals: DoubleArray,
        exactVals: List<BigFraction>?,
        numericalMode: Boolean,
        negate: Boolean,
        maxIntCoeff: Long,
    ): LongArray? {
        val out = LongArray(vals.size)
        for (i in vals.indices) {
            val l = if (!numericalMode && exactVals != null) {
                exactIntLong(exactVals[i], maxIntCoeff) ?: return null
            } else {
                exactDoubleLong(vals[i], maxIntCoeff) ?: return null
            }
            out[i] = if (negate) -l else l
        }
        return out
    }

    @Suppress("LongParameterList")
    private fun exactIntDiff(
        a: Double,
        b: Double,
        aExact: BigFraction,
        bExact: BigFraction,
        numericalMode: Boolean,
        maxIntRhs: Long,
    ): Long? {
        if (!numericalMode) return exactIntLong(aExact - bExact, maxIntRhs)
        val al = exactDoubleLong(a, maxIntRhs) ?: return null
        val bl = exactDoubleLong(b, maxIntRhs) ?: return null
        val diff = try {
            subExact(al, bl)
        } catch (_: CheckedLongOverflowException) {
            return null
        }
        return diff.takeIf { it != Long.MIN_VALUE && abs(it) <= maxIntRhs }
    }

    private fun exactIntLong(value: BigFraction, limit: Long): Long? {
        val n = value.toLongExactOrNull() ?: return null
        return if (n != Long.MIN_VALUE && abs(n) <= limit) n else null
    }

    // Strict `< 2^63` excludes both `Double` saturation to `Long.MAX_VALUE` and `Long.MIN_VALUE`.
    private fun exactDoubleLong(value: Double, limit: Long): Long? {
        if (!value.isFinite() || value != floor(value) || abs(value) >= TWO_POW_63) return null
        val l = value.toLong()
        return if (abs(l) <= limit) l else null
    }

    // Standard c-MIR separation (Marchand & Wolsey, Oper. Res. 2001):
    // Given sum a_j x_j <= b, shift each variable to nonnegative z_j = x_j - l_j (or u_j - x_j)
    // choosing the bound closer to primal[j], divide by divisor d = |a_k| for fractional integer k
    // (or d = 1 when rhs is already fractional), and apply the MIR function.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList")
    private fun separateRowMir(
        model: ExactLpModel,
        allRows: List<RowData>,
        primal: DoubleArray,
        numericalMode: Boolean,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        integralityTol: Double,
        efficacyFloor: Double,
        tuning: CutTuning,
        charge: (Long) -> Boolean,
    ) {
        val rows = allRows.asSequence().filter { it.hasFracInt }.take(tuning.modelCutMaxMirRows).toList()
        if (rows.isEmpty()) return

        if (!numericalMode) {
            separateRowMirExact(
                model, rows, primal, globalBoundsOnly, out, integralityTol, efficacyFloor, tuning, charge,
            )
            return
        }

        val maxCandidates = tuning.modelCutMaxCandidates
        val maxDivisors = tuning.modelCutMaxDivisorsPerRow
        for (row in rows) {
            if (out.size >= maxCandidates || !charge(row.cols.size.toLong())) break
            separateSingleRowMirNumerical(
                model = model,
                cols = row.cols,
                coeffs = row.coeffs,
                rhs = row.rhs,
                rowGlobal = row.global,
                primal = primal,
                globalBoundsOnly = globalBoundsOnly,
                out = out,
                integralityTol = integralityTol,
                efficacyFloor = efficacyFloor,
                maxDivisors = maxDivisors,
                tuning = tuning,
                charge = charge,
            )
        }
    }

    // Shift of each column to `z >= 0` from the finite bound nearer the point: `z = x − seat`, or `z = seat − x` on
    // the upper side, with `z` in `[0, span]`.
    private class NumericalShift(val upper: BooleanArray, val seat: DoubleArray, val span: DoubleArray) {
        fun coefficient(index: Int, a: Double): Double = if (upper[index]) -a else a

        fun rhs(rhs: Double, index: Int, a: Double): Double =
            if (seat[index] != 0.0) minusProductUp(rhs, a, seat[index]) else rhs
    }

    // Null when a column has a strict bound, no finite bound or an empty range.
    private fun shiftToNearestBounds(model: ExactLpModel, cols: IntArray, primal: DoubleArray): NumericalShift? {
        val shift = NumericalShift(BooleanArray(cols.size), DoubleArray(cols.size), DoubleArray(cols.size))
        for (i in cols.indices) {
            val spec = model.column(cols[i])
            val cb = spec.bounds
            if (cb.lower?.strict == true || cb.upper?.strict == true) return null
            val rawLo = cb.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY
            val rawHi = cb.upper?.number?.approximation ?: Double.POSITIVE_INFINITY
            val lo = if (spec.integral && rawLo.isFinite()) ceil(rawLo) else rawLo
            val hi = if (spec.integral && rawHi.isFinite()) floor(rawHi) else rawHi
            if (lo.isFinite() && hi.isFinite() && lo > hi) return null
            val x = if (cols[i] in primal.indices) primal[cols[i]] else 0.0
            shift.upper[i] = when {
                lo.isFinite() && hi.isFinite() -> abs(hi - x) < abs(x - lo)
                hi.isFinite() -> true
                lo.isFinite() -> false
                else -> return null
            }
            shift.seat[i] = if (shift.upper[i]) hi else lo
            shift.span[i] = if (lo.isFinite() && hi.isFinite()) (hi - lo).nextUp() else Double.POSITIVE_INFINITY
        }
        return shift
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList")
    private fun separateSingleRowMirNumerical(
        model: ExactLpModel,
        cols: IntArray,
        coeffs: DoubleArray,
        rhs: Double,
        rowGlobal: Boolean,
        primal: DoubleArray,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        integralityTol: Double,
        efficacyFloor: Double,
        maxDivisors: Int,
        tuning: CutTuning,
        charge: (Long) -> Boolean,
    ) {
        val k = cols.size
        if (k < 1) return
        val maxCandidates = tuning.modelCutMaxCandidates
        val maxIntRhsD = tuning.modelCutMaxIntRhs.toDouble()
        val minFrac = tuning.modelCutMinFractionalPart

        val shift = shiftToNearestBounds(model, cols, primal) ?: return
        val shiftedCoeff = DoubleArray(k) { shift.coefficient(it, coeffs[it]) }
        var shiftedRhs = rhs
        for (i in 0 until k) shiftedRhs = shift.rhs(shiftedRhs, i, coeffs[i])
        if (!shiftedRhs.isFinite()) return

        // Collect candidate divisors from fractional integer variables plus 1.0 when RHS is fractional.
        val divisors = ArrayList<Double>(maxDivisors + 1)
        for (pivot in 0 until k) {
            if (divisors.size >= maxDivisors) break
            val pCol = cols[pivot]
            if (!model.column(pCol).integral) continue
            val pv = if (pCol in primal.indices) primal[pCol] else 0.0
            val pf = pv - floor(pv)
            if (pf <= integralityTol || pf >= 1.0 - integralityTol) continue
            val d = abs(shiftedCoeff[pivot])
            if (d.isFinite() && d > MODEL_CUT_MIN_DIVISOR && divisors.none { it == d }) {
                divisors.add(d)
            }
        }
        val rhsFrac = shiftedRhs - floor(shiftedRhs)
        if (rhsFrac > minFrac && rhsFrac < 1.0 - minFrac && divisors.none { it == 1.0 }) {
            divisors.add(1.0)
        }

        for (d in divisors) {
            if (out.size >= maxCandidates || !charge(k.toLong())) break
            val scaledRhs = if (d == 1.0) shiftedRhs else (shiftedRhs / d).nextUp()
            val rounding = NumericalRounding.of(scaledRhs, maxIntRhsD, minFrac) ?: continue
            val cut = NumericalCutRow(rounding.rhs, primal, k)
            val carried = (0 until k).all { i ->
                val rawA = shiftedCoeff[i]
                val scaled = when {
                    d == 1.0 -> rawA
                    rawA == d -> 1.0
                    rawA == -d -> -1.0
                    else -> (rawA / d).nextDown()
                }
                val alpha = rounding.round(scaled, model.column(cols[i]).integral)
                scaled.isFinite() && cut.addShifted(cols[i], alpha, shift.upper[i], shift.seat[i], shift.span[i])
            }
            if (carried) cut.finish(efficacyFloor, globalBoundsOnly && rowGlobal)?.let(out::add)
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList")
    private fun separateRowMirExact(
        model: ExactLpModel,
        rows: List<RowData>,
        primal: DoubleArray,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        integralityTol: Double,
        efficacyFloor: Double,
        tuning: CutTuning,
        charge: (Long) -> Boolean,
    ) {
        val maxCandidates = tuning.modelCutMaxCandidates
        val maxDivisors = tuning.modelCutMaxDivisorsPerRow
        val maxExactBits = tuning.modelCutMaxExactBits
        for (row in rows) {
            if (out.size >= maxCandidates || !charge(row.cols.size.toLong())) break
            val exactCoeffs = row.exactCoeffs ?: continue
            val exactRhs = row.exactRhs ?: continue
            val k = row.cols.size
            val shiftUpper = BooleanArray(k)
            val boundVal = Array(k) { BigFraction.ZERO }
            val shiftedCoeff = Array(k) { BigFraction.ZERO }
            var shiftedRhs = exactRhs
            var validShift = true
            for (i in 0 until k) {
                val col = row.cols[i]
                val colSpec = model.column(col)
                val cb = colSpec.bounds
                if (cb.lower?.strict == true || cb.upper?.strict == true) {
                    validShift = false
                    break
                }
                val loExact = colSpec.inwardLower()
                val hiExact = colSpec.inwardUpper()
                if (loExact != null && hiExact != null && loExact > hiExact) {
                    validShift = false
                    break
                }
                val xVal = if (col in primal.indices) primal[col] else 0.0
                val useUpper = when {
                    loExact != null && hiExact != null ->
                        abs(hiExact.toDouble() - xVal) < abs(xVal - loExact.toDouble())
                    hiExact != null -> true
                    loExact != null -> false
                    else -> {
                        validShift = false
                        break
                    }
                }
                val bnd = if (useUpper) checkNotNull(hiExact) else checkNotNull(loExact)
                if (!withinBitBudget(bnd, maxExactBits)) {
                    validShift = false
                    break
                }
                shiftUpper[i] = useUpper
                boundVal[i] = bnd
                val a = exactCoeffs[i]
                shiftedCoeff[i] = if (useUpper) a.negated() else a
                shiftedRhs = shiftedRhs - a * bnd
                if (!withinBitBudget(shiftedRhs, maxExactBits)) {
                    validShift = false
                    break
                }
            }
            if (!validShift) continue

            var divisorsTried = 0
            for (pivot in 0 until k) {
                if (divisorsTried >= maxDivisors || out.size >= maxCandidates) break
                val pCol = row.cols[pivot]
                if (!model.column(pCol).integral) continue
                val pv = if (pCol in primal.indices) primal[pCol] else 0.0
                val pf = pv - floor(pv)
                if (pf <= integralityTol || pf >= 1.0 - integralityTol) continue
                val rawD = shiftedCoeff[pivot]
                val d = if (rawD.signum() < 0) rawD.negated() else rawD
                if (d.isZero || !withinBitBudget(d, maxExactBits)) continue
                divisorsTried++
                if (!charge(k.toLong())) break

                val dInv = d.reciprocal()
                val rounding = ExactRounding.of(shiftedRhs * dInv, maxExactBits) ?: continue
                val cut = ExactCutRow(rounding.rhs, primal, maxExactBits)
                val carried = (0 until k).all { i ->
                    val alpha = rounding.round(shiftedCoeff[i] * dInv, model.column(row.cols[i]).integral)
                    alpha != null && cut.addShifted(row.cols[i], alpha, shiftUpper[i], boundVal[i])
                }
                if (!carried) continue
                cut.finish(efficacyFloor, globalBoundsOnly && row.global)?.let(out::add)
            }
        }
    }

    private fun withinBitBudget(value: BigFraction, maxExactBits: Int): Boolean = value.maxBitLength() <= maxExactBits

    // Flow covers directly on model rows, with fractional capacities, continuous flows, general positive
    // coefficients and outflows, in the arithmetic of the solve.
    private abstract class ModelFlowCovers<N>(
        private val model: ExactLpModel,
        private val arithmetic: FlowCoverArithmetic<N>,
        val primal: DoubleArray,
        numericalMode: Boolean,
    ) {
        private val isBinary = BooleanArray(model.n) { isBinaryCol(model, it, numericalMode) }
        private val isNonNeg = BooleanArray(model.n) { isNonNegativeCol(model, it, numericalMode) }

        abstract fun coefficient(row: RowData, index: Int): N
        abstract fun hasNegativeRhs(row: RowData): Boolean

        // Reads `a·y − u·x <= 0` or `a·y + u·x <= u` as the bound its indicator puts on the flow; `upper` is the
        // flow's own bound.
        abstract fun variableBound(
            row: RowData,
            flow: Int,
            indicator: Int,
            upper: ExactLpNumber?,
        ): VariableUpperBound<N>?

        abstract fun cut(row: RowData, cover: FlowCover<N>, efficacyFloor: Double, globalBoundsOnly: Boolean): ModelCut?

        @Suppress("LongParameterList")
        fun separate(
            rows: List<RowData>,
            globalBoundsOnly: Boolean,
            out: MutableList<ModelCut>,
            efficacyFloor: Double,
            tuning: CutTuning,
            charge: (Long) -> Boolean,
        ) {
            val bounds = HashMap<Int, VariableUpperBound<N>>()
            for (row in rows) {
                if (row.cols.size != 2) continue
                if (!charge(2L)) return
                recordVariableBound(row, 0, 1, bounds)
                recordVariableBound(row, 1, 0, bounds)
            }
            if (bounds.isEmpty()) return

            // Capacity rows, tightest first.
            val limit = minOf(rows.size, tuning.modelCutMaxMirRows)
            for (index in 0 until limit) {
                if (out.size >= tuning.modelCutMaxCandidates || !charge(2L)) break
                val row = rows[index]
                if (row.cols.size < 2 || hasNegativeRhs(row)) continue
                val cover = coverOf(row, bounds) ?: continue
                cut(row, cover, efficacyFloor, globalBoundsOnly)?.let(out::add)
            }
        }

        private fun recordVariableBound(
            row: RowData,
            flow: Int,
            indicator: Int,
            bounds: MutableMap<Int, VariableUpperBound<N>>,
        ) {
            val flowCol = row.cols[flow]
            if (!isBinary[row.cols[indicator]] || !isNonNeg[flowCol]) return
            val upper = model.column(flowCol).bounds.upper?.number
            val bound = variableBound(row, flow, indicator, upper) ?: return
            bounds.keepTightest(flowCol, bound, arithmetic)
        }

        private fun coverOf(row: RowData, bounds: Map<Int, VariableUpperBound<N>>): FlowCover<N>? {
            val cover = FlowCover(arithmetic) { if (it in primal.indices) primal[it] else 0.0 }
            for (i in row.cols.indices) {
                val col = row.cols[i]
                if (!isNonNeg[col] || !cover.add(col, coefficient(row, i), isBinary[col], bounds[col])) return null
            }
            return cover.takeIf { it.usesVariableBound }
        }
    }

    private class NumericalFlowCovers(model: ExactLpModel, primal: DoubleArray) :
        ModelFlowCovers<Double>(model, NumericalFlowArithmetic, primal, numericalMode = true) {
        override fun coefficient(row: RowData, index: Int): Double = row.coeffs[index]
        override fun hasNegativeRhs(row: RowData): Boolean = row.rhs < 0.0

        override fun variableBound(
            row: RowData,
            flow: Int,
            indicator: Int,
            upper: ExactLpNumber?,
        ): VariableUpperBound<Double>? {
            val a = row.coeffs[flow]
            val c = row.coeffs[indicator]
            if (a <= MODEL_CUT_MIN_DIVISOR) return null
            val complemented = when {
                c < -MODEL_CUT_MIN_DIVISOR && row.rhs <= 0.0 -> false
                c > MODEL_CUT_MIN_DIVISOR && row.rhs >= 0.0 && row.rhs <= c -> true
                else -> return null
            }
            var cap = (abs(c) / a).nextUp()
            if (!cap.isFinite() || cap <= 0.0 || cap > MODEL_CUT_MAX_COEFF) return null
            val hi = upper?.approximation ?: Double.POSITIVE_INFINITY
            if (hi.isFinite() && hi > 0.0 && hi < cap) cap = hi
            return VariableUpperBound(row.cols[indicator], cap, complemented, row.global)
        }

        override fun cut(
            row: RowData,
            cover: FlowCover<Double>,
            efficacyFloor: Double,
            globalBoundsOnly: Boolean,
        ): ModelCut? {
            val terms = MutableIntDoubleMap()
            val result = cover.separate(row.rhsDown, row.rhs) { col, value ->
                terms.put(col, (terms.getOrDefault(col, 0.0) + value).nextDown())
            } ?: return null
            val cut = NumericalCutRow(result.rhs, primal, terms.size)
            terms.forEach { col, value -> if (!cut.addShifted(col, value)) return null }
            return cut.finish(efficacyFloor, globalBoundsOnly && row.global && result.global)
        }
    }

    private class ExactFlowCovers(model: ExactLpModel, primal: DoubleArray, private val maxExactBits: Int) :
        ModelFlowCovers<BigFraction>(model, ExactFlowArithmetic(maxExactBits), primal, numericalMode = false) {
        override fun coefficient(row: RowData, index: Int): BigFraction = checkNotNull(row.exactCoeffs)[index]
        override fun hasNegativeRhs(row: RowData): Boolean = checkNotNull(row.exactRhs).signum() < 0

        override fun variableBound(
            row: RowData,
            flow: Int,
            indicator: Int,
            upper: ExactLpNumber?,
        ): VariableUpperBound<BigFraction>? {
            val a = coefficient(row, flow)
            val c = coefficient(row, indicator)
            val rhs = checkNotNull(row.exactRhs)
            if (a.signum() <= 0) return null
            val complemented = when {
                c.signum() < 0 && rhs.isZero -> false
                c.signum() > 0 && rhs == c -> true
                else -> return null
            }
            var cap = (if (complemented) c else c.negated()) * a.reciprocal()
            if (!withinBitBudget(cap, maxExactBits)) return null
            val hi = upper?.value
            if (hi != null && hi.signum() > 0 && hi < cap && withinBitBudget(hi, maxExactBits)) cap = hi
            val rounded = cap.toDouble()
            if (!rounded.isFinite() || rounded <= 0.0) return null
            return VariableUpperBound(row.cols[indicator], cap, complemented, row.global)
        }

        override fun cut(
            row: RowData,
            cover: FlowCover<BigFraction>,
            efficacyFloor: Double,
            globalBoundsOnly: Boolean,
        ): ModelCut? {
            val rhs = checkNotNull(row.exactRhs)
            val terms = HashMap<Int, BigFraction>()
            val result = cover.separate(rhs, rhs) { col, value ->
                terms[col] = (terms[col] ?: BigFraction.ZERO) + value
            } ?: return null
            val cut = ExactCutRow(result.rhs, primal, maxExactBits)
            for ((col, value) in terms) if (!cut.addShifted(col, value)) return null
            return cut.finish(efficacyFloor, globalBoundsOnly && row.global && result.global)
        }
    }

    private fun isBinaryCol(model: ExactLpModel, col: Int, numericalMode: Boolean): Boolean {
        val spec = model.column(col)
        if (!spec.integral) return false
        val cb = spec.bounds
        if (cb.lower == null || cb.upper == null || cb.lower.strict || cb.upper.strict) return false
        return if (numericalMode) {
            cb.lower.number.approximation == 0.0 && cb.upper.number.approximation == 1.0
        } else {
            cb.lower.number.value.isZero && cb.upper.number.value == BigFraction.ONE
        }
    }

    private fun isNonNegativeCol(model: ExactLpModel, col: Int, numericalMode: Boolean): Boolean {
        val lo = model.column(col).bounds.lower ?: return false
        if (lo.strict) return false
        return if (numericalMode) lo.number.approximation >= 0.0 else lo.number.value.signum() >= 0
    }

    // Shared-variable pair aggregations over the tightest rows:
    // - Weighted 2-row c-MIR eliminating a shared active continuous variable with opposite signs
    //   (Marchand & Wolsey, 2001).
    // - `{0, 1/2}`-Chvátal-Gomory cuts on pure-integer pairs sharing a variable.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
    private fun separateAggregatedPairs(
        model: ExactLpModel,
        allRows: List<RowData>,
        primal: DoubleArray,
        numericalMode: Boolean,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        integralityTol: Double,
        efficacyFloor: Double,
        tuning: CutTuning,
        charge: (Long) -> Boolean,
    ) {
        val maxCandidates = tuning.modelCutMaxCandidates
        val rows = allRows.take(tuning.modelCutMaxPairRows)
        if (rows.size < 2) return

        // Index rows by column so we only evaluate pairs that actually share a variable.
        val rowsByCol = MutableIntObjectMap<IntArrayList>()
        for (i in rows.indices) {
            val cols = rows[i].cols
            for (col in cols) {
                rowsByCol.getOrPut(col) { IntArrayList(2) }.add(i)
            }
        }

        val seenPairs = LongHashSet()
        val maxIntCoeff = tuning.modelCutMaxIntCoeff
        val maxIntRhs = tuning.modelCutMaxIntRhs
        val aggLong = MutableIntLongMap()
        val maxExactBits = tuning.modelCutMaxExactBits

        rowsByCol.forEach { sharedCol, list ->
            if (out.size >= maxCandidates || list.size < 2) return@forEach
            val isCont = !model.column(sharedCol).integral
            // Cap hub columns to prevent quadratic explosion on dense linking columns.
            val cap = minOf(list.size, tuning.modelCutMaxColPairDegree)
            for (a in 0 until cap) {
                if (out.size >= maxCandidates) break
                val i = list[a]
                val r1 = rows[i]
                for (b in a + 1 until cap) {
                    if (out.size >= maxCandidates || !charge(1L)) break
                    val j = list[b]
                    val r2 = rows[j]
                    if (r1.rowIndex == r2.rowIndex) continue
                    val loIdx = minOf(i, j)
                    val hiIdx = maxOf(i, j)
                    val pairKey = (loIdx.toLong() shl 32) or (hiIdx.toLong() and 0xFFFF_FFFFL)
                    if (!seenPairs.add(pairKey)) continue

                    if (isCont && (r1.hasFracInt || r2.hasFracInt)) {
                        tryWeightedContinuousElimMir(
                            model, r1, r2, sharedCol, primal, numericalMode, globalBoundsOnly,
                            out, integralityTol, efficacyFloor, maxExactBits, tuning, charge,
                        )
                    } else if (r1.pureInteger && r2.pureInteger && r1.hasFracInt && r2.hasFracInt) {
                        tryZeroHalfPair(
                            model, r1, r2, primal, numericalMode, globalBoundsOnly,
                            out, efficacyFloor, maxIntCoeff, maxIntRhs, aggLong,
                        )
                    }
                }
            }
        }
    }

    // Aggregate `r1 + λ * r2` with `λ = |a1(sharedCol)| / |a2(sharedCol)| > 0` when `a1` and `a2`
    // have opposite signs on continuous `sharedCol`, then run single-row c-MIR on the result.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList")
    private fun tryWeightedContinuousElimMir(
        model: ExactLpModel,
        r1: RowData,
        r2: RowData,
        sharedCol: Int,
        primal: DoubleArray,
        numericalMode: Boolean,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        integralityTol: Double,
        efficacyFloor: Double,
        maxExactBits: Int,
        tuning: CutTuning,
        charge: (Long) -> Boolean,
    ) {
        val idx1 = r1.cols.indexOf(sharedCol)
        val idx2 = r2.cols.indexOf(sharedCol)
        if (idx1 < 0 || idx2 < 0) return
        val a1 = r1.coeffs[idx1]
        val a2 = r2.coeffs[idx2]
        if ((a1 > 0.0 && a2 > 0.0) || (a1 < 0.0 && a2 < 0.0)) return
        if (abs(a1) <= MODEL_CUT_MIN_DIVISOR || abs(a2) <= MODEL_CUT_MIN_DIVISOR) return

        if (numericalMode) {
            var lambda = abs(a1 / a2)
            if (!lambda.isFinite() || lambda < MODEL_CUT_MIN_AGG_MULTIPLIER || lambda > MODEL_CUT_MAX_AGG_MULTIPLIER) {
                return
            }
            // Combine in nonnegative z-space so directed binary64 rounding stays provably sound.
            val unionCols = IntArrayList(r1.cols.size + r2.cols.size)
            val seen = HashSet<Int>((r1.cols.size + r2.cols.size) * 2)
            for (c in r1.cols) if (seen.add(c)) unionCols.add(c)
            for (c in r2.cols) if (seen.add(c)) unionCols.add(c)
            if (unionCols.size > tuning.modelCutMaxRowWidth) return

            val k = unionCols.size
            val colToPos = HashMap<Int, Int>(k * 2)
            val cols = IntArray(k) { unionCols[it] }
            for (p in 0 until k) colToPos[cols[p]] = p
            val shift = shiftToNearestBounds(model, cols, primal) ?: return

            // Nudge `lambda` by a few ULPs in the safe direction so the directed lower enclosure of
            // `a1Z + lambda * a2Z` on `sharedCol` lands >= 0 and drops cleanly even when `sharedCol` is open-sided.
            val sharedPos = checkNotNull(colToPos[sharedCol])
            val a1Z = shift.coefficient(sharedPos, a1)
            val a2Z = shift.coefficient(sharedPos, a2)
            var nudges = 0
            while (
                (a1Z + (lambda * a2Z).nextDown()).nextDown() < 0.0 &&
                nudges < MODEL_CUT_AGG_MULTIPLIER_MAX_ULP_NUDGES
            ) {
                lambda = if (a2Z > 0.0) lambda.nextUp() else lambda.nextDown()
                nudges++
            }
            if (!lambda.isFinite() || lambda < MODEL_CUT_MIN_AGG_MULTIPLIER || lambda > MODEL_CUT_MAX_AGG_MULTIPLIER) {
                return
            }

            // Shift r1 and r2 to z >= 0, then form zCoeff[p] = (a1Z + lambda * a2Z).nextDown().
            val zCoeff = DoubleArray(k)
            var zRhs1 = r1.rhs
            for (t in r1.cols.indices) {
                val p = checkNotNull(colToPos[r1.cols[t]])
                zRhs1 = shift.rhs(zRhs1, p, r1.coeffs[t])
                zCoeff[p] = shift.coefficient(p, r1.coeffs[t])
            }
            var zRhs2 = r2.rhs
            for (t in r2.cols.indices) {
                val p = checkNotNull(colToPos[r2.cols[t]])
                zRhs2 = shift.rhs(zRhs2, p, r2.coeffs[t])
                val termLo = (lambda * shift.coefficient(p, r2.coeffs[t])).nextDown()
                zCoeff[p] = if (zCoeff[p] == 0.0) termLo else (zCoeff[p] + termLo).nextDown()
            }
            val zRhs = (zRhs1 + (lambda * zRhs2).nextUp()).nextUp()
            if (!zRhs.isFinite()) return

            // Drop the cancelled continuous column only if its coefficient is nonnegative (weakening <=),
            // or relax a tiny negative residual via finite span; otherwise keep it in the aggregated row.
            val aggregated = NumericalCutRow(zRhs, primal, k)
            for (p in 0 until k) {
                if (!aggregated.addShifted(cols[p], zCoeff[p], shift.upper[p], shift.seat[p], shift.span[p])) return
            }
            if (aggregated.isEmpty) return
            separateSingleRowMirNumerical(
                model = model,
                cols = aggregated.columnArray(),
                coeffs = aggregated.coefficientArray(),
                rhs = aggregated.rhs,
                rowGlobal = r1.global && r2.global,
                primal = primal,
                globalBoundsOnly = globalBoundsOnly,
                out = out,
                integralityTol = integralityTol,
                efficacyFloor = efficacyFloor,
                maxDivisors = tuning.modelCutMaxAggDivisors,
                tuning = tuning,
                charge = charge,
            )
        } else {
            val ec1 = r1.exactCoeffs ?: return
            val er1 = r1.exactRhs ?: return
            val ec2 = r2.exactCoeffs ?: return
            val er2 = r2.exactRhs ?: return
            val ea1 = ec1[idx1]
            val ea2 = ec2[idx2]
            if (ea1.signum() * ea2.signum() >= 0) return
            val lambda = (ea1 * ea2.reciprocal()).negated()
            if (lambda.signum() <= 0 || !withinBitBudget(lambda, maxExactBits)) return
            val map = HashMap<Int, BigFraction>((r1.cols.size + r2.cols.size) * 2)
            for (t in r1.cols.indices) map[r1.cols[t]] = ec1[t]
            for (t in r2.cols.indices) {
                val col = r2.cols[t]
                val next = (map[col] ?: BigFraction.ZERO) + lambda * ec2[t]
                if (!withinBitBudget(next, maxExactBits)) return
                map[col] = next
            }
            val exactRhs = er1 + lambda * er2
            if (!withinBitBudget(exactRhs, maxExactBits)) return
            val aggCols = sortedNonzeroRowColumns(map, BigFraction::isZero)
            if (aggCols.isEmpty() || aggCols.size > tuning.modelCutMaxRowWidth) return
            val aggExact = aggCols.map(map::getValue)
            val aggVals = DoubleArray(aggCols.size) { aggExact[it].toDouble() }
            if (aggVals.any { !it.isFinite() }) return
            val rhsD = exactRhs.toDouble()
            if (!rhsD.isFinite()) return
            val synthetic = RowData(
                rowIndex = r1.rowIndex,
                cols = aggCols,
                coeffs = aggVals,
                rhs = rhsD,
                rhsDown = rhsD,
                slack = 0.0,
                exactCoeffs = aggExact,
                exactRhs = exactRhs,
                exactIntCoeffs = null,
                exactIntRhs = null,
                global = r1.global && r2.global,
                pureInteger = false,
                hasFracInt = true,
            )
            separateRowMirExact(
                model, listOf(synthetic), primal, globalBoundsOnly, out,
                integralityTol, efficacyFloor, tuning, charge,
            )
        }
    }

    @Suppress("LongParameterList")
    private fun tryZeroHalfPair(
        model: ExactLpModel,
        r1: RowData,
        r2: RowData,
        primal: DoubleArray,
        numericalMode: Boolean,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        efficacyFloor: Double,
        maxIntCoeff: Long,
        maxIntRhs: Long,
        agg: MutableIntLongMap,
    ) {
        val c1 = r1.exactIntCoeffs ?: return
        val b1 = r1.exactIntRhs ?: return
        val c2 = r2.exactIntCoeffs ?: return
        val b2 = r2.exactIntRhs ?: return
        val lo1 = extractIntLowers(model, r1.cols, numericalMode, maxIntCoeff) ?: return
        val lo2 = extractIntLowers(model, r2.cols, numericalMode, maxIntCoeff) ?: return
        agg.clear()
        var rhsY = try {
            addExact(b1, b2)
        } catch (_: CheckedLongOverflowException) {
            return
        }
        for (second in 0..1) {
            val cols = if (second == 0) r1.cols else r2.cols
            val row = if (second == 0) c1 else c2
            val lowers = if (second == 0) lo1 else lo2
            for (t in cols.indices) {
                val a = row[t]
                val next = try {
                    rhsY = subExact(rhsY, mulExact(a, lowers[t]))
                    addExact(agg.getOrDefault(cols[t], 0L), a)
                } catch (_: CheckedLongOverflowException) {
                    return
                }
                if (next == Long.MIN_VALUE || abs(next) > maxIntCoeff ||
                    rhsY == Long.MIN_VALUE || abs(rhsY) > maxIntRhs
                ) {
                    return
                }
                agg.put(cols[t], next)
            }
        }
        if ((rhsY and 1L) == 0L) return
        val floorRhsY = floorDiv2(rhsY)
        val cols = IntArrayList()
        val coeffs = ArrayList<Long>()
        var rhsX = floorRhsY
        var lhs = 0.0
        var normSq = 0.0
        var overflow = false
        agg.forEach { col, sum ->
            if (overflow) return@forEach
            val cHalf = floorDiv2(sum)
            if (cHalf != 0L) {
                val lo = exactColumnLowerLong(model, col, numericalMode, maxIntCoeff)
                if (lo == null) {
                    overflow = true
                    return@forEach
                }
                val nextRhs = try {
                    addExact(rhsX, mulExact(cHalf, lo))
                } catch (_: CheckedLongOverflowException) {
                    overflow = true
                    return@forEach
                }
                if (nextRhs == Long.MIN_VALUE || abs(nextRhs) > maxIntRhs) {
                    overflow = true
                    return@forEach
                }
                rhsX = nextRhs
                cols.add(col)
                coeffs.add(cHalf)
                val cd = cHalf.toDouble()
                if (col in primal.indices) lhs += cd * primal[col]
                normSq += cd * cd
            }
        }
        if (overflow || cols.isEmpty()) return
        val rhsD = rhsX.toDouble()
        val efficacy = cutEfficacy(lhs, rhsD, normSq, efficacyFloor) ?: return

        val colArr = cols.toIntArray()
        val order = argsortBy(colArr.size) { a, b -> colArr[a].compareTo(colArr[b]) }
        val sortedCols = IntArray(colArr.size) { colArr[order[it]] }
        val longCoeffs = LongArray(colArr.size) { coeffs[order[it]] }
        val sortedCoeffs = DoubleArray(colArr.size) { longCoeffs[it].toDouble() }
        val isGlobal = globalBoundsOnly && r1.global && r2.global
        val cut = Cut(
            SparseLongRow.takeSorted(sortedCols, longCoeffs),
            Relation.LE,
            rhsX,
            global = isGlobal,
            family = CutFamily.SOURCE_ZERO_HALF,
        )
        out.add(
            ModelCut(
                columns = sortedCols,
                coefficients = sortedCoeffs,
                rhs = rhsD,
                efficacy = efficacy,
                global = isGlobal,
                integerCut = cut,
                exactCoefficients = List(sortedCols.size) { BigFraction.ofLong(longCoeffs[it]) },
                exactRhs = BigFraction.ofLong(rhsX),
            ),
        )
    }

    private fun extractIntLowers(
        model: ExactLpModel,
        cols: IntArray,
        numericalMode: Boolean,
        maxIntCoeff: Long,
    ): LongArray? {
        val out = LongArray(cols.size)
        for (i in cols.indices) {
            out[i] = exactColumnLowerLong(model, cols[i], numericalMode, maxIntCoeff) ?: return null
        }
        return out
    }

    private fun exactColumnLowerLong(
        model: ExactLpModel,
        col: Int,
        numericalMode: Boolean,
        maxIntCoeff: Long,
    ): Long? {
        val lower = model.column(col).bounds.lower ?: return null
        if (lower.strict) return null
        return if (!numericalMode) {
            val ceiled = lower.number.value.ceilLongOrNull() ?: return null
            if (ceiled != Long.MIN_VALUE && abs(ceiled) <= maxIntCoeff) ceiled else null
        } else {
            val d = lower.number.approximation
            if (!d.isFinite()) return null
            exactDoubleLong(ceil(d), maxIntCoeff)
        }
    }

    private fun floorDiv2(value: Long): Long = value shr 1

    private fun cutCosine(a: ModelCut, b: ModelCut): Double {
        var i = 0
        var j = 0
        var dot = 0.0
        var normA = 0.0
        var normB = 0.0
        for (c in a.coefficients) normA += c * c
        for (c in b.coefficients) normB += c * c
        val denom = sqrt(normA) * sqrt(normB)
        if (denom <= 0.0) return 0.0
        while (i < a.columns.size && j < b.columns.size) {
            val ca = a.columns[i]
            val cb = b.columns[j]
            when {
                ca == cb -> {
                    dot += a.coefficients[i] * b.coefficients[j]
                    i++
                    j++
                }
                ca < cb -> i++
                else -> j++
            }
        }
        return abs(dot) / denom
    }
}

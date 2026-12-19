package com.eignex.klause.lp.cut

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.TableauCutRequest
import com.eignex.klause.lp.engine.integerTableauCuts
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round
import kotlin.math.sqrt

/**
 * One cut produced by [ModelCutSeparator] in the column coordinates of an [ExactLpModel] / [LpModel].
 * Every route (finite CP-LP, numerical MIP, and exact linear authority) separates through `lp/cut`
 * using this shared representation.
 */
internal class ModelCut(
    val family: CutFamily,
    val columns: IntArray,
    val coefficients: DoubleArray,
    val rhs: Double,
    val efficacy: Double,
    val global: Boolean,
    val integerCut: Cut? = null,
    val exactCoefficients: List<BigFraction>? = null,
    val exactRhs: BigFraction? = null,
    val sourceRows: IntArray = IntArray(0),
    val sourceWeights: List<BigFraction> = emptyList(),
) {
    fun toScopedRow(id: Long): LpScopedRow {
        val terms = ExactLpRowTerms.fromColumns(columns) { idx ->
            exactCoefficients?.get(idx)?.let(ExactLpNumber::of)
                ?: ExactLpNumber.ofIeee(coefficients[idx])
        }
        val bound = exactRhs?.let(ExactLpNumber::of) ?: ExactLpNumber.ofIeee(rhs)
        val slack = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false)
        return LpScopedRow(id, terms, bound, slack, ExactLpRow(global = global))
    }
}

/**
 * Unified model-level cut separator in `lp/cut` supporting both pure-integer and mixed-integer
 * [ExactLpModel]s under exact or numerical (float) mode:
 *
 * 1. Exact integer tableau Gomory + MIR cuts via [integerTableauCuts] when all columns are integer.
 * 2. Mixed-integer rounding (MIR) cuts over single active rows (Marchand & Wolsey, 2001) using
 *    directed binary64 enclosures in numerical mode (zero exact fallback) or exact rational rounding
 *    in exact mode.
 * 3. Bounded pairwise `{0, 1/2}`-Chvátal-Gomory aggregation cuts over integer rows sharing a
 *    fractional variable.
 * 4. Efficacy ranking and orthogonality filtering via [selectNonparallelCuts].
 */
internal object ModelCutSeparator {
    private const val FRAC_TOL = 1e-6
    private const val MIN_EFFICACY = 1e-4
    private const val MAX_COSINE = 0.95
    private const val MAX_MIR_ROWS = 512
    private const val MAX_PAIR_ROWS = 64
    private const val MAX_CANDIDATES = 64
    private const val DEFAULT_MAX_CUTS = 16
    private const val DEFAULT_WORK_LIMIT = 250_000L

    @Suppress("LongParameterList")
    fun separate(
        exactModel: ExactLpModel,
        lpModel: LpModel?,
        basis: Basis?,
        primal: DoubleArray,
        numericalMode: Boolean,
        globalBoundsOnly: Boolean,
        maxCuts: Int = DEFAULT_MAX_CUTS,
        workLimit: Long = DEFAULT_WORK_LIMIT,
        stop: ExecutionControl = ExecutionControl.Never,
        onWork: (Long) -> Unit = {},
    ): List<ModelCut> {
        if (maxCuts <= 0 || exactModel.n == 0 || exactModel.m == 0 || stop()) return emptyList()
        var spent = 0L
        fun charge(amount: Long): Boolean {
            spent += amount
            onWork(amount)
            return spent < workLimit && !stop()
        }

        val candidates = ArrayList<ModelCut>()

        // 1. Tableau Gomory + MIR cuts (pure-integer models).
        if (lpModel != null && basis != null && charge(1L)) {
            val tableau = integerTableauCuts(
                model = lpModel,
                basis = basis,
                primal = primal,
                request = TableauCutRequest(
                    gomoryCuts = maxOf(4, maxCuts / 2),
                    mirCuts = maxOf(4, maxCuts / 2),
                    cancellation = ExecutionControl { stop() || spent >= workLimit },
                    charge = { w ->
                        spent += w
                        onWork(w)
                    },
                ),
            )
            for (cut in tableau.gomory) {
                toModelCut(cut, CutFamily.GOMORY, primal, globalBoundsOnly)?.let(candidates::add)
            }
            for (cut in tableau.mir) {
                toModelCut(cut, CutFamily.MIR, primal, globalBoundsOnly)?.let(candidates::add)
            }
        }

        // 2. Single-row MIR cuts (handles both pure-integer and mixed-integer models).
        if (charge(1L)) {
            separateRowMir(
                exactModel, primal, numericalMode, globalBoundsOnly, candidates,
                charge = ::charge,
            )
        }

        // 3. Pairwise {0, 1/2}-Chvátal-Gomory cuts on integer rows sharing a fractional column.
        if (candidates.size < MAX_CANDIDATES && charge(1L)) {
            separateZeroHalfPairs(
                exactModel, primal, globalBoundsOnly, candidates,
                charge = ::charge,
            )
        }

        if (candidates.isEmpty()) return emptyList()
        candidates.sortByDescending { it.efficacy }
        return selectNonparallelCuts(candidates, maxCuts, MAX_COSINE, cosine = ::cutCosine)
    }

    private fun toModelCut(cut: Cut, family: CutFamily, primal: DoubleArray, global: Boolean): ModelCut? {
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
        val norm = sqrt(normSq)
        if (norm <= 0.0) return null
        val efficacy = (lhs - rhs) / norm
        if (!efficacy.isFinite() || efficacy <= MIN_EFFICACY) return null
        val exactCoeffs = List(size) { idx ->
            val v = terms.coefficientAt(idx)
            BigFraction.ofLong(if (flip) -v else v)
        }
        val exactRhs = BigFraction.ofLong(if (flip) -cut.rhs else cut.rhs)
        return ModelCut(
            family = family,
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
        val global: Boolean,
        val pureInteger: Boolean,
    )

    private fun extractRows(
        model: ExactLpModel,
        primal: DoubleArray,
        charge: (Long) -> Boolean,
    ): List<RowData> {
        val m = model.m
        val n = model.n
        val rowCols = Array(m) { IntArrayList() }
        val rowVals = Array(m) { ArrayList<Double>() }
        for (col in 0 until n) {
            val entries = model.columnEntries(col)
            if (!charge(1L + entries.size)) return emptyList()
            for (e in entries) {
                val a = e.number.approximation
                if (a != 0.0 && a.isFinite()) {
                    rowCols[e.row].add(col)
                    rowVals[e.row].add(a)
                }
            }
        }
        val out = ArrayList<RowData>()
        for (r in 0 until m) {
            if (out.size >= MAX_MIR_ROWS) break
            if (!charge(1L)) break
            val cols = rowCols[r]
            if (cols.size < 2 || cols.size > 128) continue
            val rhsVal = model.rhs(r).approximation
            if (!rhsVal.isFinite()) continue
            val slack = model.column(n + r).bounds
            val slackLo = slack.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY
            val slackHi = slack.upper?.number?.approximation ?: Double.POSITIVE_INFINITY
            if (slack.lower?.strict == true || slack.upper?.strict == true) continue
            val colArr = cols.toIntArray()
            val valArr = DoubleArray(colArr.size) { rowVals[r][it] }
            var hasFracInt = false
            var pureInt = true
            for (col in colArr) {
                if (model.column(col).integral) {
                    val v = if (col in primal.indices) primal[col] else 0.0
                    val f = v - floor(v)
                    if (f > FRAC_TOL && f < 1.0 - FRAC_TOL) hasFracInt = true
                } else {
                    pureInt = false
                }
            }
            if (!hasFracInt) continue
            val rowGlobal = model.row(r).global
            // Row is A_r x + s_r = b_r, with slackLo <= s_r <= slackHi:
            // s_r >= slackLo  =>  A_r x <= b_r - slackLo
            if (slackLo.isFinite()) {
                val leRhs = (rhsVal - slackLo).nextUp()
                if (leRhs.isFinite()) {
                    out.add(RowData(r, colArr, valArr, leRhs, rowGlobal, pureInt))
                }
            }
            // s_r <= slackHi  =>  -A_r x <= slackHi - b_r
            if (slackHi.isFinite() && out.size < MAX_MIR_ROWS) {
                val negVals = DoubleArray(valArr.size) { -valArr[it] }
                val geRhs = (slackHi - rhsVal).nextUp()
                if (geRhs.isFinite()) {
                    out.add(RowData(r, colArr, negVals, geRhs, rowGlobal, pureInt))
                }
            }
        }
        return out
    }

    // Standard c-MIR separation (Marchand & Wolsey, Oper. Res. 2001):
    // Given sum a_j x_j <= b, shift each variable to nonnegative z_j = x_j - l_j (or u_j - x_j)
    // choosing the bound closer to primal[j], divide by divisor d = |a_k| for fractional integer k,
    // and apply the MIR function to integer terms and keep only negative continuous terms scaled by 1/(1-f0).
    @Suppress("CyclomaticComplexMethod", "LongMethod")
    private fun separateRowMir(
        model: ExactLpModel,
        primal: DoubleArray,
        numericalMode: Boolean,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        charge: (Long) -> Boolean,
    ) {
        val rows = extractRows(model, primal, charge)
        if (rows.isEmpty()) return

        for (row in rows) {
            if (out.size >= MAX_CANDIDATES || !charge(row.cols.size.toLong())) break
            val k = row.cols.size
            // Shift variables to nonnegative z_j >= 0 using declared/live bounds.
            val shiftUpper = BooleanArray(k)
            val boundVal = DoubleArray(k)
            val shiftedCoeff = DoubleArray(k)
            var shiftedRhs = row.rhs
            var validShift = true
            for (i in 0 until k) {
                val col = row.cols[i]
                val cb = model.column(col).bounds
                val lo = cb.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY
                val hi = cb.upper?.number?.approximation ?: Double.POSITIVE_INFINITY
                val xVal = if (col in primal.indices) primal[col] else 0.0
                val useUpper = when {
                    lo.isFinite() && hi.isFinite() -> abs(hi - xVal) < abs(xVal - lo)
                    hi.isFinite() -> true
                    lo.isFinite() -> false
                    else -> {
                        validShift = false
                        break
                    }
                }
                if (useUpper) {
                    shiftUpper[i] = true
                    boundVal[i] = hi
                    // x_j = hi - z_j => a_j x_j = a_j hi - a_j z_j
                    shiftedCoeff[i] = -row.coeffs[i]
                    shiftedRhs = (shiftedRhs - row.coeffs[i] * hi).nextUp()
                } else {
                    shiftUpper[i] = false
                    boundVal[i] = lo
                    // x_j = lo + z_j => a_j x_j = a_j lo + a_j z_j
                    shiftedCoeff[i] = row.coeffs[i]
                    shiftedRhs = (shiftedRhs - row.coeffs[i] * lo).nextUp()
                }
                if (!shiftedRhs.isFinite()) {
                    validShift = false
                    break
                }
            }
            if (!validShift) continue

            // Try divisors from the magnitudes of coefficients on fractional integer variables (up to 4 per row).
            var divisorsTried = 0
            for (pivot in 0 until k) {
                if (divisorsTried >= 4 || out.size >= MAX_CANDIDATES) break
                val pCol = row.cols[pivot]
                if (!model.column(pCol).integral) continue
                val pv = if (pCol in primal.indices) primal[pCol] else 0.0
                val pf = pv - floor(pv)
                if (pf <= FRAC_TOL || pf >= 1.0 - FRAC_TOL) continue
                val d = abs(shiftedCoeff[pivot])
                if (!d.isFinite() || d <= 1e-9) continue
                divisorsTried++
                if (!charge(k.toLong())) break

                val bScaled = (shiftedRhs / d).nextUp()
                val floorB = floor(bScaled)
                val f0 = bScaled - floorB
                if (f0 <= 1e-4 || f0 >= 1.0 - 1e-4) continue
                val oneMinusF0 = (1.0 - f0).nextDown()
                if (oneMinusF0 <= 1e-4) continue

                // Construct MIR cut in z-space: sum alpha_j z_j <= floor(b/d)
                // For integer z_j: alpha_j = floor(a_j/d) + max(0, frac(a_j/d) - f0) / (1 - f0)
                // For continuous z_j: alpha_j = min(0, (a_j/d) / (1 - f0))
                val outCols = IntArrayList(k)
                val outCoeffs = ArrayList<Double>(k)
                var unshiftedRhs = floorB
                var lhs = 0.0
                var normSq = 0.0
                var ok = true
                for (i in 0 until k) {
                    val col = row.cols[i]
                    val scaled = shiftedCoeff[i] / d
                    if (!scaled.isFinite()) {
                        ok = false
                        break
                    }
                    val alphaZ = if (model.column(col).integral) {
                        val fl = floor(scaled)
                        val frac = scaled - fl
                        val extra = if (frac > f0) ((frac - f0) / oneMinusF0).nextDown() else 0.0
                        (fl + extra).nextDown()
                    } else {
                        if (scaled < 0.0) (scaled / oneMinusF0).nextDown() else 0.0
                    }
                    if (!alphaZ.isFinite()) {
                        ok = false
                        break
                    }
                    if (abs(alphaZ) <= 1e-12) continue
                    // Unshift back to x:
                    // if shiftUpper: z_j = hi - x_j => alphaZ * z_j = alphaZ * hi - alphaZ * x_j
                    // else:          z_j = x_j - lo => alphaZ * z_j = alphaZ * x_j - alphaZ * lo
                    val coeffX = if (shiftUpper[i]) -alphaZ else alphaZ
                    val rhsDelta = if (shiftUpper[i]) -(alphaZ * boundVal[i]) else (alphaZ * boundVal[i])
                    unshiftedRhs = (unshiftedRhs + rhsDelta).nextUp()
                    if (!coeffX.isFinite() || !unshiftedRhs.isFinite()) {
                        ok = false
                        break
                    }
                    outCols.add(col)
                    outCoeffs.add(coeffX)
                    if (col in primal.indices) lhs += coeffX * primal[col]
                    normSq += coeffX * coeffX
                }
                if (!ok || outCols.isEmpty()) continue
                val norm = sqrt(normSq)
                if (norm <= 0.0) continue
                val efficacy = (lhs - unshiftedRhs) / norm
                if (!efficacy.isFinite() || efficacy <= MIN_EFFICACY) continue

                // In exact mode, only admit cuts whose exact rounded coefficients/rhs are verified integral/exact.
                if (!numericalMode) {
                    val exactCut = verifyExactPureIntegerMir(model, row, d, outCols, outCoeffs, unshiftedRhs)
                    if (exactCut != null) {
                        out.add(exactCut)
                    }
                    continue
                }

                val colArr = outCols.toIntArray()
                val coeffArr = DoubleArray(outCoeffs.size) { outCoeffs[it] }
                val family = if (row.pureInteger) CutFamily.MIR else CutFamily.SOURCE_MIXED_ROUNDING
                out.add(
                    ModelCut(
                        family = family,
                        columns = colArr,
                        coefficients = coeffArr,
                        rhs = unshiftedRhs,
                        efficacy = efficacy,
                        global = globalBoundsOnly && row.global,
                        sourceRows = intArrayOf(row.rowIndex),
                    ),
                )
            }
        }
    }

    private fun verifyExactPureIntegerMir(
        model: ExactLpModel,
        row: RowData,
        divisor: Double,
        cols: IntArrayList,
        coeffs: ArrayList<Double>,
        rhs: Double,
    ): ModelCut? {
        if (!row.pureInteger) return null
        val dLong = round(divisor).toLong()
        if (dLong <= 1L || abs(divisor - dLong.toDouble()) > 1e-9) return null
        // Integer CG cut check: if coefficients are close to integers, verify exact Chvátal-Gomory rounding.
        val size = cols.size
        val intCols = IntArray(size)
        val intCoeffs = LongArray(size)
        for (i in 0 until size) {
            val rounded = round(coeffs[i])
            if (abs(coeffs[i] - rounded) > 1e-9 || abs(rounded) > 1e12) return null
            intCols[i] = cols[i]
            intCoeffs[i] = rounded.toLong()
        }
        val rhsLong = floor(rhs + 1e-9).toLong()
        if (abs(rhs - rhsLong.toDouble()) > 1e-9) return null
        // Verify exact dominance: dLong * (sum intCoeffs * x) <= row implies valid CG cut only when all
        // column coefficients match floor(a_j / d) for nonnegative variables.
        for (i in 0 until size) {
            val col = intCols[i]
            val lo = model.column(col).bounds.lower?.number?.value ?: return null
            if (lo.signum() < 0) return null
        }
        val map = MutableIntDoubleMap()
        for (i in row.cols.indices) map.put(row.cols[i], row.coeffs[i])
        for (i in 0 until size) {
            val orig = map.getOrDefault(intCols[i], 0.0)
            if (intCoeffs[i].toDouble() > floor(orig / dLong.toDouble()) + 1e-9) return null
        }
        if (rhsLong.toDouble() < floor(row.rhs / dLong.toDouble()) - 1e-9) return null
        val sparse = SparseLongRow.takeSorted(intCols, intCoeffs)
        val cut = Cut(sparse, Relation.LE, rhsLong, global = row.global, family = CutFamily.SOURCE_ROUNDING)
        return ModelCut(
            family = CutFamily.SOURCE_ROUNDING,
            columns = intCols,
            coefficients = DoubleArray(size) { intCoeffs[it].toDouble() },
            rhs = rhsLong.toDouble(),
            efficacy = MIN_EFFICACY * 2.0,
            global = row.global,
            integerCut = cut,
            exactCoefficients = List(size) { BigFraction.ofLong(intCoeffs[it]) },
            exactRhs = BigFraction.ofLong(rhsLong),
            sourceRows = intArrayOf(row.rowIndex),
        )
    }

    private fun separateZeroHalfPairs(
        model: ExactLpModel,
        primal: DoubleArray,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        charge: (Long) -> Boolean,
    ) {
        val rows = extractRows(model, primal, charge).filter { it.pureInteger }.take(MAX_PAIR_ROWS)
        if (rows.size < 2) return
        val agg = MutableIntDoubleMap()
        for (i in rows.indices) {
            if (out.size >= MAX_CANDIDATES) break
            val r1 = rows[i]
            // Verify all columns in r1 have finite lower bounds for shifting.
            if (!allHaveFiniteLower(model, r1.cols)) continue
            for (j in i + 1 until rows.size) {
                if (out.size >= MAX_CANDIDATES || !charge(1L)) break
                val r2 = rows[j]
                if (!allHaveFiniteLower(model, r2.cols)) continue
                agg.clear()
                var rhsY = r1.rhs + r2.rhs
                var ok = true
                for (t in r1.cols.indices) {
                    val c = r1.cols[t]
                    val a = r1.coeffs[t]
                    val lo = model.column(c).bounds.lower?.number?.approximation ?: run {
                        ok = false;
                        0.0
                    }
                    if (!ok) break
                    agg.put(c, agg.getOrDefault(c, 0.0) + a)
                    rhsY -= a * lo
                }
                if (!ok) continue
                for (t in r2.cols.indices) {
                    val c = r2.cols[t]
                    val a = r2.coeffs[t]
                    val lo = model.column(c).bounds.lower?.number?.approximation ?: run {
                        ok = false;
                        0.0
                    }
                    if (!ok) break
                    agg.put(c, agg.getOrDefault(c, 0.0) + a)
                    rhsY -= a * lo
                }
                if (!ok || !rhsY.isFinite()) continue
                // Require odd integer rhsY for {0, 1/2}-CG tightening.
                val rhsInt = round(rhsY)
                if (abs(rhsY - rhsInt) > 1e-7 || (rhsInt.toLong() and 1L) == 0L) continue
                val floorRhsY = floor(rhsInt / 2.0)
                val cols = IntArrayList()
                val coeffs = ArrayList<Double>()
                var rhsX = floorRhsY
                var lhs = 0.0
                var normSq = 0.0
                var integralOk = true
                agg.forEach { col, sum ->
                    val rounded = round(sum)
                    if (abs(sum - rounded) > 1e-7) {
                        integralOk = false
                        return@forEach
                    }
                    val cHalf = floor(rounded / 2.0)
                    if (cHalf != 0.0) {
                        val lo = model.column(col).bounds.lower?.number?.approximation ?: 0.0
                        cols.add(col)
                        coeffs.add(cHalf)
                        rhsX += cHalf * lo
                        if (col in primal.indices) lhs += cHalf * primal[col]
                        normSq += cHalf * cHalf
                    }
                }
                if (!integralOk || cols.isEmpty()) continue
                val norm = sqrt(normSq)
                if (norm <= 0.0) continue
                val efficacy = (lhs - rhsX) / norm
                if (!efficacy.isFinite() || efficacy <= MIN_EFFICACY) continue

                val colArr = cols.toIntArray()
                val order = com.eignex.util.arrays.argsortBy(colArr.size) { a, b -> colArr[a].compareTo(colArr[b]) }
                val sortedCols = IntArray(colArr.size) { colArr[order[it]] }
                val sortedCoeffs = DoubleArray(colArr.size) { coeffs[order[it]] }
                val longCoeffs = LongArray(colArr.size) { sortedCoeffs[it].toLong() }
                val longRhs = round(rhsX).toLong()
                val cut = if (abs(rhsX - longRhs.toDouble()) < 1e-7) {
                    Cut(
                        SparseLongRow.takeSorted(sortedCols, longCoeffs),
                        Relation.LE,
                        longRhs,
                        global = globalBoundsOnly && r1.global && r2.global,
                        family = CutFamily.AGGREGATION_MIR,
                    )
                } else null
                out.add(
                    ModelCut(
                        family = CutFamily.AGGREGATION_MIR,
                        columns = sortedCols,
                        coefficients = sortedCoeffs,
                        rhs = rhsX,
                        efficacy = efficacy,
                        global = globalBoundsOnly && r1.global && r2.global,
                        integerCut = cut,
                        exactCoefficients = List(sortedCols.size) { BigFraction.ofLong(longCoeffs[it]) },
                        exactRhs = BigFraction.ofLong(longRhs),
                        sourceRows = intArrayOf(r1.rowIndex, r2.rowIndex),
                    ),
                )
            }
        }
    }

    private fun allHaveFiniteLower(model: ExactLpModel, cols: IntArray): Boolean {
        for (c in cols) {
            if (model.column(c).bounds.lower == null) return false
        }
        return true
    }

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

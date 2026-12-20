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
import com.eignex.klause.lp.engine.ceilLong
import com.eignex.klause.lp.engine.floorLong
import com.eignex.klause.lp.engine.integerTableauCuts
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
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
                exactModel, primal, numericalMode, globalBoundsOnly, candidates,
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
        val exactCoeffs: List<BigFraction>?,
        val exactRhs: BigFraction?,
        val exactIntCoeffs: LongArray?,
        val exactIntRhs: Long?,
        val global: Boolean,
        val pureInteger: Boolean,
    )

    private fun extractRows(
        model: ExactLpModel,
        primal: DoubleArray,
        numericalMode: Boolean,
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
        val out = ArrayList<RowData>()
        for (r in 0 until m) {
            if (out.size >= MAX_MIR_ROWS) break
            if (!charge(1L)) break
            if (rowInvalid[r]) continue
            val cols = rowCols[r]
            if (cols.size < 2 || cols.size > 128) continue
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
            val intCoeffsPos = if (pureInt) {
                extractExactIntCoeffs(valArr, exactArr, numericalMode, negate = false)
            } else null
            // Row is A_r x + s_r = b_r, with slackLo <= s_r <= slackHi:
            // s_r >= slackLo  =>  A_r x <= b_r - slackLo
            if (slackLo.isFinite() && slackLoExact != null) {
                val leRhs = (rhsVal - slackLo).nextUp()
                val leExact = if (!numericalMode) rhsExact - slackLoExact else null
                val leIntRhs = if (intCoeffsPos != null) {
                    exactIntDiff(rhsVal, slackLo, rhsExact, slackLoExact, numericalMode, negate = false)
                } else null
                if (leRhs.isFinite()) {
                    out.add(
                        RowData(
                            r, colArr, valArr, leRhs,
                            exactArr, leExact, intCoeffsPos, leIntRhs,
                            rowGlobal, pureInt,
                        ),
                    )
                }
            }
            // s_r <= slackHi  =>  -A_r x <= slackHi - b_r
            if (slackHi.isFinite() && slackHiExact != null && out.size < MAX_MIR_ROWS) {
                val negVals = DoubleArray(valArr.size) { -valArr[it] }
                val geRhs = (slackHi - rhsVal).nextUp()
                val geExactCoeffs = exactArr?.map { it.negated() }
                val geExactRhs = if (!numericalMode) slackHiExact - rhsExact else null
                val intCoeffsNeg = if (pureInt) {
                    extractExactIntCoeffs(valArr, exactArr, numericalMode, negate = true)
                } else null
                val geIntRhs = if (intCoeffsNeg != null) {
                    exactIntDiff(slackHi, rhsVal, slackHiExact, rhsExact, numericalMode, negate = false)
                } else null
                if (geRhs.isFinite()) {
                    out.add(
                        RowData(
                            r, colArr, negVals, geRhs,
                            geExactCoeffs, geExactRhs, intCoeffsNeg, geIntRhs,
                            rowGlobal, pureInt,
                        ),
                    )
                }
            }
        }
        return out
    }

    private fun extractExactIntCoeffs(
        vals: DoubleArray,
        exactVals: List<BigFraction>?,
        numericalMode: Boolean,
        negate: Boolean,
    ): LongArray? {
        val out = LongArray(vals.size)
        for (i in vals.indices) {
            val l = if (!numericalMode && exactVals != null) {
                exactIntLong(exactVals[i], MAX_EXACT_INT_COEFF) ?: return null
            } else {
                val d = vals[i]
                if (!d.isFinite() || d != floor(d) || abs(d) > MAX_EXACT_INT_COEFF.toDouble()) return null
                d.toLong()
            }
            out[i] = if (negate) -l else l
        }
        return out
    }

    private fun exactIntDiff(
        a: Double,
        b: Double,
        aExact: BigFraction,
        bExact: BigFraction,
        numericalMode: Boolean,
        negate: Boolean,
    ): Long? {
        val diff = if (!numericalMode) {
            val exact = aExact - bExact
            exactIntLong(exact, MAX_EXACT_INT_RHS) ?: return null
        } else {
            if (!a.isFinite() || !b.isFinite() || a != floor(a) || b != floor(b)) return null
            if (abs(a) > MAX_EXACT_INT_RHS.toDouble() || abs(b) > MAX_EXACT_INT_RHS.toDouble()) return null
            val d = a.toLong() - b.toLong()
            if (abs(d) > MAX_EXACT_INT_RHS) return null
            d
        }
        return if (negate) -diff else diff
    }

    private fun exactIntLong(value: BigFraction, limit: Long): Long? {
        if (value.den != BIG_ONE) return null
        val n = value.floorLong() ?: return null
        return if (abs(n) <= limit) n else null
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
        val rows = extractRows(model, primal, numericalMode, charge)
        if (rows.isEmpty()) return

        if (!numericalMode) {
            separateRowMirExact(model, rows, primal, globalBoundsOnly, out, charge)
            return
        }

        for (row in rows) {
            if (out.size >= MAX_CANDIDATES || !charge(row.cols.size.toLong())) break
            val k = row.cols.size
            // Shift variables to nonnegative z_j >= 0 using declared/live bounds.
            val shiftUpper = BooleanArray(k)
            val boundVal = DoubleArray(k)
            val colSpan = DoubleArray(k)
            val shiftedCoeff = DoubleArray(k)
            var shiftedRhs = row.rhs
            var validShift = true
            for (i in 0 until k) {
                val col = row.cols[i]
                val colSpec = model.column(col)
                val cb = colSpec.bounds
                if (cb.lower?.strict == true || cb.upper?.strict == true) {
                    validShift = false
                    break
                }
                val rawLo = cb.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY
                val rawHi = cb.upper?.number?.approximation ?: Double.POSITIVE_INFINITY
                val lo = if (colSpec.integral && rawLo.isFinite()) ceil(rawLo) else rawLo
                val hi = if (colSpec.integral && rawHi.isFinite()) floor(rawHi) else rawHi
                if (lo.isFinite() && hi.isFinite() && lo > hi) {
                    validShift = false
                    break
                }
                colSpan[i] = if (lo.isFinite() && hi.isFinite()) (hi - lo).nextUp() else Double.POSITIVE_INFINITY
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
                    if (hi != 0.0) {
                        val prodLo = (row.coeffs[i] * hi).nextDown()
                        shiftedRhs = (shiftedRhs - prodLo).nextUp()
                    }
                } else {
                    shiftUpper[i] = false
                    boundVal[i] = lo
                    // x_j = lo + z_j => a_j x_j = a_j lo + a_j z_j
                    shiftedCoeff[i] = row.coeffs[i]
                    if (lo != 0.0) {
                        val prodLo = (row.coeffs[i] * lo).nextDown()
                        shiftedRhs = (shiftedRhs - prodLo).nextUp()
                    }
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
                if (!floorB.isFinite() || abs(floorB) > MAX_EXACT_INT_RHS.toDouble()) continue
                val f0 = bScaled - floorB
                if (f0 <= 1e-4 || f0 >= 1.0 - 1e-4) continue
                val oneMinusF0Up = (1.0 - f0).nextUp()
                val oneMinusF0Down = (1.0 - f0).nextDown()
                if (oneMinusF0Down <= 1e-4) continue

                // Construct MIR cut in z-space: sum alpha_j z_j <= floor(b/d)
                // For integer z_j: alpha_j = floor(a_j/d) + max(0, frac(a_j/d) - f0) / (1 - f0)
                // For continuous z_j: alpha_j = min(0, (a_j/d) / (1 - f0))
                val outCols = IntArrayList(k)
                val outCoeffs = ArrayList<Double>(k)
                var unshiftedRhs = floorB
                var lhs = 0.0
                var normSq = 0.0
                var maxAbs = 0.0
                var minAbs = Double.POSITIVE_INFINITY
                var ok = true
                for (i in 0 until k) {
                    val col = row.cols[i]
                    val rawA = shiftedCoeff[i]
                    val scaled = when {
                        rawA == d -> 1.0
                        rawA == -d -> -1.0
                        else -> (rawA / d).nextDown()
                    }
                    if (!scaled.isFinite()) {
                        ok = false
                        break
                    }
                    val alphaZ = if (model.column(col).integral) {
                        val fl = floor(scaled)
                        val frac = scaled - fl
                        if (frac > f0) {
                            val extra = ((frac - f0).nextDown().coerceAtLeast(0.0) / oneMinusF0Up).nextDown()
                            if (extra > 0.0) (fl + extra).nextDown() else fl
                        } else {
                            fl
                        }
                    } else {
                        if (scaled < 0.0) (scaled / oneMinusF0Down).nextDown() else 0.0
                    }
                    if (!alphaZ.isFinite()) {
                        ok = false
                        break
                    }
                    // For z_j >= 0, tiny nonnegative coefficients may be dropped (weakening <=).
                    if (alphaZ >= 0.0 && alphaZ <= MIN_MATRIX_COEFF) continue
                    // Tiny negative coefficients must never be dropped directly (which strengthens <=) nor
                    // injected into the LP matrix as ill-conditioned subnormals; relax into rhs using U_j.
                    if (alphaZ < 0.0 && alphaZ > -MIN_MATRIX_COEFF) {
                        val span = colSpan[i]
                        if (!span.isFinite()) {
                            ok = false
                            break
                        }
                        unshiftedRhs = (unshiftedRhs - (alphaZ * span).nextDown()).nextUp()
                        if (!unshiftedRhs.isFinite()) {
                            ok = false
                            break
                        }
                        continue
                    }
                    // Unshift back to x:
                    // if shiftUpper: z_j = hi - x_j => alphaZ * z_j = alphaZ * hi - alphaZ * x_j
                    // else:          z_j = x_j - lo => alphaZ * z_j = alphaZ * x_j - alphaZ * lo
                    val coeffX = if (shiftUpper[i]) -alphaZ else alphaZ
                    if (boundVal[i] != 0.0) {
                        unshiftedRhs = if (shiftUpper[i]) {
                            (unshiftedRhs - (alphaZ * boundVal[i]).nextDown()).nextUp()
                        } else {
                            (unshiftedRhs + (alphaZ * boundVal[i]).nextUp()).nextUp()
                        }
                    }
                    if (!coeffX.isFinite() || !unshiftedRhs.isFinite()) {
                        ok = false
                        break
                    }
                    val absC = abs(coeffX)
                    if (absC > maxAbs) maxAbs = absC
                    if (absC < minAbs) minAbs = absC
                    outCols.add(col)
                    outCoeffs.add(coeffX)
                    if (col in primal.indices) lhs += coeffX * primal[col]
                    normSq += coeffX * coeffX
                }
                if (!ok || outCols.isEmpty()) continue
                if (maxAbs > MAX_MATRIX_COEFF || minAbs < MIN_MATRIX_COEFF || maxAbs / minAbs > MAX_CUT_DYNAMISM) {
                    continue
                }
                val norm = sqrt(normSq)
                if (norm <= 0.0) continue
                val efficacy = (lhs - unshiftedRhs) / norm
                if (!efficacy.isFinite() || efficacy <= MIN_EFFICACY) continue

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

    @Suppress("CyclomaticComplexMethod", "LongMethod")
    private fun separateRowMirExact(
        model: ExactLpModel,
        rows: List<RowData>,
        primal: DoubleArray,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        charge: (Long) -> Boolean,
    ) {
        for (row in rows) {
            if (out.size >= MAX_CANDIDATES || !charge(row.cols.size.toLong())) break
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
                val loExact = cb.lower?.number?.value?.let { b ->
                    if (colSpec.integral) b.ceilLong()?.let(BigFraction::ofLong) else b
                }
                val hiExact = cb.upper?.number?.value?.let { b ->
                    if (colSpec.integral) b.floorLong()?.let(BigFraction::ofLong) else b
                }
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
                if (!withinBitBudget(bnd)) {
                    validShift = false
                    break
                }
                shiftUpper[i] = useUpper
                boundVal[i] = bnd
                val a = exactCoeffs[i]
                shiftedCoeff[i] = if (useUpper) a.negated() else a
                shiftedRhs = shiftedRhs - a * bnd
                if (!withinBitBudget(shiftedRhs)) {
                    validShift = false
                    break
                }
            }
            if (!validShift) continue

            var divisorsTried = 0
            for (pivot in 0 until k) {
                if (divisorsTried >= 4 || out.size >= MAX_CANDIDATES) break
                val pCol = row.cols[pivot]
                if (!model.column(pCol).integral) continue
                val pv = if (pCol in primal.indices) primal[pCol] else 0.0
                val pf = pv - floor(pv)
                if (pf <= FRAC_TOL || pf >= 1.0 - FRAC_TOL) continue
                val rawD = shiftedCoeff[pivot]
                val d = if (rawD.signum() < 0) rawD.negated() else rawD
                if (d.isZero || !withinBitBudget(d)) continue
                divisorsTried++
                if (!charge(k.toLong())) break

                val dInv = d.reciprocal()
                val bScaled = shiftedRhs * dInv
                val floorBLong = bScaled.floorLong() ?: continue
                val floorB = BigFraction.ofLong(floorBLong)
                val f0 = bScaled - floorB
                if (f0 <= BigFraction.ZERO || f0 >= BigFraction.ONE || !withinBitBudget(f0)) continue
                val oneMinusF0Inv = (BigFraction.ONE - f0).reciprocal()

                val outCols = IntArrayList(k)
                val outExact = ArrayList<BigFraction>(k)
                val outDoubles = ArrayList<Double>(k)
                var unshiftedRhs = floorB
                var lhs = 0.0
                var normSq = 0.0
                var ok = true
                for (i in 0 until k) {
                    val col = row.cols[i]
                    val scaled = shiftedCoeff[i] * dInv
                    val alphaZ = if (model.column(col).integral) {
                        val flLong = scaled.floorLong()
                        if (flLong == null) {
                            ok = false
                            break
                        }
                        val fl = BigFraction.ofLong(flLong)
                        val frac = scaled - fl
                        if (frac > f0) fl + (frac - f0) * oneMinusF0Inv else fl
                    } else {
                        if (scaled.signum() < 0) scaled * oneMinusF0Inv else BigFraction.ZERO
                    }
                    if (!withinBitBudget(alphaZ)) {
                        ok = false
                        break
                    }
                    if (alphaZ.isZero) continue
                    val coeffX = if (shiftUpper[i]) alphaZ.negated() else alphaZ
                    unshiftedRhs = if (shiftUpper[i]) {
                        unshiftedRhs - alphaZ * boundVal[i]
                    } else {
                        unshiftedRhs + alphaZ * boundVal[i]
                    }
                    val coeffD = coeffX.toDouble()
                    if (!coeffD.isFinite() || !withinBitBudget(unshiftedRhs)) {
                        ok = false
                        break
                    }
                    outCols.add(col)
                    outExact.add(coeffX)
                    outDoubles.add(coeffD)
                    if (col in primal.indices) lhs += coeffD * primal[col]
                    normSq += coeffD * coeffD
                }
                if (!ok || outCols.isEmpty()) continue
                val rhsD = unshiftedRhs.toDouble()
                val norm = sqrt(normSq)
                if (!rhsD.isFinite() || norm <= 0.0) continue
                val efficacy = (lhs - rhsD) / norm
                if (!efficacy.isFinite() || efficacy <= MIN_EFFICACY) continue

                val colArr = outCols.toIntArray()
                val coeffArr = DoubleArray(outDoubles.size) { outDoubles[it] }
                val family = if (row.pureInteger) CutFamily.MIR else CutFamily.SOURCE_MIXED_ROUNDING
                out.add(
                    ModelCut(
                        family = family,
                        columns = colArr,
                        coefficients = coeffArr,
                        rhs = rhsD,
                        efficacy = efficacy,
                        global = globalBoundsOnly && row.global,
                        exactCoefficients = outExact,
                        exactRhs = unshiftedRhs,
                        sourceRows = intArrayOf(row.rowIndex),
                    ),
                )
            }
        }
    }

    private fun withinBitBudget(value: BigFraction): Boolean =
        value.num.magnitudeBitLength() <= MAX_EXACT_CUT_BITS &&
            value.den.magnitudeBitLength() <= MAX_EXACT_CUT_BITS

    private fun separateZeroHalfPairs(
        model: ExactLpModel,
        primal: DoubleArray,
        numericalMode: Boolean,
        globalBoundsOnly: Boolean,
        out: MutableList<ModelCut>,
        charge: (Long) -> Boolean,
    ) {
        val rows = extractRows(model, primal, numericalMode, charge)
            .filter { it.pureInteger && it.exactIntCoeffs != null && it.exactIntRhs != null }
            .take(MAX_PAIR_ROWS)
        if (rows.size < 2) return
        val agg = MutableIntLongMap()
        for (i in rows.indices) {
            if (out.size >= MAX_CANDIDATES) break
            val r1 = rows[i]
            val c1 = r1.exactIntCoeffs ?: continue
            val b1 = r1.exactIntRhs ?: continue
            val lo1 = extractIntLowers(model, r1.cols, numericalMode) ?: continue
            for (j in i + 1 until rows.size) {
                if (out.size >= MAX_CANDIDATES || !charge(1L)) break
                val r2 = rows[j]
                val c2 = r2.exactIntCoeffs ?: continue
                val b2 = r2.exactIntRhs ?: continue
                val lo2 = extractIntLowers(model, r2.cols, numericalMode) ?: continue
                agg.clear()
                var rhsY = b1 + b2
                var overflow = false
                for (t in r1.cols.indices) {
                    val col = r1.cols[t]
                    val a = c1[t]
                    val prod = a * lo1[t]
                    rhsY -= prod
                    val next = agg.getOrDefault(col, 0L) + a
                    if (abs(next) > MAX_EXACT_INT_COEFF || abs(rhsY) > MAX_EXACT_INT_RHS) {
                        overflow = true
                        break
                    }
                    agg.put(col, next)
                }
                if (overflow) continue
                for (t in r2.cols.indices) {
                    val col = r2.cols[t]
                    val a = c2[t]
                    val prod = a * lo2[t]
                    rhsY -= prod
                    val next = agg.getOrDefault(col, 0L) + a
                    if (abs(next) > MAX_EXACT_INT_COEFF || abs(rhsY) > MAX_EXACT_INT_RHS) {
                        overflow = true
                        break
                    }
                    agg.put(col, next)
                }
                if (overflow || (rhsY and 1L) == 0L) continue
                val floorRhsY = floorDiv2(rhsY)
                val cols = IntArrayList()
                val coeffs = ArrayList<Long>()
                var rhsX = floorRhsY
                var lhs = 0.0
                var normSq = 0.0
                agg.forEach { col, sum ->
                    val cHalf = floorDiv2(sum)
                    if (cHalf != 0L) {
                        val lo = exactColumnLowerLong(model, col, numericalMode)
                        if (lo == null) {
                            overflow = true
                            return@forEach
                        }
                        val delta = cHalf * lo
                        if (abs(rhsX) > MAX_EXACT_INT_RHS - abs(delta)) {
                            overflow = true
                            return@forEach
                        }
                        rhsX += delta
                        cols.add(col)
                        coeffs.add(cHalf)
                        val cd = cHalf.toDouble()
                        if (col in primal.indices) lhs += cd * primal[col]
                        normSq += cd * cd
                    }
                }
                if (overflow || cols.isEmpty()) continue
                val norm = sqrt(normSq)
                if (norm <= 0.0) continue
                val rhsD = rhsX.toDouble()
                val efficacy = (lhs - rhsD) / norm
                if (!efficacy.isFinite() || efficacy <= MIN_EFFICACY) continue

                val colArr = cols.toIntArray()
                val order = com.eignex.util.arrays.argsortBy(colArr.size) { a, b -> colArr[a].compareTo(colArr[b]) }
                val sortedCols = IntArray(colArr.size) { colArr[order[it]] }
                val longCoeffs = LongArray(colArr.size) { coeffs[order[it]] }
                val sortedCoeffs = DoubleArray(colArr.size) { longCoeffs[it].toDouble() }
                val isGlobal = globalBoundsOnly && r1.global && r2.global
                val cut = Cut(
                    SparseLongRow.takeSorted(sortedCols, longCoeffs),
                    Relation.LE,
                    rhsX,
                    global = isGlobal,
                    family = CutFamily.AGGREGATION_MIR,
                )
                out.add(
                    ModelCut(
                        family = CutFamily.AGGREGATION_MIR,
                        columns = sortedCols,
                        coefficients = sortedCoeffs,
                        rhs = rhsD,
                        efficacy = efficacy,
                        global = isGlobal,
                        integerCut = cut,
                        exactCoefficients = List(sortedCols.size) { BigFraction.ofLong(longCoeffs[it]) },
                        exactRhs = BigFraction.ofLong(rhsX),
                        sourceRows = intArrayOf(r1.rowIndex, r2.rowIndex),
                    ),
                )
            }
        }
    }

    private fun extractIntLowers(model: ExactLpModel, cols: IntArray, numericalMode: Boolean): LongArray? {
        val out = LongArray(cols.size)
        for (i in cols.indices) {
            out[i] = exactColumnLowerLong(model, cols[i], numericalMode) ?: return null
        }
        return out
    }

    private fun exactColumnLowerLong(model: ExactLpModel, col: Int, numericalMode: Boolean): Long? {
        val lower = model.column(col).bounds.lower ?: return null
        if (lower.strict) return null
        return if (!numericalMode) {
            val ceiled = lower.number.value.ceilLong() ?: return null
            if (abs(ceiled) <= MAX_EXACT_INT_COEFF) ceiled else null
        } else {
            val d = lower.number.approximation
            if (!d.isFinite()) return null
            val ceiled = ceil(d)
            if (!ceiled.isFinite() || abs(ceiled) > MAX_EXACT_INT_COEFF.toDouble()) return null
            ceiled.toLong()
        }
    }

    private fun floorDiv2(value: Long): Long = value shr 1

    private const val MAX_EXACT_INT_COEFF = 1_000_000_000L
    private const val MAX_EXACT_INT_RHS = 1_000_000_000_000L
    private const val MAX_EXACT_CUT_BITS = 128
    private const val MIN_MATRIX_COEFF = 1e-9
    private const val MAX_MATRIX_COEFF = 1e9
    private const val MAX_CUT_DYNAMISM = 1e8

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

package com.eignex.klause.bnb.linear

import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.pow

// Sentinel row exponent marking synthetic/auxiliary rows without a source `ToleranceRowScale` entry.
internal const val FBBT_SKIP_ROW_EXPONENT: Int = Int.MIN_VALUE

internal sealed interface NumericalFbbtResult {
    data object Infeasible : NumericalFbbtResult
    class Tightened(
        val intLower: Array<BigFraction?>,
        val intUpper: Array<BigFraction?>,
        val tightenedCount: Int,
    ) : NumericalFbbtResult
}

// Pure binary64 outward-rounded Feasibility-Based Bound Tightening (FBBT) over linear rows
// `Σ a_k x_{col_k} <= rhs`. Every bound deduction honors the source row's equilibrated power-of-two
// tolerance scaling (`absTolerance * 2^-rowExponent` plus relative tolerance) and IEEE outward
// rounding (`nextDown`/`nextUp`) so zero tolerance-feasible points are ever pruned.
@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
internal fun propagateLinearFbbt(
    rows: List<ExactRationalInequality>,
    numRealVars: Int,
    numIntVars: Int,
    columns: List<ExactLpColumn>,
    intLower: Array<BigFraction?>,
    intUpper: Array<BigFraction?>,
    absTolerance: Double,
    relTolerance: Double = 0.0,
    rowExponents: IntArray? = null,
    maxPasses: Int,
    maxWork: Long,
    stop: ExecutionControl,
): NumericalFbbtResult {
    val totalCols = numRealVars + numIntVars
    if (rows.isEmpty() || totalCols == 0 || maxPasses <= 0 || maxWork <= 0L || relTolerance >= 0.5 || stop()) {
        return NumericalFbbtResult.Tightened(intLower, intUpper, 0)
    }

    val lo = DoubleArray(totalCols) { col ->
        val exact = if (col < numRealVars) {
            columns[col].bounds.lower?.number?.value
        } else {
            intLower[col - numRealVars]
        }
        val d = exact?.toDouble() ?: Double.NEGATIVE_INFINITY
        if (!d.isFinite()) {
            Double.NEGATIVE_INFINITY
        } else if (col < numRealVars) {
            val declSlack = maxOf(absTolerance, (relTolerance * abs(d)).nextUp()).nextUp()
            val widened = (d.nextDown() - declSlack).nextDown()
            if (widened.isFinite()) widened else Double.NEGATIVE_INFINITY
        } else {
            d.nextDown()
        }
    }
    val hi = DoubleArray(totalCols) { col ->
        val exact = if (col < numRealVars) {
            columns[col].bounds.upper?.number?.value
        } else {
            intUpper[col - numRealVars]
        }
        val d = exact?.toDouble() ?: Double.POSITIVE_INFINITY
        if (!d.isFinite()) {
            Double.POSITIVE_INFINITY
        } else if (col < numRealVars) {
            val declSlack = maxOf(absTolerance, (relTolerance * abs(d)).nextUp()).nextUp()
            val widened = (d.nextUp() + declSlack).nextUp()
            if (widened.isFinite()) widened else Double.POSITIVE_INFINITY
        } else {
            d.nextUp()
        }
    }
    val intLoOrig = DoubleArray(numIntVars) { id ->
        intLower[id]?.toDouble() ?: Double.NEGATIVE_INFINITY
    }
    val intHiOrig = DoubleArray(numIntVars) { id ->
        intUpper[id]?.toDouble() ?: Double.POSITIVE_INFINITY
    }
    val intLoCur = intLoOrig.copyOf()
    val intHiCur = intHiOrig.copyOf()
    for (id in 0 until numIntVars) {
        lo[numRealVars + id] = intLoCur[id]
        hi[numRealVars + id] = intHiCur[id]
        if (intLoCur[id].isFinite() && intHiCur[id].isFinite() && intLoCur[id] > intHiCur[id]) {
            return NumericalFbbtResult.Infeasible
        }
    }

    var work = 0L
    var anyIntTightened = false
    for (pass in 0 until maxPasses) {
        if (stop() || work >= maxWork) break
        var passChanged = false
        for (rowIdx in rows.indices) {
            if (stop() || work >= maxWork) break
            val row = rows[rowIdx]
            val k = row.columns.size
            if (k == 0) continue
            val exp = rowExponents?.getOrElse(rowIdx) { 0 } ?: 0
            if (exp == FBBT_SKIP_ROW_EXPONENT) continue
            work += k.toLong()
            val rhsApprox = row.rhs.toDouble()
            if (!rhsApprox.isFinite()) continue
            val absScale = if (exp == 0) 1.0 else 2.0.pow(-exp)
            if (!absScale.isFinite()) continue
            val absSlack = (absTolerance * absScale).nextUp()
            if (!absSlack.isFinite()) continue

            var minAct = 0.0
            var maxActMag = 0.0
            var anyOpenForRel = false
            var infCount = 0
            var infPos = -1
            var skipRow = false
            val coeffs = DoubleArray(k)
            val termMin = DoubleArray(k)
            for (i in 0 until k) {
                val c = row.columns[i]
                if (c !in 0 until totalCols) {
                    skipRow = true
                    break
                }
                val a = row.coefficients[i].toDouble()
                if (!a.isFinite()) {
                    skipRow = true
                    break
                }
                coeffs[i] = a
                if (a == 0.0) continue
                if (relTolerance > 0.0) {
                    if (!lo[c].isFinite() || !hi[c].isFinite()) {
                        anyOpenForRel = true
                    } else {
                        val maxX = maxOf(abs(lo[c]), abs(hi[c]))
                        val aMag = abs(a).nextUp()
                        maxActMag = (maxActMag + (aMag * maxX).nextUp()).nextUp()
                        if (!maxActMag.isFinite()) anyOpenForRel = true
                    }
                }
                val bnd = if (a > 0.0) lo[c] else hi[c]
                if (!bnd.isFinite()) {
                    infCount++
                    infPos = i
                    if (infCount > 1) break
                } else {
                    val aSafe = if (bnd >= 0.0) a.nextDown() else a.nextUp()
                    val prod = (aSafe * bnd).nextDown()
                    if (!prod.isFinite()) {
                        infCount++
                        infPos = i
                        if (infCount > 1) break
                    } else {
                        termMin[i] = prod
                        minAct = (minAct + prod).nextDown()
                    }
                }
            }
            if (skipRow || infCount > 1 || !minAct.isFinite()) continue
            if (relTolerance > 0.0 && anyOpenForRel) continue
            val relSlack = if (relTolerance > 0.0) {
                (relTolerance * maxOf(abs(rhsApprox).nextUp(), maxActMag)).nextUp()
            } else {
                0.0
            }
            if (!relSlack.isFinite()) continue
            val rowTol = maxOf(absSlack, relSlack)
            val rhsUp = (rhsApprox.nextUp() + rowTol).nextUp()
            if (!rhsUp.isFinite()) continue
            if (infCount == 0 && minAct > rhsUp) return NumericalFbbtResult.Infeasible

            val startIdx = if (infCount == 1) infPos else 0
            val endIdx = if (infCount == 1) infPos + 1 else k
            for (i in startIdx until endIdx) {
                val a = coeffs[i]
                if (a == 0.0) continue
                val c = row.columns[i]
                val restMin = if (infCount == 1) minAct else (minAct - termMin[i]).nextDown()
                if (!restMin.isFinite()) continue
                val residual = (rhsUp - restMin).nextUp()
                if (!residual.isFinite()) continue
                if (a > 0.0) {
                    val aDiv = if (residual >= 0.0) a.nextDown() else a.nextUp()
                    if (aDiv <= 0.0) continue
                    val newHi = (residual / aDiv).nextUp()
                    if (!newHi.isFinite()) continue
                    if (c >= numRealVars) {
                        val id = c - numRealVars
                        val intHi = floor(newHi)
                        if (abs(intHi) <= MAX_EXACT_INTEGER.toDouble() && intHi < intHiCur[id]) {
                            intHiCur[id] = intHi
                            hi[c] = intHi
                            anyIntTightened = true
                            passChanged = true
                            if (intLoCur[id].isFinite() && intLoCur[id] > intHiCur[id]) {
                                return NumericalFbbtResult.Infeasible
                            }
                        }
                    } else if (newHi < hi[c] - maxOf(absTolerance, abs(hi[c]) * absTolerance)) {
                        hi[c] = newHi
                        passChanged = true
                        val crossTol = maxOf(absTolerance, relTolerance * maxOf(abs(lo[c]), abs(hi[c])))
                        if (lo[c].isFinite() && lo[c] > hi[c] + crossTol) {
                            return NumericalFbbtResult.Infeasible
                        }
                    }
                } else {
                    val aDiv = if (residual >= 0.0) a.nextUp() else a.nextDown()
                    if (aDiv >= 0.0) continue
                    val newLo = (residual / aDiv).nextDown()
                    if (!newLo.isFinite()) continue
                    if (c >= numRealVars) {
                        val id = c - numRealVars
                        val intLo = ceil(newLo)
                        if (abs(intLo) <= MAX_EXACT_INTEGER.toDouble() && intLo > intLoCur[id]) {
                            intLoCur[id] = intLo
                            lo[c] = intLo
                            anyIntTightened = true
                            passChanged = true
                            if (intHiCur[id].isFinite() && intLoCur[id] > intHiCur[id]) {
                                return NumericalFbbtResult.Infeasible
                            }
                        }
                    } else if (newLo > lo[c] + maxOf(absTolerance, abs(lo[c]) * absTolerance)) {
                        lo[c] = newLo
                        passChanged = true
                        val crossTol = maxOf(absTolerance, relTolerance * maxOf(abs(lo[c]), abs(hi[c])))
                        if (hi[c].isFinite() && lo[c] > hi[c] + crossTol) {
                            return NumericalFbbtResult.Infeasible
                        }
                    }
                }
            }
        }
        if (!passChanged) break
    }

    if (!anyIntTightened) return NumericalFbbtResult.Tightened(intLower, intUpper, 0)
    val outLower = intLower.copyOf()
    val outUpper = intUpper.copyOf()
    var tightened = 0
    for (id in 0 until numIntVars) {
        if (intLoCur[id] > intLoOrig[id]) {
            val v = BigFraction.ofLong(intLoCur[id].toLong())
            if (outLower[id] == null || v > checkNotNull(outLower[id])) {
                outLower[id] = v
                tightened++
            }
        }
        if (intHiCur[id] < intHiOrig[id]) {
            val v = BigFraction.ofLong(intHiCur[id].toLong())
            if (outUpper[id] == null || v < checkNotNull(outUpper[id])) {
                outUpper[id] = v
                tightened++
            }
        }
        if (outLower[id] != null && outUpper[id] != null && checkNotNull(outLower[id]) > checkNotNull(outUpper[id])) {
            return NumericalFbbtResult.Infeasible
        }
    }
    return NumericalFbbtResult.Tightened(outLower, outUpper, tightened)
}

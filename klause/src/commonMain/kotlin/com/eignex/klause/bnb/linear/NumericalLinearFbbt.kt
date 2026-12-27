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

internal sealed interface NumericalFbbtResult {
    data object Infeasible : NumericalFbbtResult
    class Tightened(
        val intLower: Array<BigFraction?>,
        val intUpper: Array<BigFraction?>,
        val tightenedCount: Int,
    ) : NumericalFbbtResult
}

// Pure binary64 outward-rounded Feasibility-Based Bound Tightening (FBBT) over linear rows
// `Σ a_k x_{col_k} <= rhs`. Every bound deduction widens outward by `feasibilityTolerance` and
// IEEE rounding (`nextDown`/`nextUp`) so zero tolerance-feasible points are ever pruned.
@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
internal fun propagateLinearFbbt(
    rows: List<ExactRationalInequality>,
    numRealVars: Int,
    numIntVars: Int,
    columns: List<ExactLpColumn>,
    intLower: Array<BigFraction?>,
    intUpper: Array<BigFraction?>,
    feasibilityTolerance: Double,
    maxPasses: Int,
    maxWork: Long,
    stop: ExecutionControl,
): NumericalFbbtResult {
    val totalCols = numRealVars + numIntVars
    if (rows.isEmpty() || totalCols == 0 || maxPasses <= 0 || maxWork <= 0L || stop()) {
        return NumericalFbbtResult.Tightened(intLower, intUpper, 0)
    }

    val lo = DoubleArray(totalCols) { col ->
        val exact = if (col < numRealVars) {
            columns[col].bounds.lower?.number?.value
        } else {
            intLower[col - numRealVars]
        }
        val d = exact?.toDouble() ?: Double.NEGATIVE_INFINITY
        if (d.isFinite()) d.nextDown() else Double.NEGATIVE_INFINITY
    }
    val hi = DoubleArray(totalCols) { col ->
        val exact = if (col < numRealVars) {
            columns[col].bounds.upper?.number?.value
        } else {
            intUpper[col - numRealVars]
        }
        val d = exact?.toDouble() ?: Double.POSITIVE_INFINITY
        if (d.isFinite()) d.nextUp() else Double.POSITIVE_INFINITY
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
        for (row in rows) {
            if (stop() || work >= maxWork) break
            val k = row.columns.size
            if (k == 0) continue
            work += k.toLong()
            val rhsApprox = row.rhs.toDouble()
            if (!rhsApprox.isFinite()) continue
            val rowTol = maxOf(feasibilityTolerance, abs(rhsApprox) * feasibilityTolerance)
            val rhsUp = (rhsApprox.nextUp() + rowTol).nextUp()
            if (!rhsUp.isFinite()) continue

            var minAct = 0.0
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
                val bnd = if (a > 0.0) lo[c] else hi[c]
                if (!bnd.isFinite()) {
                    infCount++
                    infPos = i
                    if (infCount > 1) break
                } else {
                    val prod = (a * bnd).nextDown()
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
                    val newHi = (residual / a).nextUp()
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
                    } else if (newHi < hi[c] - maxOf(feasibilityTolerance, abs(hi[c]) * feasibilityTolerance)) {
                        hi[c] = newHi
                        passChanged = true
                        if (lo[c].isFinite() && lo[c] > hi[c] + feasibilityTolerance) {
                            return NumericalFbbtResult.Infeasible
                        }
                    }
                } else {
                    val newLo = (residual / a).nextDown()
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
                    } else if (newLo > lo[c] + maxOf(feasibilityTolerance, abs(lo[c]) * feasibilityTolerance)) {
                        lo[c] = newLo
                        passChanged = true
                        if (hi[c].isFinite() && lo[c] > hi[c] + feasibilityTolerance) {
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

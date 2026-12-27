package com.eignex.klause.bnb.linear

import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.pow

// Sentinel row exponent marking synthetic/auxiliary rows without a source `ToleranceRowScale` entry.
internal const val FBBT_SKIP_ROW_EXPONENT: Int = Int.MIN_VALUE

internal class LinearFbbtSeed(
    val realLo: DoubleArray,
    val realHi: DoubleArray,
    val intLo: DoubleArray,
    val intHi: DoubleArray,
    val pendingRows: IntArray = IntArray(0),
) {
    val complete: Boolean get() = pendingRows.isEmpty()
}

internal sealed interface NumericalFbbtResult {
    data object Infeasible : NumericalFbbtResult
    class Tightened(
        val intLower: Array<BigFraction?>,
        val intUpper: Array<BigFraction?>,
        val tightenedCount: Int,
        val seed: LinearFbbtSeed? = null,
    ) : NumericalFbbtResult
}

internal class LinearFbbtAdjacency(
    val colStart: IntArray,
    val colRows: IntArray,
) {
    companion object {
        fun build(
            rows: List<ExactRationalInequality>,
            totalCols: Int,
            reserveAllocation: (Long) -> Boolean = { true },
        ): LinearFbbtAdjacency? {
            var totalEntries = 0L
            for (row in rows) {
                for (c in row.columns) {
                    if (c in 0 until totalCols) totalEntries++
                }
            }
            val bytes = (2L * (totalCols.toLong() + 1L) + totalEntries) * 4L + 96L
            if (!reserveAllocation(bytes)) return null
            val counts = IntArray(totalCols + 1)
            for (row in rows) {
                for (c in row.columns) {
                    if (c in 0 until totalCols) counts[c + 1]++
                }
            }
            for (c in 0 until totalCols) counts[c + 1] += counts[c]
            val next = counts.copyOf()
            val colRows = IntArray(counts[totalCols])
            for (r in rows.indices) {
                for (c in rows[r].columns) {
                    if (c in 0 until totalCols) colRows[next[c]++] = r
                }
            }
            return LinearFbbtAdjacency(counts, colRows)
        }
    }
}

// Pure binary64 outward-rounded Feasibility-Based Bound Tightening (FBBT) over linear rows
// `Σ a_k x_{col_k} <= rhs`. Uses a wave-based column-incidence worklist funded from the solve's
// available work (`workBudget` and `stop`) and bounded to `maxPasses` dirty-row waves (reusing
// `LpTuning.fbbtMaxPasses` so infeasible continuous cycles hand off to the node LP instead of
// looping unboundedly), honoring both real declaration slack and equilibrated source row scaling
// (`absTolerance * 2^-rowExponent`). Every real tightening above the feasibility/roundoff floor
// is retained; when interrupted mid-wave by `workBudget`/`stop`, unvisited rows of the active
// wave are saved in `LinearFbbtSeed.pendingRows` so root propagation resumes cleanly.
// Skips positive relative-tolerance models because coalesced `ExactRationalInequality` rows do
// not retain authored uncoalesced/Boolean term magnitudes needed to bound relative row slack.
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
    adjacency: LinearFbbtAdjacency? = null,
    seed: LinearFbbtSeed? = null,
    captureSeed: Boolean = false,
    maxPasses: Int = LpTuning.DEFAULT.fbbtMaxPasses,
    workBudget: Long = Long.MAX_VALUE,
    onWork: (Long) -> Unit = {},
    reserveAllocation: (Long) -> Boolean = { true },
    stop: ExecutionControl,
): NumericalFbbtResult {
    val totalCols = numRealVars + numIntVars
    if (rows.isEmpty() || totalCols == 0 || maxPasses <= 0 || workBudget <= 0L || relTolerance > 0.0 || stop()) {
        return NumericalFbbtResult.Tightened(intLower, intUpper, 0)
    }
    var maxRowLen = 0
    for (row in rows) {
        if (row.columns.size > maxRowLen) maxRowLen = row.columns.size
    }
    val rowCount = rows.size.toLong()
    val workBytes = (2L * totalCols.toLong() + 4L * numIntVars.toLong() + 2L * maxRowLen.toLong()) * 8L +
        2L * rowCount * 4L + (if (seed != null) 2L else 1L) * rowCount + 256L
    if (!reserveAllocation(workBytes)) {
        return NumericalFbbtResult.Tightened(intLower, intUpper, 0)
    }
    val adj = adjacency ?: LinearFbbtAdjacency.build(rows, totalCols, reserveAllocation)
        ?: return NumericalFbbtResult.Tightened(intLower, intUpper, 0)

    val lo = DoubleArray(totalCols) { col ->
        val exact = if (col < numRealVars) {
            columns[col].bounds.lower?.number?.value
        } else {
            intLower[col - numRealVars]
        }
        val d = exact?.toDouble() ?: Double.NEGATIVE_INFINITY
        val base = if (!d.isFinite()) {
            Double.NEGATIVE_INFINITY
        } else if (col < numRealVars) {
            val widened = (d.nextDown() - absTolerance.nextUp()).nextDown()
            if (widened.isFinite()) widened else Double.NEGATIVE_INFINITY
        } else {
            d.nextDown()
        }
        if (col < numRealVars && seed != null) maxOf(base, seed.realLo[col]) else base
    }
    val hi = DoubleArray(totalCols) { col ->
        val exact = if (col < numRealVars) {
            columns[col].bounds.upper?.number?.value
        } else {
            intUpper[col - numRealVars]
        }
        val d = exact?.toDouble() ?: Double.POSITIVE_INFINITY
        val base = if (!d.isFinite()) {
            Double.POSITIVE_INFINITY
        } else if (col < numRealVars) {
            val widened = (d.nextUp() + absTolerance.nextUp()).nextUp()
            if (widened.isFinite()) widened else Double.POSITIVE_INFINITY
        } else {
            d.nextUp()
        }
        if (col < numRealVars && seed != null) minOf(base, seed.realHi[col]) else base
    }
    val intLoOrig = DoubleArray(numIntVars) { id ->
        intLower[id]?.toDouble() ?: Double.NEGATIVE_INFINITY
    }
    val intHiOrig = DoubleArray(numIntVars) { id ->
        intUpper[id]?.toDouble() ?: Double.POSITIVE_INFINITY
    }
    val intLoCur = DoubleArray(numIntVars) { id ->
        if (seed != null) maxOf(intLoOrig[id], seed.intLo[id]) else intLoOrig[id]
    }
    val intHiCur = DoubleArray(numIntVars) { id ->
        if (seed != null) minOf(intHiOrig[id], seed.intHi[id]) else intHiOrig[id]
    }
    var anyIntTightened = false
    for (id in 0 until numIntVars) {
        lo[numRealVars + id] = intLoCur[id]
        hi[numRealVars + id] = intHiCur[id]
        if (intLoCur[id] > intLoOrig[id] || intHiCur[id] < intHiOrig[id]) anyIntTightened = true
        if (intLoCur[id].isFinite() && intHiCur[id].isFinite() && intLoCur[id] > intHiCur[id]) {
            return NumericalFbbtResult.Infeasible
        }
    }

    var currentWave = IntArrayList(rows.size)
    var nextWave = IntArrayList(rows.size)
    val inNext = BooleanArray(rows.size)
    val coeffs = DoubleArray(maxRowLen)
    val termMin = DoubleArray(maxRowLen)

    fun markNextColumn(col: Int, skipRow: Int) {
        for (p in adj.colStart[col] until adj.colStart[col + 1]) {
            val r = adj.colRows[p]
            if (r != skipRow && !inNext[r]) {
                inNext[r] = true
                nextWave.add(r)
            }
        }
    }

    if (seed != null) {
        val inInitial = BooleanArray(rows.size)
        for (r in seed.pendingRows) {
            if (r in rows.indices && !inInitial[r]) {
                inInitial[r] = true
                currentWave.add(r)
            }
        }
        for (id in 0 until numIntVars) {
            if (intLoCur[id] > seed.intLo[id] || intHiCur[id] < seed.intHi[id]) {
                for (p in adj.colStart[numRealVars + id] until adj.colStart[numRealVars + id + 1]) {
                    val r = adj.colRows[p]
                    if (!inInitial[r]) {
                        inInitial[r] = true
                        currentWave.add(r)
                    }
                }
            }
        }
    } else {
        for (r in rows.indices) currentWave.add(r)
    }

    var work = 0L
    var stoppedWavePos = -1
    var interrupted = false
    try {
        for (wave in 0 until maxPasses) {
            if (currentWave.size == 0) break
            var idx = 0
            while (idx < currentWave.size) {
                if (work >= workBudget || stop()) {
                    stoppedWavePos = idx
                    interrupted = true
                    break
                }
                val rowIdx = currentWave[idx++]
                val row = rows[rowIdx]
                val k = row.columns.size
                if (k == 0) continue
                val exp = rowExponents?.getOrElse(rowIdx) { 0 } ?: 0
                if (exp == FBBT_SKIP_ROW_EXPONENT) continue
                work += k.toLong()
                stop.charge(k.toLong())
                val rhsApprox = row.rhs.toDouble()
                if (!rhsApprox.isFinite()) continue
                val absScale = if (exp == 0) 1.0 else 2.0.pow(-exp)
                if (!absScale.isFinite()) continue
                val absSlack = (absTolerance * absScale).nextUp()
                if (!absSlack.isFinite()) continue
                val rhsUp = (rhsApprox.nextUp() + absSlack).nextUp()
                if (!rhsUp.isFinite()) continue

                var minAct = 0.0
                var infCount = 0
                var infPos = -1
                var skipRow = false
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
                                if (intLoCur[id].isFinite() && intLoCur[id] > intHiCur[id]) {
                                    return NumericalFbbtResult.Infeasible
                                }
                                markNextColumn(c, rowIdx)
                            }
                        } else {
                            if (lo[c].isFinite() && lo[c] > newHi + absTolerance) {
                                return NumericalFbbtResult.Infeasible
                            }
                            val oldHi = hi[c]
                            val minMeaningful = if (oldHi.isFinite()) {
                                maxOf(absTolerance, 4.0 * UNIT_ROUNDOFF * abs(oldHi))
                            } else {
                                0.0
                            }
                            if (!oldHi.isFinite() || newHi < oldHi - minMeaningful) {
                                hi[c] = newHi
                                markNextColumn(c, rowIdx)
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
                                if (intHiCur[id].isFinite() && intLoCur[id] > intHiCur[id]) {
                                    return NumericalFbbtResult.Infeasible
                                }
                                markNextColumn(c, rowIdx)
                            }
                        } else {
                            if (hi[c].isFinite() && newLo > hi[c] + absTolerance) {
                                return NumericalFbbtResult.Infeasible
                            }
                            val oldLo = lo[c]
                            val minMeaningful = if (oldLo.isFinite()) {
                                maxOf(absTolerance, 4.0 * UNIT_ROUNDOFF * abs(oldLo))
                            } else {
                                0.0
                            }
                            if (!oldLo.isFinite() || newLo > oldLo + minMeaningful) {
                                lo[c] = newLo
                                markNextColumn(c, rowIdx)
                            }
                        }
                    }
                }
            }
            if (interrupted) break
            for (j in 0 until nextWave.size) inNext[nextWave[j]] = false
            val swap = currentWave
            currentWave = nextWave
            nextWave = swap
            nextWave.clear()
        }
    } finally {
        if (work > 0L) onWork(work)
    }

    val outSeed = if (captureSeed) {
        val pendingBound = if (interrupted && stoppedWavePos >= 0) {
            (currentWave.size - stoppedWavePos + nextWave.size).toLong()
        } else {
            0L
        }
        val seedBytes = (2L * numRealVars.toLong() + 2L * numIntVars.toLong()) * 8L +
            pendingBound * 4L + (if (pendingBound > 0L) rows.size.toLong() else 0L) + 128L
        if (!reserveAllocation(seedBytes)) {
            null
        } else {
            val pending = if (interrupted && stoppedWavePos >= 0) {
                val out = IntArrayList(currentWave.size - stoppedWavePos + nextWave.size)
                val seen = BooleanArray(rows.size)
                for (j in stoppedWavePos until currentWave.size) {
                    val r = currentWave[j]
                    if (!seen[r]) {
                        seen[r] = true
                        out.add(r)
                    }
                }
                for (j in 0 until nextWave.size) {
                    val r = nextWave[j]
                    if (!seen[r]) {
                        seen[r] = true
                        out.add(r)
                    }
                }
                out.toIntArray()
            } else {
                IntArray(0)
            }
            LinearFbbtSeed(
                realLo = lo.copyOf(numRealVars),
                realHi = hi.copyOf(numRealVars),
                intLo = intLoCur.copyOf(),
                intHi = intHiCur.copyOf(),
                pendingRows = pending,
            )
        }
    } else {
        null
    }

    if (!anyIntTightened) return NumericalFbbtResult.Tightened(intLower, intUpper, 0, outSeed)
    if (!reserveAllocation(2L * numIntVars.toLong() * 8L + 64L)) {
        return NumericalFbbtResult.Tightened(intLower, intUpper, 0, outSeed)
    }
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
    return NumericalFbbtResult.Tightened(outLower, outUpper, tightened, outSeed)
}

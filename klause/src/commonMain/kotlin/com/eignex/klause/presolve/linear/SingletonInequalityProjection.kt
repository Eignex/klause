package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.DEFAULT_PASS_WORK_WEIGHT
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.NO_SCALING_MAX_MAGNITUDE
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ONE
import kotlin.math.abs

// Fourier-Motzkin elimination of columns that occur in exactly one linear inequality and not in the objective:
// a*x + rest <=/>= b becomes rest <=/>= b - a*x_best with x pinned at the bound giving rest the most room.
// Pinning collapses the solution set, so solution-set-sensitive queries skip it. Values are gated to |v| < 2^31.
internal object SingletonInequalityProjection {

    private fun fitsHalfLong(v: Long): Boolean = v > -(1L shl 31) && v < (1L shl 31)

    fun projectOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveIntVars: Set<Int>,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        if (matrix.idleSince(cursor, empty = matrix.infeasible || matrix.numIntVars == 0, ints = true)) {
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED

        PresolveScan(control).use { scan ->
            val workWeight = DEFAULT_PASS_WORK_WEIGHT
            val occ = matrix.occurrences
            val steps = ArrayList<RebuildStep>()
            val eliminated = IntHashSet()
            val checked = BooleanArray(matrix.numIntVars)

            for (x in 0 until matrix.numIntVars) {
                scan.charge(workWeight)
                if (scan.poll()) break
                if (checked[x] || occ.intDegree(x) != 1 || x in objectiveIntVars || x in eliminated) continue
                val slots = matrix.liveIntSlots(x, scan)
                if (slots.size != 1) continue
                val slot = slots[0]
                val row = matrix.readRow(slot, scan) ?: continue
                if (!isSingleSidedIntInequality(row)) continue
                projectRowSingletons(
                    matrix, slot, row as MatrixRow.LongRow, objectiveIntVars, eliminated, checked, steps, scan,
                )
                if (scan.stopped) break
            }

            if (steps.isNotEmpty()) {
                // Reverse so later-eliminated columns rebuild before earlier QuotientValue steps read them.
                matrix.pushRebuild(SourceRebuilds(steps.asReversed()))
            }
            val interrupted = scan.stopped
            if (!interrupted) matrix.syncCursor(cursor)
            return MatrixPassResult(changed = steps.isNotEmpty(), interrupted = interrupted)
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList")
    private fun projectRowSingletons(
        matrix: PresolveMatrix,
        slot: Int,
        longRow: MatrixRow.LongRow,
        objectiveIntVars: Set<Int>,
        eliminated: IntHashSet,
        checked: BooleanArray,
        steps: MutableList<RebuildStep>,
        scan: PresolveScan,
    ) {
        val columns = matrix.columns
        val occ = matrix.occurrences
        val hasUpper = longRow.hasUpper
        val initialBound = if (hasUpper) longRow.upper else longRow.lower
        if (!fitsHalfLong(initialBound)) return

        val relaxesRows = columns.semantics.relaxesRows(0)
        val relTolPositive = relaxesRows && columns.relTolerance > 0.0
        val closedIdx = IntArrayList()
        val closedBest = LongArrayList()
        var openIdx = -1
        var allCoeffsFitHalfLong = true
        var rowMaxAbs = 0.0
        var nonCandMaxAbs = 0.0

        for (k in 0 until longRow.size) {
            scan.charge(DEFAULT_PASS_WORK_WEIGHT)
            if (scan.poll()) return
            val v = Term.intVar(longRow.refs[k])
            val a = longRow.coeffs[k]
            val absA = abs(a.toDouble())
            if (absA > rowMaxAbs) rowMaxAbs = absA
            if (!fitsHalfLong(a)) allCoeffsFitHalfLong = false

            if (occ.intDegree(v) != 1 || v in objectiveIntVars || v in eliminated) {
                if (absA > nonCandMaxAbs) nonCandMaxAbs = absA
                continue
            }
            checked[v] = true
            val validDomain = !(columns.isIntClosed(v) && columns.intLower(v) > columns.intUpper(v))
            if (a == 0L || !fitsHalfLong(a) || !validDomain) {
                if (absA > nonCandMaxAbs) nonCandMaxAbs = absA
                continue
            }
            val relaxesDown = hasUpper == (a > 0L)
            val relaxingSideOpen = if (relaxesDown) !columns.hasIntLower(v) else !columns.hasIntUpper(v)
            if (relaxingSideOpen) {
                if (openIdx < 0) openIdx = k
                if (absA > nonCandMaxAbs) nonCandMaxAbs = absA
                continue
            }
            val xBest = if (relaxesDown) columns.intLower(v) else columns.intUpper(v)
            // Shifting a nonzero bound changes relTolerance * |bound| on a relaxed row's tolerance band.
            if (!fitsHalfLong(xBest) || (xBest != 0L && relTolPositive)) {
                if (absA > nonCandMaxAbs) nonCandMaxAbs = absA
                continue
            }
            closedIdx.add(k)
            closedBest.add(xBest)
        }
        if (scan.stopped) return

        if (openIdx >= 0 && allCoeffsFitHalfLong) {
            projectOpenSingleton(matrix, slot, longRow, openIdx, initialBound, eliminated, steps, scan)
            return
        }
        if (closedIdx.size == 0) return

        var mustKeepIdx = -1
        if (relaxesRows && rowMaxAbs > NO_SCALING_MAX_MAGNITUDE && nonCandMaxAbs < rowMaxAbs) {
            for (j in closedIdx.size - 1 downTo 0) {
                val idx = closedIdx[j]
                if (abs(longRow.coeffs[idx].toDouble()) == rowMaxAbs) {
                    mustKeepIdx = idx
                    break
                }
            }
        }
        if (mustKeepIdx < 0 && closedIdx.size == longRow.size) {
            mustKeepIdx = closedIdx[closedIdx.size - 1]
        }

        val removed = BooleanArray(longRow.size)
        var removedCount = 0
        var shiftedBound = initialBound
        for (j in 0 until closedIdx.size) {
            val idx = closedIdx[j]
            if (idx == mustKeepIdx) continue
            if (!fitsHalfLong(shiftedBound)) break
            val x = Term.intVar(longRow.refs[idx])
            val a = longRow.coeffs[idx]
            val xBest = closedBest[j]
            shiftedBound -= a * xBest
            removed[idx] = true
            removedCount++
            steps.add(RebuildStep.AffineValue(x, xBest, IntArray(0), LongArray(0), 1L))
            eliminated.add(x)
        }
        if (removedCount == 0) return

        val remainingSize = longRow.size - removedCount
        val restRefs = IntArray(remainingSize)
        val restCoeffs = LongArray(remainingSize)
        var w = 0
        for (k in 0 until longRow.size) {
            if (removed[k]) continue
            restRefs[w] = longRow.refs[k]
            restCoeffs[w] = longRow.coeffs[k]
            w++
        }
        val replacement = MatrixRow.ofLong(
            refs = restRefs,
            coeffs = restCoeffs,
            hasLower = longRow.hasLower,
            lower = if (longRow.hasLower) shiftedBound else 0L,
            hasUpper = longRow.hasUpper,
            upper = if (longRow.hasUpper) shiftedBound else 0L,
        )
        matrix.replaceRow(slot, replacement, foldSingleVar = false, control = scan)
    }

    @Suppress("LongParameterList")
    private fun projectOpenSingleton(
        matrix: PresolveMatrix,
        slot: Int,
        longRow: MatrixRow.LongRow,
        openIdx: Int,
        bound: Long,
        eliminated: IntHashSet,
        steps: MutableList<RebuildStep>,
        scan: PresolveScan,
    ) {
        val columns = matrix.columns
        val x = Term.intVar(longRow.refs[openIdx])
        val a = longRow.coeffs[openIdx]
        val relaxesDown = longRow.hasUpper == (a > 0L)
        val restCount = longRow.size - 1
        val restVars = IntArray(restCount)
        val restCoeffs = LongArray(restCount)
        var w = 0
        for (k in 0 until longRow.size) {
            if (k == openIdx) continue
            restVars[w] = Term.intVar(longRow.refs[k])
            restCoeffs[w] = -longRow.coeffs[k]
            w++
        }
        val clamp = when {
            relaxesDown && columns.hasIntUpper(x) -> columns.intUpper(x)
            !relaxesDown && columns.hasIntLower(x) -> columns.intLower(x)
            else -> null
        }
        steps.add(RebuildStep.QuotientValue(x, bound, restVars, restCoeffs, a, relaxesDown, clamp))
        matrix.tombstone(slot, scan)
        eliminated.add(x)
    }

    private fun isSingleSidedIntInequality(row: MatrixRow): Boolean {
        if (row !is MatrixRow.LongRow) return false
        return row.isUnconditional && row.isIntOnly && row.size >= 2 &&
            !row.excluded && !row.lowerStrict && !row.upperStrict &&
            row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE &&
            (row.hasLower xor row.hasUpper)
    }
}

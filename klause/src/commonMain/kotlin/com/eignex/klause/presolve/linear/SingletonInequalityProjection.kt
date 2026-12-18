package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveOccurrenceIndex
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ONE

internal class SingletonProjectionResult(
    val changed: Boolean,
    val interrupted: Boolean,
)

// Fourier-Motzkin elimination of a column that occurs in exactly one linear inequality and not in the objective:
// a*x + rest <=/>= b becomes rest <=/>= b - a*x_best with x pinned at the bound giving rest the most room.
// Pinning collapses the solution set, so solution-set-sensitive queries skip it. Values are gated to |v| < 2^31.
internal object SingletonInequalityProjection {

    private const val PROJECTION_WORK_WEIGHT = 10L

    private fun fitsHalfLong(v: Long): Boolean = v > -(1L shl 31) && v < (1L shl 31)

    fun projectOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveIntVars: Set<Int>,
        control: ExecutionControl = ExecutionControl.Never,
    ): SingletonProjectionResult {
        if (matrix.infeasible || matrix.numIntVars == 0) {
            matrix.syncCursor(cursor)
            return SingletonProjectionResult(changed = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingIntCols(cursor)
        ) {
            return SingletonProjectionResult(changed = false, interrupted = false)
        }
        if (control()) return SingletonProjectionResult(changed = false, interrupted = true)

        PresolveScan(control).use { scan ->
            val columns = matrix.columns
            val occ = matrix.occurrences
            val steps = ArrayList<RebuildStep>()
            val eliminated = IntHashSet()

            for (x in 0 until matrix.numIntVars) {
                scan.charge(PROJECTION_WORK_WEIGHT)
                if (scan.poll()) break
                if (occ.intDegree(x) != 1 || x in objectiveIntVars || x in eliminated) continue
                val slots = matrix.liveIntSlots(x, scan)
                if (slots.size != 1) continue
                val slot = slots[0]
                val row = matrix.readRow(slot, scan) ?: continue
                if (!isSingleSidedIntInequality(row)) continue
                val longRow = row as MatrixRow.LongRow
                val bound = if (longRow.hasUpper) longRow.upper else longRow.lower
                if (!fitsHalfLong(bound)) continue
                val ix = longRow.indexOfRef(Term.ofIntVar(x))
                if (ix < 0) continue
                val a = longRow.coeffs[ix]
                if (a == 0L || !fitsHalfLong(a)) continue

                val relaxesDown = longRow.hasUpper == (a > 0L)
                val relaxingSideOpen = if (relaxesDown) !columns.hasIntLower(x) else !columns.hasIntUpper(x)
                val xBest = when {
                    relaxingSideOpen -> 0L
                    relaxesDown -> columns.intLower(x)
                    else -> columns.intUpper(x)
                }
                if (!fitsHalfLong(xBest)) continue
                if (columns.isIntClosed(x) && columns.intLower(x) > columns.intUpper(x)) continue
                // Shifting a nonzero bound changes relTolerance * |bound| on a relaxed row's tolerance band.
                if (!relaxingSideOpen && xBest != 0L &&
                    columns.semantics.relaxesRows(0) && columns.relTolerance > 0.0
                ) {
                    continue
                }

                val restCount = longRow.size - 1
                val restVars = IntArray(restCount)
                val restRefs = IntArray(restCount)
                val restCoeffs = LongArray(restCount)
                var w = 0
                var coeffFits = true
                for (k in 0 until longRow.size) {
                    scan.charge(PROJECTION_WORK_WEIGHT)
                    if (scan.poll()) {
                        coeffFits = false
                        break
                    }
                    if (k == ix) continue
                    val coefficient = longRow.coeffs[k]
                    if (relaxingSideOpen && !fitsHalfLong(coefficient)) {
                        coeffFits = false
                        break
                    }
                    restRefs[w] = longRow.refs[k]
                    restVars[w] = Term.intVar(longRow.refs[k])
                    restCoeffs[w] = if (relaxingSideOpen) -coefficient else coefficient
                    w++
                }
                if (scan.stopped) break
                if (!coeffFits) continue

                val step: RebuildStep
                if (relaxingSideOpen) {
                    val clamp = when {
                        relaxesDown && columns.hasIntUpper(x) -> columns.intUpper(x)
                        !relaxesDown && columns.hasIntLower(x) -> columns.intLower(x)
                        else -> null
                    }
                    step = RebuildStep.QuotientValue(x, bound, restVars, restCoeffs, a, relaxesDown, clamp)
                    matrix.tombstone(slot, scan)
                } else {
                    val shifted = bound - a * xBest
                    val replacement = MatrixRow.ofLong(
                        refs = restRefs,
                        coeffs = restCoeffs,
                        hasLower = longRow.hasLower,
                        lower = if (longRow.hasLower) shifted else 0L,
                        hasUpper = longRow.hasUpper,
                        upper = if (longRow.hasUpper) shifted else 0L,
                    )
                    step = RebuildStep.AffineValue(x, xBest, IntArray(0), LongArray(0), 1L)
                    matrix.replaceRow(slot, replacement, foldSingleVar = false, control = scan)
                }
                steps.add(step)
                eliminated.add(x)
            }

            if (steps.isNotEmpty()) {
                // Reverse so later-eliminated columns rebuild before earlier QuotientValue steps read them.
                matrix.pushRebuild(SourceRebuilds(steps.asReversed()))
            }
            val interrupted = scan.stopped
            if (!interrupted) matrix.syncCursor(cursor)
            return SingletonProjectionResult(changed = steps.isNotEmpty(), interrupted = interrupted)
        }
    }

    private fun isSingleSidedIntInequality(row: MatrixRow): Boolean {
        if (row !is MatrixRow.LongRow) return false
        return row.isUnconditional && row.isIntOnly && row.size >= 2 &&
            !row.excluded && !row.lowerStrict && !row.upperStrict &&
            row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE &&
            (row.hasLower xor row.hasUpper)
    }

    // Standalone finite entry point delegating to PresolveMatrix.
    @Suppress("UnusedParameter")
    fun project(
        problem: BakedProblem,
        objectiveIntVars: Set<Int>,
        cancellation: ExecutionControl = ExecutionControl.Never,
        index: PresolveOccurrenceIndex? = null,
    ): PassDelta {
        if (problem.numIntVars == 0 || cancellation()) return PassDelta()
        val matrix = PresolveMatrixCodec.loadFinite(problem, control = cancellation, foldSingleVar = false)
            ?: return PassDelta()
        val result = projectOnMatrix(matrix, matrix.newCursor(), objectiveIntVars, cancellation)
        if (!result.changed) return PassDelta()
        return extractSourceDelta(problem, matrix).asPassDelta(problem.rootIntDomainsInPlace)
    }

    // Standalone source entry point delegating to PresolveMatrix.
    @Suppress("UnusedParameter")
    fun projectSource(
        problem: Problem,
        objectiveIntVars: Set<Int>,
        cancellation: ExecutionControl = ExecutionControl.Never,
        index: PresolveOccurrenceIndex? = null,
    ): SourceDelta {
        if (problem.numIntVars == 0 || cancellation()) return SourceDelta()
        val matrix = PresolveMatrixCodec.load(problem, control = cancellation, foldSingleVar = false)
            ?: return SourceDelta()
        val result = projectOnMatrix(matrix, matrix.newCursor(), objectiveIntVars, cancellation)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, matrix)
    }

    private fun extractSourceDelta(problem: Problem, matrix: PresolveMatrix): SourceDelta {
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        for (slot in 0 until problem.factors.size) {
            if (!matrix.isLive(slot)) {
                dropped.add(slot)
                continue
            }
            val origin = matrix.originOrNull(slot)
            if (origin === problem.factors[slot] || matrix.factorOrNull(slot) === problem.factors[slot]) continue
            val row = matrix.rowOrNull(slot) ?: continue
            dropped.add(slot)
            added.addAll(PresolveMatrixCodec.materializeRow(row))
        }
        return SourceDelta(dropped.toIntArray(), added, rebuild = matrix.composedRebuilds())
    }
}

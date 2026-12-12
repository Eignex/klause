package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveOccurrenceIndex
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.equivalentLinear
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList

// Fourier-Motzkin elimination of a column that occurs in exactly one inequality and not in the objective:
// `a·x + rest ⟨≤/≥⟩ b` becomes `rest ⟨≤/≥⟩ b − a·x_best` with `x` pinned at the bound giving `rest` the most room.
// Pinning collapses the solution set, so solution-set-sensitive queries skip it. Values are gated to `|v| < 2³¹`.
internal object SingletonInequalityProjection {

    private const val PROJECTION_WORK_WEIGHT = 10L

    private class Interrupted : RuntimeException()

    private fun interface UniqueReader {
        fun hasOne(v: Int): Boolean
    }

    private class Projection {
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val steps = ArrayList<RebuildStep>()
        val eliminated = HashSet<Int>()
    }

    private fun visit(scan: ScanMeter, units: Long = 1L) {
        if (!scan.visit(PROJECTION_WORK_WEIGHT * units)) throw Interrupted()
    }

    private fun occurrences(problem: Problem, scan: ScanMeter): IntArray {
        val counts = IntArray(problem.numIntVars)
        for (factor in problem.factors) {
            visit(scan)
            for (variable in factor.intVars) {
                visit(scan)
                if (variable in counts.indices) counts[variable]++
            }
        }
        if (!scan.check()) throw Interrupted()
        return counts
    }

    private fun fitsHalfLong(v: Long): Boolean = v > -(1L shl 31) && v < (1L shl 31)

    fun project(
        problem: BakedProblem,
        objectiveIntVars: Set<Int>,
        cancellation: ExecutionControl = ExecutionControl.Never,
        index: PresolveOccurrenceIndex? = null,
    ): PassDelta = project(
        problem, ColumnRanges.of(problem.rootIntDomainsInPlace), objectiveIntVars, cancellation, index,
    ).asPassDelta(problem.rootIntDomainsInPlace)

    // An open best side means `x` can satisfy the row whatever `rest` is, so the row drops and `x` is rebuilt as
    // the extreme integer the row admits, inside its other side when closed. A column with an open side declares
    // no value set, so the rebuilt value cannot land in a hole.
    fun projectSource(
        problem: Problem,
        objectiveIntVars: Set<Int>,
        cancellation: ExecutionControl = ExecutionControl.Never,
        index: PresolveOccurrenceIndex? = null,
    ): SourceDelta = project(
        problem, ColumnRanges.of(problem.declaredIntDomains), objectiveIntVars, cancellation, index,
    )

    private fun project(
        problem: Problem,
        ranges: ColumnRanges,
        objectiveIntVars: Set<Int>,
        cancellation: ExecutionControl,
        index: PresolveOccurrenceIndex?,
    ): SourceDelta {
        val scan = ScanMeter(cancellation)
        val result = Projection()
        try {
            if (!scan.check()) return SourceDelta()
            val readers = if (index == null) {
                val counts = occurrences(problem, scan)
                UniqueReader { counts[it] == 1 }
            } else {
                UniqueReader { v -> index.hasOneIntReader(v) { visit(scan, it) } }
            }
            result.projectRows(problem, ranges, objectiveIntVars, readers, scan)
        } catch (_: Interrupted) {
            // Only rows published with their reconstruction survive an interrupted scan.
        } finally {
            scan.flush()
            if (scan.stopped) cancellation()
        }
        if (result.dropped.isEmpty()) return SourceDelta()
        return SourceDelta(result.dropped.toIntArray(), result.added, rebuild = SourceRebuilds(result.steps))
    }

    private fun Projection.projectRows(
        problem: Problem,
        ranges: ColumnRanges,
        objectiveIntVars: Set<Int>,
        readers: UniqueReader,
        scan: ScanMeter,
    ) {
        problem.factors.forEachIndexed { i, factor ->
            visit(scan)
            val f = factor.equivalentLinear { visit(scan) } ?: return@forEachIndexed
            if ((f.op != LinearOp.LE && f.op != LinearOp.GE) || f.vars.size < 2) return@forEachIndexed
            val row = f.integerConstants ?: return@forEachIndexed
            if (!fitsHalfLong(row.bound)) return@forEachIndexed
            val j = f.vars.indices.firstOrNull { k ->
                visit(scan)
                val x = f.vars[k]
                val coefficient = row.coeff(k)
                x !in objectiveIntVars && x !in eliminated && coefficient != 0L &&
                    fitsHalfLong(coefficient) && readers.hasOne(x)
            } ?: return@forEachIndexed
            val x = f.vars[j]
            val a = row.coeff(j)
            // Which side of x gives `rest` the most room: its lower side when shrinking `a·x` relaxes the row.
            val relaxesDown = (f.op == LinearOp.LE) == (a > 0L)
            val relaxingSideOpen = if (relaxesDown) !ranges.hasLower(x) else !ranges.hasUpper(x)
            val xBest = when {
                relaxingSideOpen -> 0L
                relaxesDown -> ranges.min(x)
                else -> ranges.max(x)
            }
            if (!fitsHalfLong(xBest)) return@forEachIndexed
            if (ranges.isClosed(x) && ranges.min(x) > ranges.max(x)) return@forEachIndexed
            val restVars = IntArray(f.vars.size - 1)
            val restCoeffs = LongArray(f.vars.size - 1)
            var w = 0
            for (k in f.vars.indices) {
                visit(scan)
                if (k != j) {
                    val coefficient = row.coeff(k)
                    if (relaxingSideOpen && !fitsHalfLong(coefficient)) return@forEachIndexed
                    restVars[w] = f.vars[k]
                    restCoeffs[w] = if (relaxingSideOpen) -coefficient else coefficient
                    w++
                }
            }
            val replacement: Factor?
            val step: RebuildStep
            if (relaxingSideOpen) {
                val clamp = when {
                    relaxesDown && ranges.hasUpper(x) -> ranges.max(x)
                    !relaxesDown && ranges.hasLower(x) -> ranges.min(x)
                    else -> null
                }
                replacement = null
                step = RebuildStep.QuotientValue(x, row.bound, restVars, restCoeffs, a, relaxesDown, clamp)
            } else {
                replacement = Linear(restCoeffs, restVars, f.op, row.bound - a * xBest)
                step = RebuildStep.AffineValue(x, xBest, IntArray(0), LongArray(0), 1L)
            }
            if (!scan.check()) throw Interrupted()
            dropped.add(i)
            if (replacement != null) added.add(replacement)
            steps.add(step)
            eliminated.add(x)
        }
        scan.check()
    }
}

package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact

internal class DualFixResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

// Dual fixing on PresolveMatrix: pins dominated integer and Boolean columns directly into matrix.columns
// (including Boolean cover column dominance via CoverColumnDominance), with zero private occurrence index.
//
// E. D. Andersen, K. D. Andersen, "Presolving in linear programming", Mathematical Programming 71, 1995,
// https://doi.org/10.1007/BF01586000.
internal object DominatedVariables {

    private const val SAFETY_VISIT_WORK = 8L

    fun fixOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveIntCoeffs: Map<Int, Long>,
        objectiveBoolCoeffs: Map<Int, Long>,
        control: ExecutionControl = ExecutionControl.Never,
    ): DualFixResult {
        if (matrix.infeasible) return DualFixResult(changed = false, infeasible = true, interrupted = false)
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingBoolCols(cursor) &&
            !matrix.changeLog.hasPendingIntCols(cursor)
        ) {
            return DualFixResult(changed = false, infeasible = false, interrupted = false)
        }
        if (control()) return DualFixResult(changed = false, infeasible = false, interrupted = true)

        val safety = ScanMeter(control).use { scan -> scanSafetyOnMatrix(matrix, scan, control) }
        if (control() || safety == null) {
            return DualFixResult(changed = false, infeasible = false, interrupted = true)
        }

        val columns = matrix.columns
        val occ = matrix.occurrences
        var changed = false

        for (v in 0 until matrix.numIntVars) {
            if (!safety.intEligible[v] || occ.intDegree(v) == 0) continue
            if (columns.isIntClosed(v) && columns.intLower(v) >= columns.intUpper(v)) continue
            val c = objectiveIntCoeffs[v] ?: 0L
            when {
                safety.downSafe[v] && c >= 0L && columns.hasIntLower(v) -> {
                    val target = columns.intLower(v)
                    if (matrix.tightenIntUpper(v, target, control)) changed = true
                }
                safety.upSafe[v] && c <= 0L && columns.hasIntUpper(v) -> {
                    val target = columns.intUpper(v)
                    if (matrix.tightenIntLower(v, target, control)) changed = true
                }
            }
            if (matrix.infeasible) {
                return DualFixResult(changed = true, infeasible = true, interrupted = false)
            }
        }

        for (b in 0 until matrix.numBoolVars) {
            if (!safety.boolEligible[b] || occ.boolDegree(b) == 0 || columns.isBoolPinned(b)) continue
            val c = objectiveBoolCoeffs[b] ?: 0L
            when {
                safety.trueSafe[b] && c <= 0L -> if (matrix.pinBool(b, true, control)) changed = true
                safety.falseSafe[b] && c >= 0L -> if (matrix.pinBool(b, false, control)) changed = true
            }
            if (matrix.infeasible) {
                return DualFixResult(changed = true, infeasible = true, interrupted = false)
            }
        }

        val coverResult = CoverColumnDominance.pinOnMatrix(matrix, objectiveBoolCoeffs, control)
        if (coverResult.changed) changed = true
        if (matrix.infeasible) {
            return DualFixResult(changed = true, infeasible = true, interrupted = false)
        }
        val interrupted = coverResult.interrupted
        if (!interrupted) matrix.syncCursor(cursor)
        return DualFixResult(changed = changed, infeasible = false, interrupted = interrupted)
    }

    // --- Standalone entry points delegating to PresolveMatrix ---

    @Suppress("UnusedParameter")
    fun fixDominatedVariables(
        problem: BakedProblem,
        objectiveIntCoeffs: Map<Int, Long>,
        objectiveBoolCoeffs: Map<Int, Long> = emptyMap(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        occurrences: PresolveOccurrenceIndex? = null,
    ): PassDelta {
        if (cancellation()) return PassDelta()
        val matrix = PresolveMatrixCodec.loadFinite(problem, control = ExecutionControl.Never, foldSingleVar = false)
            ?: return PassDelta()
        val result = fixOnMatrix(matrix, matrix.newCursor(), objectiveIntCoeffs, objectiveBoolCoeffs, cancellation)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        val root = problem.rootIntDomainsInPlace
        var domains: Array<IntDomain>? = null
        for (v in root.indices) {
            val next = matrix.columns.closedIntDomainOrNull(v) ?: continue
            val prev = root[v]
            if (next.min != prev.min || next.max != prev.max) {
                (domains ?: root.copyOf().also { domains = it })[v] = next
            }
        }
        val added = ArrayList<Factor>()
        for (b in 0 until matrix.numBoolVars) {
            if (matrix.columns.isNewlyPinnedBool(b)) {
                val value = checkNotNull(matrix.columns.boolValueOrNull(b))
                added.add(Clause(intArrayOf(Lit.make(b, value))))
            }
        }
        return PassDelta(addedFactors = added, domains = domains)
    }

    @Suppress("UnusedParameter")
    fun fixDominatedSourceVariables(
        problem: Problem,
        objectiveIntCoeffs: Map<Int, Long>,
        objectiveBoolCoeffs: Map<Int, Long> = emptyMap(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        occurrences: (() -> PresolveOccurrenceIndex?)? = null,
    ): SourceDelta {
        if (cancellation()) return SourceDelta()
        val matrix = PresolveMatrixCodec.load(problem, control = ExecutionControl.Never, foldSingleVar = false)
            ?: return SourceDelta()
        val result = fixOnMatrix(matrix, matrix.newCursor(), objectiveIntCoeffs, objectiveBoolCoeffs, cancellation)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        val bounds = problem.intBounds
        var tightening: IntBounds.Tightening? = null
        for (v in 0 until matrix.numIntVars) {
            if (matrix.columns.isIntFixed(v)) {
                val value = matrix.columns.intFixedValue(v)
                val already = bounds.hasLower(v) && bounds.hasUpper(v) &&
                    bounds.lower(v) == value && bounds.upper(v) == value
                if (!already) {
                    val target = tightening ?: bounds.tightening().also { tightening = it }
                    target.atLeast(v, value)
                    target.atMost(v, value)
                }
            }
        }
        val added = ArrayList<Factor>()
        for (b in 0 until matrix.numBoolVars) {
            if (matrix.columns.isNewlyPinnedBool(b)) {
                val value = checkNotNull(matrix.columns.boolValueOrNull(b))
                added.add(Clause(intArrayOf(Lit.make(b, value))))
            }
        }
        return SourceDelta(addedFactors = added, bounds = tightening?.build())
    }

    private class Safety(
        val downSafe: BooleanArray,
        val upSafe: BooleanArray,
        val intEligible: BooleanArray,
        val trueSafe: BooleanArray,
        val falseSafe: BooleanArray,
        val boolEligible: BooleanArray,
    )

    private fun scanSafetyOnMatrix(matrix: PresolveMatrix, scan: ScanMeter, control: ExecutionControl): Safety? {
        val safety = Safety(
            downSafe = BooleanArray(matrix.numIntVars) { true },
            upSafe = BooleanArray(matrix.numIntVars) { true },
            intEligible = BooleanArray(matrix.numIntVars) { true },
            trueSafe = BooleanArray(matrix.numBoolVars) { true },
            falseSafe = BooleanArray(matrix.numBoolVars) { true },
            boolEligible = BooleanArray(matrix.numBoolVars) { true },
        )
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!scan.visit(SAFETY_VISIT_WORK)) return null
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                PresolveMatrix.recordRowVisit(control, 1L)
                if (!scanMatrixRow(row, safety, scan)) return null
            } else {
                val factor = matrix.factorOrNull(slot) ?: continue
                if (!scanNonLinearFactor(factor, safety, scan)) return null
            }
        }
        return safety
    }

    private fun scanMatrixRow(row: MatrixRow, safety: Safety, scan: ScanMeter): Boolean {
        val longRow = row as? MatrixRow.LongRow
        val monotone = longRow != null && longRow.isUnconditional && !longRow.excluded &&
            !longRow.lowerStrict && !longRow.upperStrict &&
            longRow.lowerDivisor == BIG_ONE && longRow.upperDivisor == BIG_ONE &&
            !longRow.hasReals && (longRow.hasLower || longRow.hasUpper)
        if (!monotone) {
            for (k in 0 until row.size) {
                if (!scan.visit(SAFETY_VISIT_WORK)) return false
                val ref = row.refs[k]
                if (Term.isInt(ref)) safety.intEligible[Term.intVar(ref)] = false
                else if (Term.isBool(ref)) safety.boolEligible[Lit.variable(Term.lit(ref))] = false
            }
            if (!row.isUnconditional) {
                if (!scan.visit(SAFETY_VISIT_WORK)) return false
                safety.boolEligible[row.activator] = false
            }
            return true
        }
        val lowerVacuous = !longRow.hasLower ||
            (longRow.isBoolOnly && (isVacuousBoolSide(longRow, upper = false, scan) ?: return false))
        val upperVacuous = !longRow.hasUpper ||
            (longRow.isBoolOnly && (isVacuousBoolSide(longRow, upper = true, scan) ?: return false))
        for (k in 0 until longRow.size) {
            if (!scan.visit(SAFETY_VISIT_WORK)) return false
            val ref = longRow.refs[k]
            val a = longRow.coeffs[k]
            if (a == 0L) continue
            if (Term.isInt(ref)) {
                val v = Term.intVar(ref)
                if (!upperVacuous) {
                    if (a > 0L) safety.upSafe[v] = false else safety.downSafe[v] = false
                }
                if (!lowerVacuous) {
                    if (a > 0L) safety.downSafe[v] = false else safety.upSafe[v] = false
                }
            } else if (Term.isBool(ref)) {
                // MatrixRow canonicalizes Boolean refs to positive polarity.
                val b = Lit.variable(Term.lit(ref))
                if (!upperVacuous) {
                    if (a > 0L) safety.trueSafe[b] = false else safety.falseSafe[b] = false
                }
                if (!lowerVacuous) {
                    if (a > 0L) safety.falseSafe[b] = false else safety.trueSafe[b] = false
                }
            }
        }
        return true
    }

    private fun isVacuousBoolSide(row: MatrixRow.LongRow, upper: Boolean, scan: ScanMeter): Boolean? {
        var extreme = 0L
        try {
            for (k in 0 until row.size) {
                if (!scan.visit(SAFETY_VISIT_WORK)) return null
                val c = row.coeffs[k]
                if ((upper && c > 0L) || (!upper && c < 0L)) {
                    extreme = addExact(extreme, c)
                }
            }
        } catch (_: CheckedLongOverflowException) {
            return false
        }
        return if (upper) extreme <= row.upper else extreme >= row.lower
    }

    private fun scanNonLinearFactor(f: Factor, safety: Safety, scan: ScanMeter): Boolean {
        if (f is Clause) {
            for (lit in f.literals) {
                if (!scan.visit(SAFETY_VISIT_WORK)) return false
                val b = Lit.variable(lit)
                if (Lit.isPositive(lit)) safety.falseSafe[b] = false else safety.trueSafe[b] = false
            }
            return true
        }
        val rows = (f.linearForm as? LinearForm.Conjunction)?.rows
        if (rows == null || rows.isEmpty() ||
            rows.any { (it.relation != LinearOp.LE && it.relation != LinearOp.GE) || !it.isLongUnconditional }
        ) {
            for (v in f.intVars) {
                if (!scan.visit(SAFETY_VISIT_WORK)) return false
                safety.intEligible[v] = false
            }
            for (b in f.boolVars) {
                if (!scan.visit(SAFETY_VISIT_WORK)) return false
                safety.boolEligible[b] = false
            }
            return true
        }
        for (row in rows) {
            val vacuousBool = isVacuousBooleanLinearRow(row, scan) ?: return false
            for (i in 0 until row.size) {
                if (!scan.visit(SAFETY_VISIT_WORK)) return false
                val ref = row.ref(i)
                val a = row.coeff(i)
                if (a == 0L) continue
                if (Term.isInt(ref)) {
                    val v = Term.intVar(ref)
                    val loweringSafe = if (row.relation == LinearOp.LE) a > 0L else a < 0L
                    if (loweringSafe) safety.upSafe[v] = false else safety.downSafe[v] = false
                } else if (Term.isBool(ref) && !vacuousBool) {
                    val lit = Term.lit(ref)
                    val b = Lit.variable(lit)
                    val positive = (a > 0L) == Lit.isPositive(lit)
                    val riseUnsafe = row.relation == LinearOp.LE
                    if (riseUnsafe) {
                        (if (positive) safety.trueSafe else safety.falseSafe)[b] = false
                    } else {
                        (if (positive) safety.falseSafe else safety.trueSafe)[b] = false
                    }
                }
            }
        }
        return true
    }

    private fun isVacuousBooleanLinearRow(row: LinearRow, scan: ScanMeter): Boolean? {
        for (k in 0 until row.size) {
            if (!scan.visit(SAFETY_VISIT_WORK)) return null
            if (!Term.isBool(row.ref(k))) return false
        }
        val upper = row.relation == LinearOp.LE
        var extreme = 0L
        try {
            for (i in 0 until row.size) {
                if (!scan.visit(SAFETY_VISIT_WORK)) return null
                val c = row.coeff(i)
                if ((upper && c > 0L) || (!upper && c < 0L)) {
                    extreme = addExact(extreme, c)
                }
            }
        } catch (_: CheckedLongOverflowException) {
            return false
        }
        return if (upper) extreme <= row.bound else extreme >= row.bound
    }
}

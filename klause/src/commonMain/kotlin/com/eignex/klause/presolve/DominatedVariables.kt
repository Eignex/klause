package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact

// Dual fixing on PresolveMatrix: pins dominated integer and Boolean columns directly into matrix.columns
// (including Boolean cover column dominance via CoverColumnDominance), with zero private occurrence index.
//
// E. D. Andersen, K. D. Andersen, "Presolving in linear programming", Mathematical Programming 71, 1995,
// https://doi.org/10.1007/BF01586000.
internal object DominatedVariables {

    fun fixOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveIntCoeffs: Map<Int, Long>,
        objectiveBoolCoeffs: Map<Int, Long>,
        control: ExecutionControl = ExecutionControl.Never,
        coverResume: CoverDominanceResumeState = CoverDominanceResumeState(),
        objectiveRealCoeffs: DoubleArray? = null,
        allowRealReductions: Boolean = false,
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        val fixReals = allowRealReductions && matrix.numRealVars > 0 && matrix.columns.relaxesRows &&
            matrix.columns.relTolerance < 1.0
        if (matrix.numIntVars == 0 && matrix.numBoolVars == 0 && !fixReals) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }
        if (coverResume.nextBoolVar == 0 &&
            matrix.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = fixReals)
        ) {
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED

        val safety = ScanMeter(control).use { scan -> scanSafetyOnMatrix(matrix, scan, control, fixReals) }
        if (control() || safety == null) return MatrixPassResult.INTERRUPTED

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
            if (matrix.infeasible) return MatrixPassResult.REFUTED
        }

        for (b in 0 until matrix.numBoolVars) {
            if (!safety.boolEligible[b] || occ.boolDegree(b) == 0 || columns.isBoolPinned(b)) continue
            val c = objectiveBoolCoeffs[b] ?: 0L
            when {
                safety.trueSafe[b] && c <= 0L -> if (matrix.pinBool(b, true, control)) changed = true
                safety.falseSafe[b] && c >= 0L -> if (matrix.pinBool(b, false, control)) changed = true
            }
            if (matrix.infeasible) return MatrixPassResult.REFUTED
        }

        if (fixReals) {
            val activeObjective = matrix.objective
            for (r in 0 until matrix.numRealVars) {
                if (!safety.realEligible[r] || columns.isRealFixed(r) || columns.isRealEliminated(r)) continue
                val deg = occ.realDegree(r)
                val c = activeObjective?.realCoefficientValues?.getOrElse(r) { 0.0 }
                    ?: objectiveRealCoeffs?.getOrElse(r) { 0.0 }
                    ?: 0.0
                if (!c.isFinite()) continue
                val lo = columns.realLower(r)
                val hi = columns.realUpper(r)
                if (deg == 0) {
                    val target = when {
                        c > 0.0 && lo.isFinite() -> lo
                        c < 0.0 && hi.isFinite() -> hi
                        c == 0.0 && lo <= 0.0 && 0.0 <= hi -> 0.0
                        c == 0.0 && lo.isFinite() -> lo
                        c == 0.0 && hi.isFinite() -> hi
                        else -> Double.NaN
                    }
                    if (target.isFinite()) {
                        if (matrix.tightenRealLower(r, target, control)) changed = true
                        if (!matrix.infeasible && matrix.tightenRealUpper(r, target, control)) changed = true
                    }
                } else {
                    when {
                        safety.realDownSafe[r] && c >= 0.0 && lo.isFinite() ->
                            if (matrix.tightenRealUpper(r, lo, control)) changed = true
                        safety.realUpSafe[r] && c <= 0.0 && hi.isFinite() ->
                            if (matrix.tightenRealLower(r, hi, control)) changed = true
                    }
                }
                if (matrix.infeasible) return MatrixPassResult.REFUTED
            }
        }

        var interrupted = false
        if (matrix.numBoolVars > 0) {
            val coverResult = CoverColumnDominance.pinOnMatrix(matrix, objectiveBoolCoeffs, control, coverResume)
            if (coverResult.changed) changed = true
            if (matrix.infeasible) return MatrixPassResult.REFUTED
            interrupted = coverResult.interrupted
        }
        if (!interrupted) matrix.syncCursor(cursor)
        return MatrixPassResult(changed = changed, interrupted = interrupted)
    }

    private class Safety(
        val downSafe: BooleanArray,
        val upSafe: BooleanArray,
        val intEligible: BooleanArray,
        val trueSafe: BooleanArray,
        val falseSafe: BooleanArray,
        val boolEligible: BooleanArray,
        val realDownSafe: BooleanArray,
        val realUpSafe: BooleanArray,
        val realEligible: BooleanArray,
    )

    private fun scanSafetyOnMatrix(
        matrix: PresolveMatrix,
        scan: ScanMeter,
        control: ExecutionControl,
        fixReals: Boolean,
    ): Safety? {
        val visitWork = DOMINANCE_SAFETY_VISIT_WORK
        val nReal = if (fixReals) matrix.numRealVars else 0
        val safety = Safety(
            downSafe = BooleanArray(matrix.numIntVars) { true },
            upSafe = BooleanArray(matrix.numIntVars) { true },
            intEligible = BooleanArray(matrix.numIntVars) { true },
            trueSafe = BooleanArray(matrix.numBoolVars) { true },
            falseSafe = BooleanArray(matrix.numBoolVars) { true },
            boolEligible = BooleanArray(matrix.numBoolVars) { true },
            realDownSafe = BooleanArray(nReal) { true },
            realUpSafe = BooleanArray(nReal) { true },
            realEligible = BooleanArray(nReal) { true },
        )
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!scan.visit(visitWork)) return null
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                PresolveMatrix.recordRowVisit(control, 1L)
                if (!scanMatrixRow(row, safety, scan, visitWork, fixReals)) return null
            } else {
                val factor = matrix.factorOrNull(slot) ?: continue
                if (!scanNonLinearFactor(factor, safety, scan, visitWork, fixReals)) return null
            }
        }
        return safety
    }

    private fun scanMatrixRow(
        row: MatrixRow,
        safety: Safety,
        scan: ScanMeter,
        visitWork: Long,
        fixReals: Boolean,
    ): Boolean {
        val longRow = row as? MatrixRow.LongRow
        val monotoneDiscrete = longRow != null && longRow.isUnconditional && !longRow.excluded &&
            !longRow.lowerStrict && !longRow.upperStrict &&
            longRow.lowerDivisor == BIG_ONE && longRow.upperDivisor == BIG_ONE &&
            !longRow.hasReals && (longRow.hasLower || longRow.hasUpper)
        if (monotoneDiscrete) {
            val lowerVacuous = !longRow.hasLower ||
                (longRow.isBoolOnly && (isVacuousBoolSide(longRow, upper = false, scan, visitWork) ?: return false))
            val upperVacuous = !longRow.hasUpper ||
                (longRow.isBoolOnly && (isVacuousBoolSide(longRow, upper = true, scan, visitWork) ?: return false))
            for (k in 0 until longRow.size) {
                if (!scan.visit(visitWork)) return false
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
        val monotoneReal = fixReals && row.hasReals && row.isUnconditional && !row.excluded &&
            !row.lowerStrict && !row.upperStrict && (row.hasLower || row.hasUpper) &&
            (row is MatrixRow.DoubleRow || (row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE))
        val dbl = if (monotoneReal) row.inDoubles() else null
        for (k in 0 until row.size) {
            if (!scan.visit(visitWork)) return false
            val ref = row.refs[k]
            when {
                Term.isInt(ref) -> safety.intEligible[Term.intVar(ref)] = false
                Term.isBool(ref) -> safety.boolEligible[Lit.variable(Term.lit(ref))] = false
                fixReals -> {
                    val r = Term.realVar(ref)
                    if (dbl == null) {
                        safety.realEligible[r] = false
                    } else {
                        val a = dbl.coeffs[k]
                        if (!a.isFinite()) {
                            safety.realEligible[r] = false
                        } else if (a != 0.0) {
                            if (row.hasUpper) {
                                if (a > 0.0) safety.realUpSafe[r] = false else safety.realDownSafe[r] = false
                            }
                            if (row.hasLower) {
                                if (a > 0.0) safety.realDownSafe[r] = false else safety.realUpSafe[r] = false
                            }
                        }
                    }
                }
            }
        }
        if (!row.isUnconditional) {
            if (!scan.visit(visitWork)) return false
            safety.boolEligible[row.activator] = false
        }
        return true
    }

    private fun isVacuousBoolSide(
        row: MatrixRow.LongRow,
        upper: Boolean,
        scan: ScanMeter,
        visitWork: Long,
    ): Boolean? {
        var extreme = 0L
        try {
            for (k in 0 until row.size) {
                if (!scan.visit(visitWork)) return null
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

    private fun scanNonLinearFactor(
        f: Factor,
        safety: Safety,
        scan: ScanMeter,
        visitWork: Long,
        fixReals: Boolean,
    ): Boolean {
        if (fixReals) {
            for (r in f.variables.reals) {
                if (!scan.visit(visitWork)) return false
                safety.realEligible[r] = false
            }
        }
        if (f is Clause) {
            for (lit in f.literals) {
                if (!scan.visit(visitWork)) return false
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
                if (!scan.visit(visitWork)) return false
                safety.intEligible[v] = false
            }
            for (b in f.boolVars) {
                if (!scan.visit(visitWork)) return false
                safety.boolEligible[b] = false
            }
            return true
        }
        for (row in rows) {
            val vacuousBool = isVacuousBooleanLinearRow(row, scan, visitWork) ?: return false
            for (i in 0 until row.size) {
                if (!scan.visit(visitWork)) return false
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

    private fun isVacuousBooleanLinearRow(row: LinearRow, scan: ScanMeter, visitWork: Long): Boolean? {
        for (k in 0 until row.size) {
            if (!scan.visit(visitWork)) return null
            if (!Term.isBool(row.ref(k))) return false
        }
        val upper = row.relation == LinearOp.LE
        var extreme = 0L
        try {
            for (i in 0 until row.size) {
                if (!scan.visit(visitWork)) return null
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

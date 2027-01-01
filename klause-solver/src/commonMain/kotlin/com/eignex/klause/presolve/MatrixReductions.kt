package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl

// A subsumption or self-subsumption depends on exactly two immutable clauses. Replaying in
// derivation order also checks chains where the witness was shortened by an earlier edit.
internal class ClauseEdit(
    private val slot: Int,
    private val before: Clause,
    private val support: Int,
    private val witness: Clause,
    private val after: Clause?,
) {
    fun apply(matrix: PresolveMatrix, token: ExecutionControl): Boolean {
        if (matrix.factorOrNull(slot) !== before || matrix.factorOrNull(support) !== witness) return false
        if (after == null) {
            matrix.tombstone(slot, token)
        } else {
            if (after.literals.size == 1) {
                val lit = after.literals[0]
                matrix.pinBool(Lit.variable(lit), Lit.isPositive(lit), token)
            }
            matrix.replaceFactor(slot, after, token)
        }
        return true
    }
}

// Rebase only the independently justified part of an out-of-date result. No objective offsets,
// reconstruction instructions, eliminations or symmetry choices can escape a stale version.
internal class MatrixReductions(
    private val pass: PresolvePass,
    private val input: PresolveMatrix,
    private val output: PresolveMatrix,
) {
    var fullyApplied = false
        private set
    var merged = 0
        private set
    var conflicts = 0
        private set

    fun replay(current: PresolveMatrix, sameCoordinates: Boolean, token: ExecutionControl): PresolveMatrix? {
        val clauses = output.clauseEdits
        val sweep = pass == PresolvePass.STRENGTHEN_COEFFICIENTS || pass == PresolvePass.REDUCE_DIOPHANTINE
        val deductions = sameCoordinates && pass.preservesSolutionSet && !output.columns.intColumnsWidened &&
            output.numBoolVars == input.numBoolVars
        val cursor = input.syncedCursor()
        val log = output.changeLog
        val bounds = deductions && (log.hasPendingBoolCols(cursor) || log.hasPendingIntCols(cursor) ||
            log.hasPendingRealCols(cursor))
        val rows = deductions && sweep && log.hasPendingSlots(cursor) && !output.columns.relaxesRows
        if (!bounds && !rows && clauses.isNullOrEmpty()) return null
        val target = current.fork(token) ?: return null
        if (bounds && !intersect(target, cursor, token)) return null
        if (target.infeasible) return target
        var covered = !log.hasPendingSlots(cursor) || !clauses.isNullOrEmpty()
        if (rows) {
            covered = true
            // The sweep proves each unconditional integral row equivalent under its final domains.
            // Those domains have been intersected above. A different row identity loses that proof.
            val modified = output.drainChangedSlotIds(cursor, token) ?: return null
            for (slot in modified) {
                if (token()) return null
                val row = input.rowOrNull(slot)
                if (row !is MatrixRow.LongRow || !row.isUnconditional || row.realCount != 0) {
                    covered = false
                    continue
                }
                if (target.rowOrNull(slot) !== row) {
                    conflicts++
                    continue
                }
                val next = output.rowOrNull(slot)
                if (next === row) continue
                if (!output.isLive(slot)) {
                    target.tombstone(slot, token)
                } else if (next != null) {
                    target.replaceRow(
                        slot, next, foldSingleVar = false, control = token, origin = output.originOrNull(slot),
                    )
                } else {
                    covered = false
                    continue
                }
                merged++
            }
        }
        for (edit in clauses.orEmpty()) {
            if (token()) return null
            token.charge(1L)
            if (edit.apply(target, token)) merged++ else conflicts++
            if (target.infeasible) break
        }
        // Intersecting with an already tighter domain can cover an edit without a new publication.
        fullyApplied = deductions && covered && conflicts == 0 && !output.hasNewRebuildSince(input) &&
            output.objective === input.objective && !token()
        return target.takeIf { merged > 0 || it.infeasible }
    }

    private fun intersect(target: PresolveMatrix, cursor: MatrixChangeCursor, token: ExecutionControl): Boolean {
        val cols = output.columns
        for (v in output.drainChangedBoolCols(cursor, token) ?: return false) {
            if (token()) return false
            val value = cols.boolValueOrNull(v) ?: continue
            if (target.pinBool(v, value, token)) merged++
            if (target.infeasible) return true
        }
        for (v in output.drainChangedIntCols(cursor, token) ?: return false) {
            if (token()) return false
            val domain = cols.intDomainOrNull(v)
            if (domain != null) {
                if (target.restrictIntDomain(v, domain, token)) merged++
            } else {
                if (cols.hasIntLower(v) && target.tightenIntLower(v, cols.intLower(v), token)) merged++
                if (cols.hasIntUpper(v) && target.tightenIntUpper(v, cols.intUpper(v), token)) merged++
            }
            if (target.infeasible) return true
        }
        for (v in output.drainChangedRealCols(cursor, token) ?: return false) {
            if (token()) return false
            if (target.tightenRealLower(v, cols.realLower(v), token)) merged++
            if (target.tightenRealUpper(v, cols.realUpper(v), token)) merged++
            if (target.infeasible) return true
        }
        return true
    }
}

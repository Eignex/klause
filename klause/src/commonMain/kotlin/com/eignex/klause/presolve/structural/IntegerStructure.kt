package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.appendConjunction
import com.eignex.klause.presolve.BinaryColumnSubstitution
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

// Recognize whole groups before local reductions erase individual premises. Each rewrite
// preserves every column and is independent of the order in which the source posted its rows.
internal class IntegerStructure private constructor(
    private val matrix: PresolveMatrix,
    private val scan: PresolveScan,
) {
    private val distinct = AffineDistinctness()
    private val channels = MutableIntIntMap()
    private val sums = IntArrayList()

    private fun recover(): Boolean {
        for (slot in 0 until matrix.slotCount) {
            scan.charge(1)
            if (scan.poll()) return false
            val row = matrix.rowOrNull(slot) as? MatrixRow.LongRow ?: continue
            if (!row.isIntOnly || row.lowerStrict || row.upperStrict ||
                row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE
            ) continue
            if (row.excluded && row.isUnconditional && row.size == 2) {
                if (row.refs.all { matrix.columns.isIntClosed(Term.intVar(it)) }) distinct.record(row, slot)
            } else if (matrix.numBoolVars > 0 && !matrix.columns.semantics.relaxesRows(0)) {
                recordChannelOrSum(row, slot)
            }
        }
        val groups = distinct.groups(scan)
        if (scan.poll() || (groups.isEmpty() && (channels.isEmpty() || sums.isEmpty()))) return false
        return matrix.runTransaction(scan) {
            for (group in groups) if (!replaceGroup(group)) return false
            var changed = groups.isNotEmpty()
            if (!channels.isEmpty()) {
                for (i in 0 until sums.size) {
                    if (scan.poll()) return false
                    if (replaceSum(sums[i])) changed = true
                }
            }
            if (scan()) return false
            changed
        } ?: false
    }

    private fun recordChannelOrSum(row: MatrixRow.LongRow, slot: Int) {
        val literal = BinaryColumnSubstitution.binaryChannelLiteral(row)
        if (literal != Lit.NONE) {
            val v = Term.intVar(row.ref(0))
            val columns = matrix.columns
            if (!matrix.isImplied(slot) && columns.isIntClosed(v) &&
                columns.intLower(v) == 0L && columns.intUpper(v) == 1L
            ) channels.put(v, literal)
        } else if (row.size > 0 && row.hasUpper && row.upper <= 0L && !row.excluded &&
            (!row.hasLower || row.lower == row.upper)
        ) sums.add(slot)
    }

    private fun replaceGroup(group: AffineDistinctGroup): Boolean {
        val operands = group.vars.indices.map { index ->
            scan.charge(1)
            if (scan.poll()) return false
            AllDifferent.Operand(
                intArrayOf(Term.ofIntVar(group.vars[index])),
                listOf(BigFraction.ONE),
                BigFraction.ofLong(group.offsets[index]),
            )
        }
        val implied = group.sourceRows.all {
            if (scan.poll()) return false
            matrix.isImplied(it)
        }
        matrix.addFactor(AllDifferent(operands), implied = implied, control = scan)
        for (slot in group.sourceRows) {
            if (scan.poll()) return false
            matrix.tombstone(slot, scan)
        }
        return true
    }

    // Only the sum is replaced. The channel stays live for other readers, including the objective.
    private fun replaceSum(slot: Int): Boolean {
        val row = matrix.rowOrNull(slot) as MatrixRow.LongRow
        val zeros = LinkedHashSet<Int>()
        for (i in row.refs.indices) {
            scan.charge(1)
            if (scan.poll() || row.coeffs[i] <= 0L) return false
            val literal = channels.getOrDefault(Term.intVar(row.ref(i)), Lit.NONE)
            if (literal == Lit.NONE) return false
            zeros.add(Lit.negate(literal))
        }
        val implied = matrix.isImplied(slot)
        fun post(clause: Clause) {
            matrix.addFactor(clause, implied = implied, control = scan)
        }
        when {
            row.upper < 0 && row.isUnconditional -> matrix.markInfeasible()
            row.upper < 0 -> post(Clause(intArrayOf(Lit.make(row.activator, false))))
            row.isUnconditional -> for (literal in zeros) {
                if (scan.poll()) return false
                post(Clause(intArrayOf(literal)))
            }
            else -> appendConjunction(zeros.toList(), Lit.make(row.activator, true)) {
                if (scan.poll()) return false
                post(it)
            }
        }
        matrix.tombstone(slot, scan)
        return true
    }

    companion object {
        fun recover(matrix: PresolveMatrix, control: ExecutionControl): MatrixPassResult {
            val scan = PresolveScan(control)
            val changed = scan.use { IntegerStructure(matrix, scan).recover() }
            return MatrixPassResult(changed, matrix.infeasible, scan.stopped)
        }
    }
}

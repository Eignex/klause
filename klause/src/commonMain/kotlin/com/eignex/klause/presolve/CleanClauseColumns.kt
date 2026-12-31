package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkCursor
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList

// The Booleans clause elimination may remove: objective-free, occurring only in clean all-Boolean clauses, and not
// pinned without a covering unit clause. Collecting them tombstones every tautological clean clause.
internal class CleanClauseColumns(val eligible: BooleanArray, val clauseSlots: IntArray)

// Keep a suspended scan and its finished columns on the same sweep. Its own edits are already reflected in eligibility.
internal open class ClauseSweepResume : SweepResume() {
    private val scan = ResumablePassWork<CleanClauseColumns>()
    private var protectedBools: Set<Int> = emptySet()
    private var cached: CleanClauseColumns? = null
    private var sliceChanged = false

    override val hasPending: Boolean get() = super.hasPending || scan.hasPending

    override fun clear() {
        super.clear()
        scan.clear()
        protectedBools = emptySet()
        cached = null
    }

    inline fun eliminate(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int>,
        control: ExecutionControl,
        order: (CleanClauseColumns) -> IntArray?,
        visit: (CandidateSweep, BooleanArray, GenerationMarks, ArrayList<RebuildStep>) -> Boolean,
    ): MatrixPassResult {
        matrix.resultWithoutPass(
            cursor, control, empty = matrix.numBoolVars == 0, bools = true, resuming = hasPending,
        )?.let { return it }

        val columns = columns(matrix, objectiveBoolVars, control)
            ?: return MatrixPassResult(changed = sliceChanged, interrupted = true)
        val sweep = begin(matrix, bools = true) {
            order(columns) ?: run {
                scan.sync(matrix)
                return MatrixPassResult(changed = sliceChanged, interrupted = true)
            }
        }
        if (sliceChanged) sweep.markChanged()

        val steps = ArrayList<RebuildStep>()
        val completed = visit(sweep, columns.eligible, GenerationMarks(2 * matrix.numBoolVars), steps)
        // Each recovery may read a variable eliminated later in the same sweep.
        if (steps.isNotEmpty()) matrix.pushRebuild(SourceRebuilds(steps.asReversed()))
        if (matrix.infeasible) {
            clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.REFUTED
        }
        val result = end(matrix, cursor, sweep, completed && !control())
        if (result.interrupted) scan.sync(matrix)
        return result
    }

    private fun columns(
        matrix: PresolveMatrix,
        objectiveBoolVars: Set<Int>,
        control: ExecutionControl,
    ): CleanClauseColumns? {
        sliceChanged = false
        if (protectedBools != objectiveBoolVars || !scan.unchangedSinceStop(matrix, bools = true)) {
            scan.clear()
            protectedBools = objectiveBoolVars.toSet()
            cached = null
        }
        cached?.let { return it }
        val result = scan.advance(matrix, control, bools = true) { currentControl ->
            val nb = matrix.numBoolVars
            val eligible = BooleanArray(nb) { v -> v !in objectiveBoolVars && matrix.occurrences.boolDegree(v) > 0 }
            val clauseSlots = IntArrayList()
            var processed = 0
            for (slot in 0 until matrix.slotCount) {
                val active = currentControl()
                active.charge(DEFAULT_PASS_WORK_WEIGHT)
                if (matrix.isLive(slot) && matrix.visitClauseScopeSlot(slot, nb, eligible, clauseSlots, active)) {
                    sliceChanged = true
                }
                processed++
                val pollDue = (processed and CLAUSE_SCAN_POLL_MASK) == 0 || active.accounting != null
                if (pollDue && active()) {
                    processed = 0
                    pauseAt(0L)
                }
            }
            if (processed > 0 && currentControl()()) pauseAt(0L)
            verifyPinnedUnitClauses(matrix, nb, eligible, currentControl)
            CleanClauseColumns(eligible, clauseSlots.toIntArray())
        } ?: return null
        cached = result
        return if (control()) null else result
    }
}

private fun PresolveMatrix.visitClauseScopeSlot(
    slot: Int,
    nb: Int,
    eligible: BooleanArray,
    clauseSlots: IntArrayList,
    control: ExecutionControl,
): Boolean {
    val row = rowOrNull(slot)
    if (row != null) {
        if (row.activator != LinearRow.ALWAYS && row.activator < nb) eligible[row.activator] = false
        if (row.hasBools) {
            for (k in 0 until row.size) {
                val ref = row.refs[k]
                if (Term.isBool(ref)) {
                    val v = Lit.variable(Term.lit(ref))
                    if (v < nb) eligible[v] = false
                }
            }
        }
        return false
    }
    val factor = factorOrNull(slot) ?: return false
    if (factor !is Clause || factor.literals.any { Lit.variable(it) >= nb }) {
        for (v in factor.boolVars) if (v in 0 until nb) eligible[v] = false
        return false
    }
    if (factor.tautological) {
        tombstone(slot, control)
        return true
    }
    clauseSlots.add(slot)
    return false
}

private suspend fun WorkCursor<*>.verifyPinnedUnitClauses(
    matrix: PresolveMatrix,
    nb: Int,
    eligible: BooleanArray,
    currentControl: () -> ExecutionControl,
) {
    var processed = 0
    for (v in 0 until nb) {
        if (!eligible[v]) continue
        val pin = matrix.columns.boolValueOrNull(v) ?: continue
        val expectedLit = Lit.make(v, pin)
        val list = matrix.occurrences.prepareBoolSlotList(v, matrix)
        if (list != null) currentControl().charge(1L)
        var hasUnit = false
        if (list != null) {
            for (i in 0 until list.size) {
                val active = currentControl()
                active.charge(1L)
                val s = list[i]
                if (matrix.isLive(s)) {
                    val c = matrix.factorOrNull(s) as? Clause
                    if (c != null && c.literals.size == 1 && c.literals[0] == expectedLit) {
                        hasUnit = true
                        break
                    }
                }
                processed++
                val pollDue = (processed and CLAUSE_SCAN_POLL_MASK) == 0 || active.accounting != null
                if (pollDue && active()) {
                    processed = 0
                    pauseAt(0L)
                }
            }
        }
        if (!hasUnit) eligible[v] = false
        val active = currentControl()
        if (active.accounting != null && active()) {
            processed = 0
            pauseAt(0L)
        }
    }
}

// BCE checks its slice after every charge. Only a worker with bounded polling may defer a live
// deadline check, and only until the next checkpoint or the publication of a repair.
internal class ClauseWork(private val control: ExecutionControl, pollEveryMeteredVisit: Boolean) {
    private val metered = pollEveryMeteredVisit && control.accounting != null
    private val scan = if (metered && control.stopPolling != null && !control.workScheduled &&
        control.admission?.quotaOwner is PresolveBudget
    ) PresolveScan(control) else null
    private val meter = scan ?: control
    private var visits = 0
    var stopped = false
        private set

    fun visit(): Boolean {
        if (stopped) return false
        visits++
        meter.charge(DEFAULT_PASS_WORK_WEIGHT)
        if (metered || (visits and CLAUSE_SCAN_POLL_MASK) == 0) stopped = scan?.poll() ?: control()
        return !stopped
    }

    fun canCommit(): Boolean {
        if (scan != null) stopped = scan.isCancelled()
        return !stopped
    }
}

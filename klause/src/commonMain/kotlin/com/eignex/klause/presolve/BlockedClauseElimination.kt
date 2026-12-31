package com.eignex.klause.presolve

import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.GenerationMarks
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

// Blocked-clause elimination over the pure-SAT part of the model. A clause `C` is blocked on its literal `ℓ`
// when every resolvent of `C` on `var(ℓ)` is a tautology. A blocked clause is satisfiability-redundant;
// if a reduced solution falsifies `C`, setting `ℓ` true repairs it without breaking any clause containing
// `¬ℓ`. The blocking variable must be objective-free and occur only in clean all-Boolean clauses,
// so the repair affects nothing else. Satisfiability-preserving, not solution-set preserving.
// M. Järvisalo, A. Biere, M. Heule, "Blocked clause elimination", TACAS 2010,
// https://doi.org/10.1007/978-3-642-12002-2_10.
internal object BlockedClauseElimination {

    // Blocked-clause elimination directly on PresolveMatrix + MatrixOccurrenceIndex + MatrixChangeCursor.
    // Tombstones blocked Clause slots over pure-SAT Boolean variables and pushes RebuildStep.RepairClause
    // in reverse elimination order.
    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
        resume: ClauseSweepResume = ClauseSweepResume(),
        execution: MatrixExecution? = null,
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult.UNCHANGED
        matrix.resultWithoutPass(
            cursor, control, empty = matrix.numBoolVars == 0, bools = true, resuming = resume.hasPending,
        )?.let { return it }

        val scope = matrix.cleanClauseColumns(objectiveBoolVars, DEFAULT_PASS_WORK_WEIGHT, control, resume.columns)
        if (scope.interrupted) return MatrixPassResult(changed = scope.changed, interrupted = true)
        val sweep = resume.begin(matrix, bools = true) { scope.clauseSlots }
        if (scope.changed) sweep.markChanged()

        val removed = ArrayList<Blocked>()
        fun visit(workers: MatrixWorkers?): Boolean {
            val batch = MatrixReadBatch(matrix, workers)
            val marks = GenerationMarks(2 * matrix.numBoolVars)
            val work = ClauseWork(control, pollEveryMeteredVisit = true)
            val parallel = workers?.let { ClauseBatch(matrix, it, scope.eligible, resume.columns.maxClauseSize) }
            return sweep.visitRanges { start, end ->
                var next = start
                while (parallel != null && next < end) {
                    val limit = parallel.prepare(next, end, sweep.order, batch)
                    if (limit == next) break
                    if (!parallel.check(batch, sweep.order, next, limit)) return@visitRanges next
                    var index = next
                    next = batch.scan(
                        next, limit,
                        slotAt = {
                            index = it
                            sweep.order[it]
                        },
                        canStart = { !control() }, stopped = { work.stopped },
                        analyze = { slot ->
                            val literals = clauseLiterals(slot) ?: return@scan null
                            if (parallel.deferred(index)) {
                                checkClause(matrix, slot, scope.eligible, marks, work, control)
                            } else {
                                parallel.result(index, literals)
                            }
                        },
                        commit = { slot, blocked -> matrix.remove(slot, blocked, control, removed, sweep) },
                    )
                    parallel.published()
                    if (next != limit) return@visitRanges next
                }
                batch.scan(
                    next, end, slotAt = { sweep.order[it] },
                    canStart = { !control() }, stopped = { work.stopped },
                    analyze = { slot -> checkClause(matrix, slot, scope.eligible, marks, work, control) },
                    commit = { slot, blocked -> matrix.remove(slot, blocked, control, removed, sweep) },
                )
            }
        }
        val completed = try {
            execution?.run(control, matrix.tuning, sweep.order.size, ::visit) ?: visit(null)
        } finally {
            if (removed.isNotEmpty()) matrix.pushRebuild(removed.asRebuilds())
        }
        val result = resume.end(matrix, cursor, sweep, completed && !control())
        if (result.interrupted) resume.columns.acknowledgeOwnEdits(matrix)
        return result
    }

    private fun PresolveMatrix.remove(
        slot: Int,
        blocked: Blocked,
        control: ExecutionControl,
        removed: MutableList<Blocked>,
        sweep: CandidateSweep,
    ) {
        tombstone(slot, control)
        if (blocked.clause.size == 1) markBoolEliminated(Lit.variable(blocked.blockingLit))
        removed.add(blocked)
        sweep.markChanged()
    }

    private fun MatrixReadBatch.checkClause(
        matrix: PresolveMatrix,
        slot: Int,
        eligible: BooleanArray,
        marks: GenerationMarks,
        work: ClauseWork,
        control: ExecutionControl,
    ): Blocked? {
        val literals = clauseLiterals(slot) ?: return null
        val blocking = blockingLiteral(slot, literals, eligible, marks, work) { matrix.liveBoolSlots(it, control) }
        return if (blocking != null && work.canCommit()) Blocked(literals, blocking) else null
    }

    private class ClauseBatch(
        private val matrix: PresolveMatrix,
        private val workers: MatrixWorkers,
        private val eligible: BooleanArray,
        private val maxSize: Int,
    ) {
        private val earlier = GenerationMarks(matrix.numBoolVars)
        private val marks = Array(workers.width) { GenerationMarks(2 * matrix.numBoolVars) }
        private val results = IntArray(minOf(matrix.slotCount, matrix.tuning.matrixBatchSize))
        private val serial = BooleanArray(results.size)
        private var first = 0
        private var skipped = 0

        fun prepare(start: Int, end: Int, order: IntArray, batch: MatrixReadBatch): Int {
            first = start
            earlier.clear()
            val limit = workers.prefix(start, end) { i ->
                val offset = i - start
                serial[offset] = false
                val c = batch.clauseLiterals(order[i]) ?: return@prefix 0L
                val size = c.size.toLong()
                var units = (size + 1) * DEFAULT_PASS_WORK_WEIGHT
                for (literal in c) {
                    val v = Lit.variable(literal)
                    if (!eligible[v]) continue
                    // A predecessor may delete a witness or change degree order. Include all its columns,
                    // even if the predecessor is itself deferred, so dependent checks only run once.
                    if (!earlier.add(v)) serial[offset] = true
                    val count = matrix.occurrences.prepareBoolSlotList(v, matrix)?.size?.toLong() ?: 0L
                    // One literal attempt, posting scan, marking C and every possible opposite resolvent.
                    val visits = 1 + size + count * (2L + maxSize)
                    units = saturatedAdd(units, saturatedAdd(1 + count, saturatedMul(visits, DEFAULT_PASS_WORK_WEIGHT)))
                }
                saturatedAdd(units, 1 + size)
            }
            skipped = 0
            for (i in start until limit) if (deferred(i)) skipped++
            if (limit - start - skipped < matrix.tuning.matrixMinCandidates) return start
            return limit
        }

        fun check(batch: MatrixReadBatch, order: IntArray, start: Int, end: Int): Boolean =
            batch.analyze(start, end) { lane, from, limit, meter ->
                val work = ClauseWork(meter, pollEveryMeteredVisit = false)
                for (i in from until limit) {
                    if (deferred(i)) continue
                    val slot = order[i]
                    val c = batch.clauseLiterals(slot)
                    val l = c?.let {
                        batch.blockingLiteral(slot, it, eligible, marks[lane], work) { v ->
                            batch.preparedSlots(v, meter)
                        }
                    }
                    if (work.stopped) break
                    results[i - start] = l ?: Lit.NONE
                }
            }

        fun result(index: Int, literals: IntArray): Blocked? =
            results[index - first].takeIf { it >= 0 }?.let { Blocked(literals, it) }

        fun deferred(index: Int): Boolean = serial[index - first]

        fun published() = workers.published(skipped)
    }

    private inline fun MatrixReadBatch.blockingLiteral(
        selfSlot: Int,
        c: IntArray,
        eligible: BooleanArray,
        marks: GenerationMarks,
        work: ClauseWork,
        postings: (Int) -> IntArray,
    ): Int? {
        if (!work.visit()) return null
        val eligibleLits = IntArrayList()
        for (l in c) {
            if (!work.visit()) return null
            if (eligible[Lit.variable(l)]) eligibleLits.add(l)
        }
        if (eligibleLits.isEmpty()) return null
        // Test lowest-degree eligible literals first so pure and low-occurrence blocking literals fire cheaply.
        val order = if (eligibleLits.size <= 1) {
            IntArray(eligibleLits.size) { it }
        } else {
            argsortBy(eligibleLits.size) { a, b ->
                val cmp = boolDegree(Lit.variable(eligibleLits[a]))
                    .compareTo(boolDegree(Lit.variable(eligibleLits[b])))
                if (cmp != 0) cmp else a.compareTo(b)
            }
        }
        for (idx in order) {
            if (!work.visit()) return null
            val l = eligibleLits[idx]
            if (blockedOn(selfSlot, c, l, marks, work, postings(Lit.variable(l)))) return l
            if (work.stopped) return null
        }
        return null
    }

    private fun MatrixReadBatch.blockedOn(
        selfSlot: Int,
        c: IntArray,
        l: Int,
        marks: GenerationMarks,
        work: ClauseWork,
        slots: IntArray,
    ): Boolean {
        val v = Lit.variable(l)
        val negL = Lit.negate(l)
        val opposite = ArrayList<IntArray>()
        for (slot in slots) {
            if (!work.visit()) return false
            if (slot == selfSlot) continue
            val lits = clauseLiterals(slot) ?: return false
            var hasNeg = false
            for (dl in lits) {
                if (dl == negL) {
                    hasNeg = true
                    break
                }
            }
            if (hasNeg) opposite.add(lits)
        }
        if (opposite.isEmpty()) return true
        marks.clear()
        for (k in c) {
            if (!work.visit()) return false
            if (Lit.variable(k) != v) marks.add(k)
        }
        for (i in opposite.indices) {
            if (!work.visit()) return false
            if (!clashesElsewhere(marks, opposite[i], v, work)) return false
        }
        return true
    }

    private fun clashesElsewhere(
        marks: GenerationMarks,
        d: IntArray,
        v: Int,
        work: ClauseWork,
    ): Boolean {
        for (dl in d) {
            if (!work.visit()) return false
            if (Lit.variable(dl) == v) continue
            if (Lit.negate(dl) in marks) return true
        }
        return false
    }

    private class Blocked(val clause: IntArray, val blockingLit: Int)

    // Latest first: each repair forces the blocking literal of a clause the assignment leaves unsatisfied.
    private fun List<Blocked>.asRebuilds(): SourceRebuilds =
        SourceRebuilds(asReversed().map { RebuildStep.RepairClause(it.clause, it.blockingLit) })
}

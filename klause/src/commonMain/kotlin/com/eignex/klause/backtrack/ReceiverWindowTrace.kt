package com.eignex.klause.backtrack

import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.propagation.IntegerConflictRow
import com.eignex.klause.propagation.IntegerLearningObserver
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.VerifiedIncumbent

internal class ReceiverWindowTrace(
    monitorIntegerWork: Boolean,
    private val emit: (String) -> Unit,
) {
    private val events = ArrayList<String>()
    private val owners = ArrayList<Any>()
    private var omitted = 0
    private var slices = 0
    private var queries = 0
    private var seenVersion = 0L
    private val ledger = if (monitorIntegerWork) IntegerWorkLedger() else null

    fun observeIntegerWork(session: PropagationSession) {
        session.explanationState.integerLearningObserver = ledger
    }

    private class Attempt(val slice: Int, val factor: Int, val work: Long, val nanos: Long, val outcome: String) {
        var admitted = false
        var used = false
    }

    private inner class IntegerWorkLedger : IntegerLearningObserver {
        private val attempts = ArrayList<Attempt>()
        private val rows = mutableMapOf<IntegerConflictRow, Attempt>()
        private var omitted = 0

        override fun analyzed(factor: Int, work: Long, nanos: Long, row: IntegerConflictRow?, decline: String?) {
            if (attempts.size >= 16_384) {
                omitted++
                return
            }
            val attempt = Attempt(slices, factor, work, nanos, if (row != null) "derived" else decline ?: "interrupted")
            attempts.add(attempt)
            if (row != null) rows[row] = attempt
        }

        override fun admitted(row: IntegerConflictRow) {
            rows[row]?.admitted = true
        }

        override fun used(row: IntegerConflictRow) {
            rows[row]?.used = true
        }

        fun flush() {
            emit("integer-work-summary ${attempts.size} $omitted")
            for (attempt in attempts) {
                emit("integer-work ${attempt.slice} ${attempt.factor} ${attempt.work} ${attempt.nanos} ${attempt.outcome} " +
                    "${attempt.admitted} ${attempt.used}")
            }
            attempts.clear()
            rows.clear()
        }
    }

    fun opened(work: Long, offered: Long, level: Int) {
        slices++
        record("open $slices $work $offered $level")
    }

    fun settled(work: Long, level: Int) {
        record("settled $slices $work $level")
    }

    fun incumbent(value: VerifiedIncumbent<Sample, Double>) {
        if (value.version == seenVersion) return
        seenVersion = value.version
        record("read $slices ${value.version} ${value.objective} ${assignmentHash(value.assignment)}")
    }

    fun offered(witness: Sample, objective: Double, version: Long?) {
        record("offer $slices $version $objective ${assignmentHash(witness)}")
    }

    private fun assignmentHash(witness: Sample): Long {
        var hash = 1L
        for (x in witness.ints) hash = combine(hash, x)
        for (x in witness.bools) hash = combine(hash, if (x) 1L else 0L)
        return hash
    }

    fun pooledGuidance(site: String, version: Long, replay: Boolean) {
        record("guidance $slices $site $version $replay true")
    }

    fun query(cutoff: Double?, query: LpQueryObservation) {
        queries++
        if (queries > 256) {
            omitted++
            return
        }
        val owner = owners.indexOfFirst { it === query.owner }.let { index ->
            if (index >= 0) index else owners.size.also { owners.add(query.owner) }
        }
        val model = query.model
        val doubles = model.doubleView
        var objective = combine(1L, model.objConstantD.toBits())
        var columns = 1L
        var rows = 1L
        var matrix = 1L
        for (index in 0 until model.n) {
            objective = combine(objective, model.costD(index).toBits())
            columns = combine(columns, model.loShiftD(index).toBits())
            val finiteUpper = doubles?.hasUpper?.get(index) ?: model.hasUpper[index]
            columns = combine(columns, if (finiteUpper) model.upperD(index).toBits() else Long.MIN_VALUE)
            matrix = combine(matrix, index.toLong())
            model.forEachInColumnD(index) { row, value ->
                matrix = combine(combine(matrix, row.toLong()), value.toBits())
            }
        }
        for (index in 0 until model.m) rows = combine(rows, model.rhsD(index).toBits())
        val basis = query.captureBasis()?.let { value ->
            var hash = 1L
            for (id in value.basicVars) hash = combine(hash, id.toLong())
            for (status in value.status) hash = combine(hash, status.ordinal.toLong())
            hash
        }
        record("query $slices $owner ${query.sequence} ${query.route} ${query.retained} ${query.workLimit} " +
            "$cutoff $seenVersion ${model.n} ${model.m} $matrix $columns $rows $objective $basis")
    }

    private fun record(event: String) {
        if (events.size < 1024) events.add(event) else omitted++
    }

    private fun combine(previous: Long, value: Long): Long = (previous xor value) * 1099511628211L

    fun flush() {
        emit("end $slices $queries $omitted")
        events.forEach(emit)
        ledger?.flush()
        events.clear()
        owners.clear()
    }
}

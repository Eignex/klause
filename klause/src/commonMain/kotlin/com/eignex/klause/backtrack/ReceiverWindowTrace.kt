package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpColumnId
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.ArithmeticLearningTrace
import com.eignex.klause.propagation.IntegerConflictRow
import com.eignex.klause.propagation.LearnedIntegerPropagator
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.isLazyReason
import com.eignex.klause.propagation.learnedClauseOrigin
import com.eignex.klause.propagation.learnedClausePermanent
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.numbers.BIG_ONE

private val HELD_ROW_TERMS = intArrayOf(69, 70, 71, 72, 73, 74, 84, 87, 90)

internal class ReceiverWindowTrace(
    private val detailed: Boolean,
    private val emit: (String) -> Unit,
) {
    private val events = ArrayList<String>()
    private val owners = ArrayList<Any>()
    private var omitted = 0
    private var slices = 0
    private var queries = 0
    private var seenVersion = 0L
    private var sliceQueries = 0
    private var sliceBranches = 0
    private var precedingColumns: Array<String>? = null
    private var detailedOwner: Any? = null
    private var detailedSequence = 0L
    private var boundSnapshots = 0
    private var proofTrace: ArithmeticLearningTrace? = null
    private val retainedProofs = ArrayList<RowProof>()
    private var selectedProof: RowProof? = null
    private var selectedProofFactor: Int? = null
    private var proofOmissions = 0

    private class RowProof(
        val row: IntegerConflictRow,
        val admittedFactor: Int,
        val admissionLevel: Int,
        val admissionUndo: Int,
        val slice: Int,
        val query: Int,
        val events: List<ArithmeticLearningTrace.Event>,
        val truncation: String?,
        val omissions: Int,
    )

    fun observeProofs(session: PropagationSession) {
        if (!detailed) return
        val state = session.explanationState
        if (slices > 2) {
            if (state.arithmeticLearningTrace === proofTrace) state.arithmeticLearningTrace = null
            return
        }
        if (state.arithmeticLearningTrace != null) return
        val trace = proofTrace ?: ArithmeticLearningTrace(1024, 65536).also {
            it.holdIntegerAdmission = ::holdIntegerAdmission
            it.onIntegerAdmission = { row, factor, current, journal ->
                if (71 in row.variables) {
                    if (retainedProofs.size < 16) retainedProofs.add(
                        RowProof(row, factor, current.currentLevel, current.undo.size, slices, sliceQueries,
                            journal.events.toList(), journal.truncationCause, journal.omittedPayloads),
                    ) else proofOmissions++
                }
            }
            proofTrace = it
        }
        state.arithmeticLearningTrace = trace
    }

    private fun holdIntegerAdmission(row: IntegerConflictRow): Boolean {
        val matches = slices == 2 && sliceQueries == 3 && row.guard == Lit.NONE &&
            row.bound == BIG_ONE && row.variables.contentEquals(HELD_ROW_TERMS) &&
            row.coefficients.all { it == BIG_ONE }
        if (matches) record("held-row $slices $sliceQueries ${row.bound} ${row.variables.joinToString(",")}")
        return matches
    }

    fun opened(work: Long, offered: Long, level: Int) {
        slices++
        sliceQueries = 0
        sliceBranches = 0
        precedingColumns = null
        detailedOwner = null
        boundSnapshots = 0
        record("open $slices $work $offered $level")
    }

    fun settled(work: Long, level: Int) {
        record("settled $slices $work $level")
    }

    fun incumbent(value: VerifiedIncumbent<Sample, Double>) {
        if (value.version == seenVersion) return
        seenVersion = value.version
        val witness = value.assignment
        var hash = 1L
        for (x in witness.ints) hash = combine(hash, x)
        for (x in witness.bools) hash = combine(hash, if (x) 1L else 0L)
        record("read $slices ${value.version} ${value.objective} $hash")
    }

    fun pooledGuidance(site: String, version: Long, replay: Boolean) {
        record("guidance $slices $site $version $replay true")
    }

    fun query(cutoff: Double?, query: LpQueryObservation) {
        queries++
        sliceQueries++
        detailedOwner = null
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
        if (detailed && slices == 2 && sliceQueries <= 8) {
            detailedOwner = query.owner
            detailedSequence = query.sequence
            val bounds = Array(model.n) { index ->
                val upper = if (doubles?.hasUpper?.get(index) ?: model.hasUpper[index]) {
                    model.upperD(index).toBits().toString()
                } else {
                    "*"
                }
                "${model.loShiftD(index).toBits()}:$upper"
            }
            val preceding = precedingColumns
            val changes = bounds.indices.filter { preceding?.getOrNull(it) != bounds[it] }
            val encoded = changes.joinToString(",") { "$it:${bounds[it]}" }
            record("columns $slices $sliceQueries $encoded")
            precedingColumns = bounds
        }
    }

    fun result(owner: Any, sequence: Long, result: FloatLpResult?, termination: LpFloatTermination?) {
        if (detailedOwner !== owner || detailedSequence != sequence) return
        detailedOwner = null
        if (result == null) {
            record("result $slices $sliceQueries $termination null")
            return
        }
        val primal = result.primal.fold(1L) { hash, value -> combine(hash, value.toBits()) }
        val dual = result.duals.fold(1L) { hash, value -> combine(hash, value.toBits()) }
        var basis = 1L
        for (variable in result.basis.basicVars) basis = combine(basis, variable.toLong())
        for (status in result.basis.status) basis = combine(basis, status.ordinal.toLong())
        record("result $slices $sliceQueries $termination ${result.optimal} ${result.objective.toBits()} " +
            "$primal $dual $basis ${result.warmStarted} ${result.pivots}")
    }

    fun branch(kind: String, decision: SearchDecision, level: Int, replay: Boolean) {
        if (!detailed || slices !in 1..2 || sliceQueries > 8) return
        sliceBranches++
        if (sliceBranches <= 240) {
            record("branch $slices $sliceQueries $kind $level $replay ${decision.guidanceText()}")
        } else if (sliceBranches == 241) {
            record("branch-limit $slices $sliceQueries")
        }
    }

    fun boundSnapshot(relaxation: LpRelaxation, session: PropagationSession) {
        if (!detailed || slices != 2 || sliceQueries > 8) return
        boundSnapshots++
        if (boundSnapshots > 64) {
            if (boundSnapshots == 65) record("bound-limit $slices $sliceQueries")
            return
        }
        val state = session.explanationState
        for (column in intArrayOf(22, 71)) {
            if (column >= relaxation.model.n) continue
            val variable = relaxation.cpInteger(LpColumnId(column))?.index ?: continue
            val domain = session.intDomain(variable)
            val reason = state.intMaxReason[variable]
            val antecedents = state.intMaxAntecedents[variable]
            val factor = if (reason in 0 until state.totalFactorCount) state.factorAt(reason) else null
            if (variable == 71 && selectedProof == null && factor is LearnedIntegerPropagator && domain.max == 0L) {
                selectedProof = retainedProofs.firstOrNull { it.row === factor.row }
                if (selectedProof != null) selectedProofFactor = reason
            }
            val kind = when {
                reason < 0 -> "Premiseless"
                factor == null -> "Retired"
                else -> factor::class.simpleName ?: "Unnamed"
            }
            val source = when {
                reason < 0 -> "none"
                reason < state.baseFactorCount -> "original"
                else -> "learned"
            }
            val literalPrefix = antecedents?.take(24)?.joinToString(",") ?: "-"
            val clause = factor as? ClausePropagator
            val learnedIndex = (reason - state.baseFactorCount).takeIf {
                it >= 0 && clause != null && !state.incremental
            }
            val origin = learnedIndex?.let(state::learnedClauseOrigin)
            val permanent = learnedIndex?.let(state::learnedClausePermanent)
            val clauseTerms = clause?.literals?.joinToString(",") { literal ->
                val atom = Lit.variable(literal) - state.problem.numBoolVars
                if (atom < 0) "$literal:bool"
                else "$literal:${state.atoms.intVar[atom]}:${state.atoms.kind[atom]}:${state.atoms.threshold[atom]}"
            } ?: "-"
            record("bound $slices $sliceQueries $column $variable ${domain.min} ${domain.max} " +
                "${session.decisionLevel} ${state.undo.size} $reason $source $kind " +
                "${isLazyReason(antecedents)} ${antecedents?.size ?: 0} $literalPrefix $origin $permanent $clauseTerms")
        }
    }

    private fun record(event: String) {
        if (events.size < 1024) events.add(event) else omitted++
    }

    private fun combine(previous: Long, value: Long): Long = (previous xor value) * 1099511628211L

    fun flush() {
        emit("end $slices $queries $omitted")
        events.forEach(emit)
        selectedProof?.let { proof ->
            val row = proof.row
            emit("proof-row ${proof.admittedFactor} $selectedProofFactor ${proof.admissionLevel} " +
                "${proof.admissionUndo} ${proof.slice} ${proof.query} ${row.bound} ${row.guard} " +
                "${proof.truncation} ${proof.omissions} $proofOmissions")
            emit("proof-terms " + row.variables.indices.joinToString(",") { "${row.variables[it]}:${row.coefficients[it]}" })
            proof.events.forEach { emit("proof-event ${it.kind} ${it.data.joinToString(",")}") }
        }
        events.clear()
        owners.clear()
        retainedProofs.clear()
        selectedProof = null
    }
}

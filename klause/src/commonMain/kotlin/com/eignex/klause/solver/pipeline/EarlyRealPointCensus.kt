package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.result.SmtStatsSink
import com.eignex.klause.solver.search.ClauseSearchComponent
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBoolValue
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.validation.verifyOpenWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource.Monotonic

internal class EarlyRealPointCensus(private val mapping: SourceMapping, private val stats: SmtStatsSink) {
    private val sourceProjection by lazy { PropagationProblem(mapping.source) }
    private val clauses by lazy { mapping.target.factors.filterIsInstance<Clause>() }
    private var previous: List<BigFraction>? = null
    private var accepted = false

    fun observe(point: List<BigFraction>, hint: (Int) -> Boolean?, context: SearchContext, solves: Long) {
        val target = mapping.target
        if (accepted || point == previous || point.size != target.numRealVars || context.cancelled()) return
        previous = point
        stats.observeCompleteSearchStage("EARLY_POINT_TRIAL")
        val mark = Monotonic.markNow()
        val stop = ExecutionControl.after(40.milliseconds) or ExecutionControl(context::cancelled)
        try {
            val pins = List(target.numBoolVars) { id -> context.boolValue(id) ?: hint(id) }
            val proposal = BooleanArray(pins.size) { id -> pins[id] ?: false }
            if (verify(proposal, point, stop, "DIRECT")) {
                accept(context, solves)
                return
            }
            if (stop() || clauses.isEmpty()) return
            val units = pins.mapIndexedNotNull { id, truth -> truth?.let { Clause(intArrayOf(Lit.make(id, it))) } }
            val search = SearchSession(listOf(ClauseSearchComponent(clauses + units)), cancellation = stop)
            when (search.initialize()) {
                is ComponentResult.Conflict -> stats.observeCompleteSearchStage("EARLY_POINT_CLAUSE_CONFLICT")
                ComponentResult.Indeterminate -> stats.observeCompleteSearchStage("EARLY_POINT_CLAUSE_STOP")
                ComponentResult.Consistent -> when (val result = search.solve(pins.size, SearchSolveParams(4096))) {
                    SearchResult.Exhausted -> stats.observeCompleteSearchStage("EARLY_POINT_CLAUSE_CONFLICT")
                    SearchResult.Indeterminate -> stats.observeCompleteSearchStage("EARLY_POINT_CLAUSE_STOP")
                    is SearchResult.Satisfied -> {
                        val completion = BooleanArray(pins.size) { id ->
                            result.model.valueOf(SearchBoolValue(id)) ?: return
                        }
                        if (verify(completion, point, stop, "CLAUSE")) accept(context, solves)
                    }
                }
            }
        } finally {
            stats.observeCompleteSearchStage("EARLY_POINT_NS", mark.elapsedNow().inWholeNanoseconds)
        }
    }

    private fun accept(context: SearchContext, solves: Long) {
        accepted = true
        stats.observeCompleteSearchStage("EARLY_POINT_FIRST_ACCEPT_DEPTH", context.decisionLevel.toLong())
        stats.observeCompleteSearchStage("EARLY_POINT_FIRST_ACCEPT_SOLVES", solves)
    }

    private fun verify(values: BooleanArray, point: List<BigFraction>, stop: ExecutionControl, stage: String): Boolean {
        if (stop()) return false
        val approximate = DoubleArray(point.size) { point[it].toDouble() }
        val sample = mapping.reconstructFrom(mapping.target, Sample(values, longArrayOf(), approximate, point))
        val result = verifyOpenWitness(mapping.source, sample, stop, sourceProjection)
        val outcome = when (result) {
            is Verification.Accepted -> "ACCEPT"
            is Verification.Rejected -> "REJECT"
            is Verification.Indeterminate -> "INDETERMINATE"
        }
        stats.observeCompleteSearchStage("EARLY_POINT_${stage}_$outcome")
        return result is Verification.Accepted
    }
}

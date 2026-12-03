package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.result.SmtStatsSink
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.validation.verifyOpenWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeMark
import kotlin.time.TimeSource.Monotonic

internal class EarlyRealPointCensus(private val mapping: SourceMapping, private val stats: SmtStatsSink) {
    private val sourceProjection by lazy { PropagationProblem(mapping.source) }
    private val clauses by lazy { mapping.target.factors.filterIsInstance<Clause>().map(Clause::literals) }
    private var previous: List<BigFraction>? = null
    private var acceptedAt: TimeMark? = null

    fun observe(point: List<BigFraction>, hint: (Int) -> Boolean?, context: SearchContext, solves: Long) {
        val target = mapping.target
        if (acceptedAt != null || point == previous || point.size != target.numRealVars || context.cancelled()) return
        previous = point
        stats.observeCompleteSearchStage("EARLY_POINT_TRIAL")
        val mark = Monotonic.markNow()
        val stop = ExecutionControl.after(120.milliseconds) or ExecutionControl(context::cancelled)
        try {
            val proposal = BooleanArray(target.numBoolVars) { id -> context.boolValue(id) ?: hint(id) ?: false }
            for (clause in clauses) {
                if (stop()) return
                if (clause.none { Lit.evaluate(it, proposal[Lit.variable(it)]) }) {
                    stats.observeCompleteSearchStage("EARLY_POINT_FILTERED_BY_CLAUSE")
                    return
                }
            }
            stats.observeCompleteSearchStage("EARLY_POINT_CLAUSE_ADMITTED")
            val verifyMark = Monotonic.markNow()
            val checked = verify(proposal, point, stop)
            stats.observeCompleteSearchStage("EARLY_POINT_VERIFY_NS", verifyMark.elapsedNow().inWholeNanoseconds)
            if (!checked) {
                return
            }
            stats.observeCompleteSearchStage("EARLY_POINT_FIRST_ACCEPT_DEPTH", context.decisionLevel.toLong())
            stats.observeCompleteSearchStage("EARLY_POINT_FIRST_ACCEPT_SOLVES", solves)
            acceptedAt = Monotonic.markNow()
        } finally {
            stats.observeCompleteSearchStage("EARLY_POINT_NS", mark.elapsedNow().inWholeNanoseconds)
        }
    }

    fun observeOrdinaryWitness() {
        val mark = acceptedAt ?: return
        stats.observeCompleteSearchStage("EARLY_POINT_AFTER_ACCEPT_NS", mark.elapsedNow().inWholeNanoseconds)
    }

    private fun verify(values: BooleanArray, point: List<BigFraction>, stop: ExecutionControl): Boolean {
        if (stop()) return false
        val approximate = DoubleArray(point.size) { point[it].toDouble() }
        val sample = mapping.reconstructFrom(mapping.target, Sample(values, longArrayOf(), approximate, point))
        val result = verifyOpenWitness(mapping.source, sample, stop, sourceProjection)
        val outcome = when (result) {
            is Verification.Accepted -> "ACCEPT"
            is Verification.Rejected -> "REJECT"
            is Verification.Indeterminate -> "INDETERMINATE"
        }
        stats.observeCompleteSearchStage("EARLY_POINT_DIRECT_$outcome")
        return result is Verification.Accepted
    }
}

package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.roundingCell
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.VarList
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.theory.qfnra.PolynomialTheoryService
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class PolynomialPublicationAttempt(
    val tolerance: PolynomialTolerance,
    val service: PolynomialTheoryService? = null,
    private val integerColumns: Map<Int, Int>? = null,
) {
    var accepted: Sample? = null
    var exclusion: PolynomialRealFormula? = null
        private set
    var refused: Boolean = false
        private set
    var unpublishedOptimum: QuadraticOptimizationResult.WithIncumbent? = null

    fun reject(point: Sample, variables: VarList, control: ExecutionControl) {
        refused = true
        val columns = integerColumns ?: return
        exclusion = rejectedRoundingCell(point, variables, columns, control)
    }
}

// Each excluded point would give the failing relation the same printed operands, in both numeric readings.
private fun rejectedRoundingCell(
    point: Sample,
    variables: VarList,
    integerColumns: Map<Int, Int>,
    control: ExecutionControl,
): PolynomialRealFormula? {
    val outside = ArrayList<PolynomialRealFormula>()
    fun atom(id: Int, relation: PolynomialRelation, bound: BigFraction) = PolynomialRealFormula.Atom(
        PolynomialExpression.Variable(SourceRealId(id)), relation, PolynomialRealLowering.constant(bound),
    )
    for (id in variables.reals) {
        control.charge(1)
        if (control()) return null
        val value = point.approximateRealValue(id)
        val cell = roundingCell(value)
        // Both signed zeros give the same rational operands. Overflow ties round to infinity.
        val ownsTies = value.isInfinite() || (value.toRawBits() and 1L) == 0L
        cell.lower?.let { outside += atom(id, if (ownsTies) PolynomialRelation.LT else PolynomialRelation.LE, it) }
        cell.upper?.let { outside += atom(id, if (ownsTies) PolynomialRelation.GT else PolynomialRelation.GE, it) }
    }
    for (id in variables.ints) {
        control.charge(1)
        if (control()) return null
        val column = integerColumns[id] ?: return null
        outside += atom(column, PolynomialRelation.NE, BigFraction.ofLong(point.intValue(id)))
    }
    for (id in variables.boolVars) {
        control.charge(1)
        if (control()) return null
        val bool = PolynomialRealFormula.BooleanVariable(SourceBoolId(id))
        outside += if (point.boolValue(id)) PolynomialRealFormula.Not(bool) else bool
    }
    return PolynomialRealFormula.Or(outside)
}

internal class PolynomialPublicationRecovery(
    val attempt: PolynomialTheoryExecution,
    val accepted: Sample?,
)

// Without a caller limit, optional publication search still has a finite native allowance.
private const val DEFAULT_PUBLICATION_WORK = 1L shl 22

internal fun PolynomialTheoryRequest.recoverPublication(
    exclusion: PolynomialRealFormula,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialPublicationRecovery {
    val model = resolvedModel()
    val tolerance = requireNotNull(model.tolerance)
    val exclusions = linkedSetOf(exclusion)
    val contained = params.maximumWork != null || params.timeout.deadline() != null ||
        params.cancellation.deadline() != null || params.cancellation.admission?.quotaRemaining != null
    val budget = if (contained) params else params.copy(maximumWork = DEFAULT_PUBLICATION_WORK)
    var stats = PolynomialTheoryStats()
    var searchStats = SolveStats.EMPTY
    fun incomplete(
        reason: TerminationReason,
        resource: PolynomialTheoryResource? = null,
    ) = PolynomialPublicationRecovery(
        PolynomialTheoryExecution(OpenTheoryResult.Unknown(reason, searchStats), stats, resource),
        null,
    )
    while (true) {
        val available = budget.remaining(stats.workSpent)
        val preparation = QuadraticNativeScope(available, concurrent = false)
        if (preparation.stopped) return incomplete(preparation.reason())
        val assembly = exclusions.size
        val grant = preparation.polynomial.admission?.reserve(assembly)
        if (grant == null || grant.capacity < assembly) {
            grant?.settle(0)
            return incomplete(TerminationReason.BudgetExhausted)
        }
        grant.settle(assembly)
        stats = stats.plus(preparation.polynomialStats)
        if (preparation.stopped) return incomplete(preparation.reason())
        val publication = PolynomialPublicationAttempt(tolerance, model.service.restrictedBy(exclusions.toList()),
            model.integerColumns)
        val execution = executePolynomial(this, budget.remaining(stats.workSpent), engine, cores, publication)
        stats = stats.plus(execution.stats)
        searchStats = execution.result.stats
        if (execution.result is OpenTheoryResult.Sat) {
            return PolynomialPublicationRecovery(execution.copy(stats = stats), requireNotNull(publication.accepted))
        }
        val next = publication.exclusion
        if (next == null || !exclusions.add(next)) {
            val reason = (execution.result as? OpenTheoryResult.Unknown)?.reason
            return incomplete(
                if (reason == null || reason == TerminationReason.Unsupported) TerminationReason.RepresentationDeclined
                else reason,
                execution.resource,
            )
        }
    }
}

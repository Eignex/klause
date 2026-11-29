package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.lp.sourceLpPoint
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource.Monotonic

internal class InstalledCutProjectionCensus(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private val funding = SourceLpFunding(120_000_000L, 192L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 96, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }
    private val policy = SparseSourceLpPolicy(quantum = 1_000_000L,
        certificate = ReconstructionLimits(maxCoordinates = Int.MAX_VALUE, maxEntries = Int.MAX_VALUE,
            maxWork = 4_000_000L, maxAllocation = 32L * 1024 * 1024, maxAttempts = 1))
    private val context = query.context

    fun inspect() {
        val started = Monotonic.markNow()
        funding.grant(Long.MAX_VALUE)
        try {
            inspectFunded()
        } finally {
            observe("Work", funding.spent)
            observe("ModeledAllocation", funding.allocated)
            observe("Nanos", started.elapsedNow().inWholeNanoseconds)
            if (stop()) observe("Stopped", 1)
        }
    }

    private fun inspectFunded() {
        if (context.scope.condition != SourceCondition() || context.coordinates != query.coordinates.toSet() ||
            context.premises.values.any { it.guards.isNotEmpty() || it.integerPins.isNotEmpty() }) return
        val installed = template.cuts?.rows.orEmpty().withIndex().filter { (id, cut) ->
            id in query.installedCuts && id in query.checkedCuts &&
                (cut.family == CutFamily.SOURCE_AGGREGATION || cut.family == CutFamily.AGGREGATION_MIR)
        }
        observe("Installed", installed.size.toLong())
        val (cutId, cut) = installed.singleOrNull() ?: return
        val coordinate = cut.inequality.coefficients.keys.filter { it.kind != SourceCoordinate.Kind.Real }
            .singleOrNull()?.takeIf { it.kind == SourceCoordinate.Kind.Integer } ?: return
        val activity = cut.inequality.coefficient(coordinate) ?: return
        val premises = query.cited.withIndex().mapNotNull { (index, cited) ->
            val premise = cited.second as? SourceDerivation.Premise
            if (index < template.numeric.premiseCount && index !in query.inactive && premise != null) premise else null
        }
        if (premises.map { it.id }.toSet() != context.premises.keys) return
        val exactRows = premises.map { checkNotNull(context.premise(it.id)).inequality }
        val rows = exactRows.map(::asRow)
        val opposites = exactRows.indices.filter { index ->
            val coefficient = exactRows[index].coefficient(coordinate)
            coefficient != null && (activity > BigFraction.ZERO) != (coefficient > BigFraction.ZERO)
        }
        observe("OppositeRows", opposites.size.toLong())
        val checked = HashMap<SourceInequality, List<SourceDerivation.Combination.Term>>()
        var completed = 0L
        var counterexample = false
        var repairable = false
        for (index in opposites) {
            if (stop()) break
            val row = exactRows[index]
            val support = cut.inequality.supportSize.toLong() + row.supportSize
            funding.charge(support, 128L * support)
            if (stop()) break
            val pivot = checkNotNull(row.coefficient(coordinate))
            val weight = activity.negated() * pivot.reciprocal()
            val target = project(cut.inequality, row, weight, coordinate)
            val proof = checked[target] ?: prove(target, rows, premises)?.also { checked[target] = it }
            if (proof != null) {
                completed++
                observe("CheckedProjection", 1)
                val terms = proof.joinToString(",") { "${it.weight}*${(it.derivation as SourceDerivation.Premise).id}" }
                println("FINITE_CUT_PROJECTED cut=$cutId coordinate=${coordinate.id} " +
                    "opposite=${premises[index].id} weight=$weight originalCombination=$terms")
            } else {
                observe("UnprovedProjection", 1)
                println("FINITE_CUT_PROJECTION_UNPROVED cut=$cutId coordinate=${coordinate.id} " +
                    "opposite=${premises[index].id} weight=$weight")
                if (!counterexample && !stop()) counterexample = witness(target, rows, cutId, coordinate, premises[index].id)
                if (cutId == 194 && coordinate.id == 9 &&
                    premises[index].id == "factor/678/row/0/booleans/0/side/0" && weight == BigFraction.ofLong(200).reciprocal()) {
                    val scoped = InstalledCutScopedProjection(query, template, stop, observe)
                    scoped.inspect(target, cutId, cut, premises, index, weight)
                    repairable = InstalledCutProjectedRecession(query.coordinates, stop, observe)
                        .inspect(rows, asRow(target), scoped.restrictionRows(), asRow(cut.inequality), query.costs)
                }
            }
        }
        if (completed == opposites.size.toLong() && !stop()) observe("ProjectionPreserved", 1)
        if (repairable && completed + 1 == opposites.size.toLong() && !stop()) observe("FiniteFeasibilityPreserved", 1)
    }

    private fun project(
        cut: SourceInequality, opposite: SourceInequality, weight: BigFraction, coordinate: SourceCoordinate,
    ): SourceInequality {
        val coefficients = cut.coefficients.toMutableMap()
        for ((column, scalar) in opposite.coefficients) {
            coefficients[column] = (coefficients[column] ?: BigFraction.ZERO) + scalar * weight
        }
        check(coefficients.remove(coordinate)?.isZero == true)
        return SourceInequality(coefficients, cut.rhs + weight * opposite.rhs, cut.strict || opposite.strict)
    }

    private fun prove(
        target: SourceInequality,
        rows: List<ExactRationalInequality>,
        premises: List<SourceDerivation.Premise>,
    ): List<SourceDerivation.Combination.Term>? {
        val costs = query.coordinates.map { target.coefficient(it)?.negated() ?: BigFraction.ZERO }
        val owner = LinearAuthorityLp(budget, retain = true, guidancePolicy = policy)
        try {
            repeat(24) {
                if (stop()) return null
                val result = owner.advance(rows, costs, BigFraction.ZERO, context.scope, stop,
                    emptySet(), unconditionalRows = true) ?: return null
                val weights = result.result.boundWeights
                if (weights != null) {
                    val terms = weights.mapIndexedNotNull { index, weight ->
                        if (weight.isZero) null else SourceDerivation.Combination.Term(weight, premises[index])
                    }
                    val evidence = SourceEvidence(context.scope, SourceClaim.Consequence(target),
                        SourceDerivation.Combination(terms))
                    val checking = stop or ExecutionControl {
                        budget.observe(boundCertification = 1L)
                        false
                    }
                    if (SourceEvidenceVerifier(context).verify(evidence, checking) == SourceEvidenceCheck.Checked &&
                        !stop()) return terms
                }
                if (!result.paused) return null
            }
            observe("QueryQuantumLimit", 1)
        } finally {
            budget.closeOwner(owner)
        }
        return null
    }

    private fun witness(
        target: SourceInequality,
        rows: List<ExactRationalInequality>,
        cutId: Int,
        coordinate: SourceCoordinate,
        opposite: String,
    ): Boolean {
        val violation = asRow(SourceInequality(target.coefficients.mapValues { (_, value) -> value.negated() },
            target.rhs.negated(), !target.strict))
        val point = sourceLpPoint(rows + violation, query.coordinates.size, budget, stop) ?: return false
        if (stop() || !point.satisfiesSourceRows(rows, stop) ||
            point.satisfiesSourceRows(listOf(asRow(target)), stop) || stop()) return false
        val coordinates = query.coordinates.indices.joinToString(",") {
            val variable = query.coordinates[it]
            "${variable.kind.name}/${variable.id}:${point[it]}"
        }
        observe("CheckedProjectionCounterexample", 1)
        println("FINITE_CUT_PROJECTION_POINT cut=$cutId coordinate=${coordinate.id} opposite=$opposite " +
            "point=$coordinates")
        return true
    }

    private fun asRow(inequality: SourceInequality): ExactRationalInequality {
        val terms = inequality.coefficients.entries.sortedBy { (variable, _) -> template.indices.getValue(variable) }
        return ExactRationalInequality(IntArray(terms.size) { template.indices.getValue(terms[it].key) },
            terms.map { it.value }, inequality.rhs, inequality.strict)
    }
}

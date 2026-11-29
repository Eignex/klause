package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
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
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource.Monotonic

internal class InstalledCutScopedProjection(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
    private val pinScope: String = PIN_SCOPE,
) {
    private val context = query.context
    private val funding = SourceLpFunding(96_000_000L, 192L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 24, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }
    private val policy = SparseSourceLpPolicy(quantum = 1_000_000L,
        certificate = ReconstructionLimits(maxCoordinates = Int.MAX_VALUE, maxEntries = Int.MAX_VALUE,
            maxWork = 10_000_000L, maxAllocation = 64L * 1024 * 1024, maxAttempts = 2))

    fun inspect(
        target: SourceInequality, cutId: Int, cut: LinearAuthorityCut, premises: List<SourceDerivation.Premise>,
        opposite: Int, weight: BigFraction,
    ) {
        val started = Monotonic.markNow()
        funding.grant(Long.MAX_VALUE)
        try {
            val pins = replayPins() ?: return
            val scope = scope(pins)
            val parent = premises.map { row(checkNotNull(context.premise(it.id)).inequality) }
            val scoped = parent + pins.map(::pinRow)
            val citations = premises + pins
            observe("ScopedPins", pins.size.toLong())
            println("FINITE_CUT_PROJECT_SCOPE pins=${renderPins(pins)} target=${renderInequality(target)}")
            val upper = prove(target, scope, scoped, citations, "Upper")
            if (upper != null) {
                observe("ScopedOriginalImplication", 1)
                println("FINITE_CUT_PROJECT_SCOPE_IMPLICATION originalCombination=${renderProof(upper, cutId)}")
                return
            }
            val violation = SourceInequality(target.coefficients.mapValues { it.value.negated() },
                target.rhs.negated(), !target.strict)
            val lower = prove(violation, scope, scoped, citations, "Lower") ?: return
            val combined = lower + listOf(
                SourceDerivation.Combination.Term(weight, premises[opposite]),
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Import(
                    SourceEvidence(context.scope, SourceClaim.Consequence(cut.inequality), cut.derivation))),
            )
            val supporting = lower.mapNotNull { it.derivation as? SourceDerivation.Assumption }
            val proofScope = scope(supporting)
            val evidence = SourceEvidence(proofScope, SourceClaim.Refutation, SourceDerivation.Combination(combined))
            if (!checked(evidence)) return
            observe("ScopedRefutation", 1)
            println("FINITE_CUT_PROJECT_SCOPE_REFUTATION pins=${renderPins(supporting)} " +
                "cutWeights=$cutId:1 originalCombination=${renderProof(combined, cutId)}")
            val supportRows = parent + supporting.map(::pinRow)
            val point = parentPoint(parent, supporting)
                ?: if (supporting.size < pins.size) parentPoint(parent, pins) else null
            if (point == null || !point.satisfiesSourceRows(supportRows, stop) ||
                !point.satisfiesSourceRows(listOf(row(violation)), stop) || stop()) {
                observe("ScopedParentUnavailable", 1)
                return
            }
            observe("ScopedNovelRefutation", 1)
            val values = query.coordinates.indices.joinToString(",") {
                val coordinate = query.coordinates[it]
                "${coordinate.kind.name}/${coordinate.id}:${point[it]}"
            }
            println("FINITE_CUT_PROJECT_SCOPE_PARENT pins=${renderPins(supporting)} point=$values")
        } finally {
            observe("ScopedWork", funding.spent)
            observe("ScopedAllocation", funding.allocated)
            observe("ScopedNanos", started.elapsedNow().inWholeNanoseconds)
            if (stop()) observe("ScopedStopped", 1)
        }
    }

    private fun prove(
        inequality: SourceInequality, scope: SourceScope, rows: List<ExactRationalInequality>,
        citations: List<SourceDerivation>, direction: String,
    ): List<SourceDerivation.Combination.Term>? {
        val costs = query.coordinates.map { inequality.coefficient(it)?.negated() ?: BigFraction.ZERO }
        val owner = LinearAuthorityLp(budget, retain = true, guidancePolicy = policy)
        try {
            repeat(32) {
                if (stop()) return null
                val answer = owner.advance(rows, costs, BigFraction.ZERO, scope, stop,
                    emptySet(), unconditionalRows = true) ?: return null
                val weights = answer.result.boundWeights
                if (weights != null) {
                    val terms = weights.mapIndexedNotNull { index, value ->
                        if (value.isZero) null else SourceDerivation.Combination.Term(value, citations[index])
                    }
                    if (checked(SourceEvidence(scope, SourceClaim.Consequence(inequality),
                            SourceDerivation.Combination(terms)))) return terms
                }
                if (!answer.paused) {
                    answer.termination?.let { observe("Scoped${direction}Termination${it.name}", 1) }
                    answer.result.result.lowerBound?.let { println("FINITE_CUT_PROJECT_SCOPE_BOUND " +
                        "direction=$direction lower=$it") }
                    return null
                }
            }
            observe("Scoped${direction}QuantumLimit", 1)
        } finally {
            budget.closeOwner(owner)
        }
        return null
    }

    private fun parentPoint(
        parent: List<ExactRationalInequality>, pins: List<SourceDerivation.Assumption>,
    ): List<BigFraction>? {
        val fixed = pins.associate { template.indices.getValue(it.coordinate) to endpoint(it) }
        val columns = query.coordinates.indices.filter { it !in fixed }
        val reduced = IntArray(query.coordinates.size) { -1 }
        columns.forEachIndexed { index, original -> reduced[original] = index }
        val compact = parent.map { row ->
            val indices = ArrayList<Int>()
            val coefficients = ArrayList<BigFraction>()
            var rhs = row.rhs
            for ((id, column) in row.columns.withIndex()) {
                val value = fixed[column]
                if (value == null) {
                    indices += reduced[column]
                    coefficients += row.coefficients[id]
                } else rhs -= row.coefficients[id] * value
            }
            ExactRationalInequality(indices.toIntArray(), coefficients, rhs, row.strict)
        }
        if (stop()) return null
        val point = sourceLpPoint(compact, columns.size, budget, stop) ?: return null
        return query.coordinates.indices.map { fixed[it] ?: point[reduced[it]] }
    }

    private fun checked(evidence: SourceEvidence): Boolean {
        val verifier = SourceEvidenceVerifier(context.atScope(evidence.scope))
        val checking = stop or ExecutionControl {
            budget.observe(boundCertification = 1L)
            false
        }
        return verifier.verify(evidence, checking) == SourceEvidenceCheck.Checked && !stop()
    }

    private fun replayPins(): List<SourceDerivation.Assumption>? = pinScope.split(',').map { text ->
        val (id, value) = text.split(':')
        val variable = SourceCoordinate(SourceCoordinate.Kind.Integer, id.toInt())
        val zero = SourceInequality(mapOf(variable to BigFraction.MINUS_ONE), BigFraction.ZERO)
        val one = SourceInequality(mapOf(variable to BigFraction.ONE), BigFraction.ONE)
        if (context.premise("int/$id/lower")?.inequality != zero ||
            context.premise("int/$id/upper")?.inequality != one) return null
        SourceDerivation.Assumption(variable, value == "0")
    }

    fun restrictionRows(): List<ExactRationalInequality> = replayPins()?.map(::pinRow).orEmpty()

    private fun scope(pins: List<SourceDerivation.Assumption>): SourceScope = context.scope.copy(
        condition = pins.fold(SourceCondition()) { condition, pin ->
            condition.bound(pin.coordinate, endpoint(pin), pin.upper)
        },
    )

    private fun endpoint(pin: SourceDerivation.Assumption) = if (pin.upper) BigFraction.ZERO else BigFraction.ONE

    private fun pinRow(pin: SourceDerivation.Assumption) = row(if (pin.upper) {
        SourceInequality(mapOf(pin.coordinate to BigFraction.ONE), BigFraction.ZERO)
    } else SourceInequality(mapOf(pin.coordinate to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE))

    private fun row(inequality: SourceInequality): ExactRationalInequality {
        val terms = inequality.coefficients.entries.sortedBy { template.indices.getValue(it.key) }
        return ExactRationalInequality(IntArray(terms.size) { template.indices.getValue(terms[it].key) },
            terms.map { it.value }, inequality.rhs, inequality.strict)
    }

    private fun renderPins(pins: List<SourceDerivation.Assumption>) =
        pins.joinToString(",") { "${it.coordinate.id}:${endpoint(it)}" }

    private fun renderInequality(row: SourceInequality) = row.coefficients.entries.joinToString(",") {
        "${it.key.kind.name}/${it.key.id}:${it.value}"
    } + (if (row.strict) "<" else "<=") + row.rhs

    private fun renderProof(terms: List<SourceDerivation.Combination.Term>, cutId: Int) = terms.joinToString(",") {
        val name = when (val proof = it.derivation) {
            is SourceDerivation.Premise -> proof.id
            is SourceDerivation.Assumption -> "assume/${proof.coordinate.id}/${proof.upper}"
            is SourceDerivation.Import -> "cut/$cutId"
            else -> error("unexpected scoped projection proof term")
        }
        "${it.weight}*$name"
    }

    private companion object {
        const val PIN_SCOPE = "1:0,2:1,3:0,4:1,5:0,6:0,7:0,8:0,10:1,11:0,12:0,13:0,14:0,15:0,16:1,18:0,19:0,20:0," +
            "21:0,22:0,23:0,24:0,26:0,27:1,28:0,29:1,30:0,31:0,32:0,33:0,34:0,35:0,36:0,37:0,39:1,40:0,41:0," +
            "43:0,44:0,45:0,46:0,47:1,48:0,49:0,50:0,51:0,52:1,53:0,54:1,55:0,56:0,57:0,58:0,59:0,60:1,61:0,62:0,63:0"
    }
}

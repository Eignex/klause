package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.engine.CutFamily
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

internal class InstalledCutFixedActivityCensus(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    private val cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private data class Side(val proof: SourceDerivation, val coefficient: BigFraction)

    private val context = query.context
    private var work = 0L
    private var allocation = 0L

    private fun pay(units: Long = 1, bytes: Long = 0): Boolean {
        if (cancellation() || units > 131_072L - work || bytes > 2_097_152L - allocation) return false
        work += units
        allocation += bytes
        return true
    }

    fun inspect() {
        val started = Monotonic.markNow()
        try {
            if (context.scope.condition != SourceCondition()) return
            var installed = 0L
            for ((id, cut) in template.cuts?.rows.orEmpty().withIndex()) {
                if (!pay()) break
                if (id !in query.installedCuts || id !in query.checkedCuts ||
                    (cut.family != CutFamily.SOURCE_AGGREGATION && cut.family != CutFamily.AGGREGATION_MIR)) continue
                installed++
                val rounding = cut.derivation as? SourceDerivation.MixedIntegerRounding ?: continue
                val source = linear(rounding.inequality) ?: continue
                val coordinate = source.coefficients.keys.filter { it.kind != SourceCoordinate.Kind.Real }
                    .singleOrNull() ?: continue
                if (coordinate.kind != SourceCoordinate.Kind.Integer ||
                    declaredBinarySide(coordinate, true) == null || declaredBinarySide(coordinate, false) == null) continue
                observe("Eligible", 1)
                val sides = linkedMapOf<SourceCoordinate, Side>()
                for (bound in rounding.bounds) {
                    val row = linear(bound) ?: break
                    val (variable, coefficient) = row.coefficients.entries.singleOrNull() ?: break
                    sides[variable] = Side(bound, coefficient)
                }
                val ratios = source.coefficients.asSequence().filter { it.key.kind == SourceCoordinate.Kind.Real }
                    .mapNotNull { (variable, coefficient) ->
                        val used = cut.inequality.coefficient(variable)
                        if (used == null || coefficient.isZero) null else used * coefficient.reciprocal()
                    }.filter { it > BigFraction.ZERO }.distinct().toList()
                for (upper in listOf(true, false)) {
                    if (!pay()) break
                    val activity = if (upper) BigFraction.ZERO else BigFraction.ONE
                    val condition = SourceCondition().bound(coordinate, activity, upper)
                    val scope = context.scope.copy(condition = condition)
                    for (scale in listOf(BigFraction.ZERO) + ratios) {
                        val proof = build(cut.inequality, source, rounding.inequality, sides,
                            coordinate, upper, scale) ?: continue
                        val evidence = SourceEvidence(scope, SourceClaim.Consequence(cut.inequality),
                            SourceDerivation.Combination(proof))
                        if (!pay(context.premiseCount.toLong() + context.coordinateCount,
                                128L * (context.premiseCount + context.coordinateCount))) break
                        val checking = ExecutionControl { !pay(1, 64) }
                        if (SourceEvidenceVerifier(context.atScope(scope)).verify(evidence, checking) !=
                            SourceEvidenceCheck.Checked || checking()) continue
                        observe(if (upper) "CheckedAtZero" else "CheckedAtOne", 1)
                        val terms = proof.joinToString(",") { "${it.weight}*${render(it.derivation)}" }
                        println("FINITE_CUT_FIXED_ACTIVITY cut=$id pin=${coordinate.id}:$activity " +
                            "scale=$scale originalCombination=$terms")
                        break
                    }
                }
            }
            observe("Installed", installed)
        } finally {
            observe("Work", work)
            observe("ModeledAllocation", allocation)
            observe("Nanos", started.elapsedNow().inWholeNanoseconds)
        }
    }

    private fun build(
        target: SourceInequality,
        source: SourceInequality,
        original: SourceDerivation,
        sides: Map<SourceCoordinate, Side>,
        fixed: SourceCoordinate,
        fixedUpper: Boolean,
        scale: BigFraction,
    ): List<SourceDerivation.Combination.Term>? {
        val terms = ArrayList<SourceDerivation.Combination.Term>()
        if (!scale.isZero) terms += SourceDerivation.Combination.Term(scale, original)
        val originalCoefficients = source.coefficients
        val targetCoefficients = target.coefficients
        for (variable in originalCoefficients.keys + targetCoefficients.keys) {
            if (!pay(2, 128)) return null
            val difference = (targetCoefficients[variable] ?: BigFraction.ZERO) -
                (originalCoefficients[variable] ?: BigFraction.ZERO) * scale
            if (difference.isZero) continue
            val upper = difference > BigFraction.ZERO
            val side = if (variable == fixed) {
                if (upper == fixedUpper) Side(SourceDerivation.Assumption(variable, upper),
                    if (upper) BigFraction.ONE else BigFraction.MINUS_ONE)
                else declaredBinarySide(variable, upper)
            } else sides[variable]
            if (side == null || (side.coefficient > BigFraction.ZERO) != upper) return null
            terms += SourceDerivation.Combination.Term(difference * side.coefficient.reciprocal(), side.proof)
        }
        return terms
    }

    private fun declaredBinarySide(coordinate: SourceCoordinate, upper: Boolean): Side? {
        val proof = SourceDerivation.Premise("int/${coordinate.id}/${if (upper) "upper" else "lower"}")
        val row = linear(proof) ?: return null
        val coefficient = if (upper) BigFraction.ONE else BigFraction.MINUS_ONE
        val rhs = if (upper) BigFraction.ONE else BigFraction.ZERO
        if (row.strict || row.supportSize != 1 || row.coefficient(coordinate) != coefficient || row.rhs != rhs) return null
        return Side(proof, coefficient)
    }

    private fun linear(proof: SourceDerivation, depth: Int = 0): SourceInequality? {
        if (depth > 16 || !pay()) return null
        return when (proof) {
            is SourceDerivation.Premise -> context.premise(proof.id)?.takeIf {
                it.guards.isEmpty() && it.integerPins.isEmpty()
            }?.inequality
            is SourceDerivation.Combination -> {
                val coefficients = HashMap<SourceCoordinate, BigFraction>()
                var rhs = BigFraction.ZERO
                var strict = false
                for (term in proof.terms) {
                    if (!pay() || term.weight < BigFraction.ZERO) return null
                    val row = linear(term.derivation, depth + 1) ?: return null
                    for ((coordinate, value) in row.coefficients) {
                        if (!pay(2, 96)) return null
                        coefficients[coordinate] = (coefficients[coordinate] ?: BigFraction.ZERO) + value * term.weight
                    }
                    rhs += row.rhs * term.weight
                    strict = strict || (!term.weight.isZero && row.strict)
                }
                SourceInequality(coefficients, rhs, strict)
            }
            else -> null
        }
    }

    private fun render(proof: SourceDerivation): String = when (proof) {
        is SourceDerivation.Premise -> proof.id
        is SourceDerivation.Assumption -> "assume/${proof.coordinate.id}/${proof.upper}"
        is SourceDerivation.Combination -> proof.terms.joinToString(",", "(", ")") {
            "${it.weight}*${render(it.derivation)}"
        }
        else -> error("unexpected nonlinear term in a linear diagnostic")
    }
}

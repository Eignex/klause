package com.eignex.klause.bench.profile

import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.div
import com.eignex.util.numbers.times

internal class InitialBinaryProjection(
    private val source: SourceProofContext,
    private val stop: ExecutionControl,
    private val charge: (Long, Long) -> Unit,
) {
    private data class Side(val coordinate: SourceCoordinate, val upper: Boolean)
    private data class Bound(val rhs: BigFraction, val proof: SourceDerivation, val steps: Int)
    private data class Row(val name: String, val inequality: SourceInequality)
    private data class Elimination(val term: SourceDerivation.Combination.Term, val contribution: BigFraction,
        val steps: Int)

    private val bounds = mutableMapOf<Side, Bound>()

    fun project(): Map<String, SourceInequality> {
        val rows = source.premises.entries.mapNotNull { (name, premise) ->
            if (premise.guards.isEmpty() && premise.integerPins.isEmpty() &&
                !premise.inequality.strict && premise.inequality.coefficients.size in 1..16
            ) Row(name, premise.inequality) else null
        }
        repeat(3) {
            val previous = bounds.toMap()
            for (row in rows) {
                if (stop()) return emptyMap()
                val coefficients = row.inequality.coefficients
                charge(8L * (coefficients.size + 1), 0)
                val available = coefficients.mapValues { (coordinate, value) ->
                    eliminate(previous, coordinate, value)
                }
                val missing = available.filterValues { it == null }.keys
                if (missing.size > 1) continue
                val contribution = available.values.filterNotNull().fold(BigFraction.ZERO) { sum, elimination ->
                    sum + elimination.contribution
                }
                for ((coordinate, value) in coefficients) {
                    if (missing.isNotEmpty() && coordinate !in missing) continue
                    val eliminated = available.filterKeys { it != coordinate }.values.filterNotNull()
                    val steps = 2 + eliminated.sumOf { it.steps }
                    if (steps > 64 || stop()) continue
                    val magnitude = if (value > BigFraction.ZERO) value else value.negated()
                    val rhs = (row.inequality.rhs + contribution -
                        (available[coordinate]?.contribution ?: BigFraction.ZERO)) / magnitude
                    val side = Side(coordinate, value > BigFraction.ZERO)
                    if (bounds[side]?.let { it.rhs <= rhs } == true) continue
                    charge(16L * steps, 128L * (eliminated.size + 2))
                    val multiplier = magnitude.reciprocal()
                    val cited = SourceDerivation.Combination.Term(multiplier, SourceDerivation.Premise(row.name))
                    val terms = listOf(cited) + eliminated.map { item ->
                        item.term.copy(weight = item.term.weight * multiplier)
                    }
                    bounds[side] = Bound(rhs, SourceDerivation.Combination(terms), steps)
                }
            }
        }
        val checked = linkedMapOf<String, SourceInequality>()
        val verifier = SourceEvidenceVerifier(source)
        for (row in rows) {
            if (stop() || checked.size == 32) break
            val coefficients = row.inequality.coefficients
            val binary = coefficients.filterKeys { it.kind == SourceCoordinate.Kind.Integer }
            if (binary.isEmpty() || binary.size == coefficients.size) continue
            val removed = coefficients.filterKeys { it.kind == SourceCoordinate.Kind.Real }
            val elimination = removed.mapNotNull { (coordinate, value) -> eliminate(bounds, coordinate, value) }
            val steps = 2 + elimination.sumOf { it.steps }
            if (elimination.size != removed.size || steps > 128) continue
            charge(16L * steps, 128L * (elimination.size + binary.size + 2))
            val rhs = elimination.fold(row.inequality.rhs) { sum, item -> sum + item.contribution }
            val maximum = binary.values.fold(BigFraction.ZERO) { sum, value ->
                if (value > BigFraction.ZERO) sum + value else sum
            }
            if (rhs >= maximum) continue
            val projected = SourceInequality(binary, rhs)
            val cited = SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise(row.name))
            val proof = SourceDerivation.Combination(listOf(cited) + elimination.map { it.term })
            val evidence = SourceEvidence(source.scope, SourceClaim.Consequence(projected), proof)
            if (verifier.verify(evidence, stop) == SourceEvidenceCheck.Checked && !stop()) {
                checked["initial/${row.name}"] = projected
            }
        }
        return checked
    }

    private fun eliminate(
        known: Map<Side, Bound>, coordinate: SourceCoordinate, coefficient: BigFraction,
    ): Elimination? {
        val negative = coefficient < BigFraction.ZERO
        val bound = known[Side(coordinate, upper = negative)] ?: return null
        val magnitude = if (negative) coefficient.negated() else coefficient
        return Elimination(SourceDerivation.Combination.Term(magnitude, bound.proof),
            magnitude * bound.rhs, bound.steps)
    }
}

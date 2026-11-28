package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal class LinearAuthorityCutConflict(val proof: SourceDerivation, val family: CutFamily)

internal fun LinearAuthorityQuery.selectedCutConflict(
    cancellation: ExecutionControl,
    onCost: (Long, Long) -> Unit,
    observe: (String, Long) -> Unit = { _, _ -> },
): LinearAuthorityCutConflict? {
    val meter = AggregateMeter(LinearAuthorityAggregateLimits(scalarBits = 4096), cancellation) { stage, amount ->
        if (stage == "AggregateWork") onCost(amount, 0L) else onCost(0L, amount)
    }
    return try {
        val size = cutFamilies.size + conditionalCutFamilies.size
        meter.reserve(1L + size, 128L + minOf(8, size) * 64L)
        val installed = cutFamilies.asSequence().filter { (row, family) ->
            row !in inactive && (family == CutFamily.SOURCE_AGGREGATION || family == CutFamily.AGGREGATION_MIR)
        }
        val selected = (conditionalCutFamilies.asSequence() + installed).take(8).toList()
        if (selected.isEmpty()) return null
        observe("SelectedCutBoundScans", 1L)
        val sides = CutConflictSides(this, meter, observe)
        sides.collect()
        for ((id, family) in selected) {
            val cut = cited[id].first
            observe("SelectedCutBoundCandidates", 1L)
            observe("SelectedCutBoundSupportMax", cut.supportSize.toLong())
            var residual = meter.number(cut.rhs)
            var strict = cut.strict
            meter.reserve(1L, 64L + cut.supportSize * 48L)
            val terms = ArrayList<SourceDerivation.Combination.Term>()
            terms += SourceDerivation.Combination.Term(BigFraction.ONE, cited[id].second)
            val complete = cut.forEachCoefficient { coordinate, coefficient ->
                meter.number(coefficient)
                val side = sides.opposite(coordinate, coefficient > BigFraction.ZERO)
                if (side == null) {
                    observe("SelectedCutBoundMissingSides", 1L)
                    observe("SelectedCutBoundMissing${coordinate.kind}Sides", 1L)
                    return@forEachCoefficient false
                }
                meter.arithmetic(coefficient, side.coefficient)
                val weight = meter.number(coefficient.negated() * side.coefficient.reciprocal())
                residual = meter.add(residual, meter.multiply(weight, side.rhs))
                strict = strict || side.strict
                terms += SourceDerivation.Combination.Term(weight, side.proof)
                true
            }
            if (complete) observe("SelectedCutBoundCompleteCandidates", 1L)
            if (complete && (residual < BigFraction.ZERO || (residual.isZero && strict))) {
                return LinearAuthorityCutConflict(SourceDerivation.Combination(terms), family)
            }
        }
        null
    } catch (stop: AggregateStop) {
        observe("SelectedCutBound${stop.reason}", 1L)
        null
    }
}

internal class RootCutCoverProjection(
    private val query: LinearAuthorityQuery,
    cancellation: ExecutionControl,
    onCost: (Long, Long) -> Unit,
    private val observe: (String, Long) -> Unit,
) {
    private val meter = AggregateMeter(LinearAuthorityAggregateLimits(allocation = 3L * 1024L * 1024L), cancellation) { stage, amount ->
        if (stage == "AggregateWork") {
            onCost(amount, 0L)
            observe("DenseFiniteProjectionWork", amount)
        } else {
            onCost(0L, amount)
            observe("DenseFiniteProjectionAllocation", amount)
        }
    }
    private val sides = CutConflictSides(query, meter, observe)
    private val scope = query.context.scope
    private var collected = false
    private var stopped = false

    fun project(cut: LinearAuthorityCut): SourceEvidence? {
        if (stopped) return null
        observe("DenseFiniteProjectionAttempts", 1L)
        return try {
            if (!collected) {
                sides.collect()
                collected = true
            }
            projectRow(cut.inequality, cut.derivation) ?: projectWithSourceRow(cut)
        } catch (stop: AggregateStop) {
            observe("DenseFiniteProjection" + stop.reason, 1L)
            if (stop.reason != "ScalarLimit") stopped = true
            null
        }
    }

    private fun projectWithSourceRow(cut: LinearAuthorityCut): SourceEvidence? {
        observe("DenseFiniteCorrelatedAttempts", 1L)
        val original = cut.inequality
        val workFloor = meter.remainingWork - minOf(meter.remainingWork, 8_192L)
        for ((id, entry) in query.cited.withIndex()) {
            if (meter.remainingWork <= workFloor) {
                observe("DenseFiniteCorrelatedScanLimit", 1L)
                break
            }
            meter.reserve(1L)
            val (source, premise) = entry
            if (id in query.inactive || premise !is SourceDerivation.Premise || source.supportSize < 2) continue
            meter.reserve(1L, 128L)
            val weights = linkedSetOf<BigFraction>()
            source.forEachCoefficient { coordinate, coefficient ->
                meter.reserve(1L)
                val selected = original.coefficient(coordinate)
                if (coordinate.kind == SourceCoordinate.Kind.Real && selected != null &&
                    (selected < BigFraction.ZERO) != (coefficient < BigFraction.ZERO)) {
                    val weight = meter.multiply(selected.negated(), meter.number(coefficient.reciprocal()))
                    if (weight !in weights) {
                        meter.reserve(1L, 64L)
                        weights += weight
                    }
                }
                true
            }
            for (weight in weights) {
                if (meter.remainingWork <= workFloor) break
                meter.reserve(1L + original.supportSize + source.supportSize,
                    256L + 96L * (original.supportSize + source.supportSize))
                val activity = original.coefficients.toMutableMap()
                source.forEachCoefficient { coordinate, coefficient ->
                    val value = meter.add(activity[coordinate] ?: BigFraction.ZERO, meter.multiply(weight, coefficient))
                    if (value.isZero) activity.remove(coordinate) else activity[coordinate] = value
                    true
                }
                val rhs = meter.add(original.rhs, meter.multiply(weight, source.rhs))
                val row = SourceInequality(activity, rhs, original.strict || source.strict)
                val proof = SourceDerivation.Combination(listOf(
                    SourceDerivation.Combination.Term(BigFraction.ONE, cut.derivation),
                    SourceDerivation.Combination.Term(weight, premise),
                ))
                observe("DenseFiniteCorrelatedRows", 1L)
                projectRow(row, proof, correlated = true)?.let {
                    observe("DenseFiniteCorrelatedCovered", 1L)
                    return it
                }
            }
        }
        return null
    }

    private fun projectRow(row: SourceInequality, proof: SourceDerivation,
        correlated: Boolean = false): SourceEvidence? {
        meter.reserve(1L + row.supportSize, 256L + row.supportSize * 160L)
        val activity = row.coefficients
        val integers = activity.entries.filter { it.key.kind == SourceCoordinate.Kind.Integer }
        if (integers.isEmpty()) return null
        // The strongest binary extremes maximize the chance of a short cover.
        val retaining = if (integers.size <= 8) integers else integers.sortedWith { left, right ->
            val leftSize = if (left.value < BigFraction.ZERO) left.value.negated() else left.value
            val rightSize = if (right.value < BigFraction.ZERO) right.value.negated() else right.value
            meter.arithmetic(leftSize, rightSize)
            rightSize.compareTo(leftSize)
        }.take(8)
        val coefficients = retaining.associate { it.key to meter.number(it.value) }
        var rhs = meter.number(row.rhs)
        var strict = row.strict
        val terms = arrayListOf(SourceDerivation.Combination.Term(BigFraction.ONE, proof))
        for ((coordinate, coefficient) in activity) {
            if (coordinate in coefficients) continue
            meter.number(coefficient)
            val side = sides.opposite(coordinate, needsLower = coefficient > BigFraction.ZERO)
            if (side == null) {
                observe(if (correlated) "DenseFiniteCorrelatedMissingSide"
                    else "DenseFiniteProjectionMissing" + coordinate.kind + "Side", 1L)
                return null
            }
            val weight = meter.multiply(coefficient.negated(), meter.number(side.coefficient.reciprocal()))
            rhs = meter.add(rhs, meter.multiply(weight, side.rhs))
            strict = strict || side.strict
            terms += SourceDerivation.Combination.Term(weight, side.proof)
        }
        var extreme = BigFraction.ZERO
        for (coefficient in coefficients.values) {
            if (coefficient > BigFraction.ZERO) extreme = meter.add(extreme, coefficient)
        }
        meter.arithmetic(extreme, rhs)
        if (extreme < rhs || (!strict && extreme == rhs)) {
            observe(if (correlated) "DenseFiniteCorrelatedNoCover" else "DenseFiniteProjectionNoCover", 1L)
            return null
        }
        val scale = integerScale(coefficients.values, meter, { _, _ -> })
        val normalized = coefficients.mapValues { (_, value) -> meter.multiply(value, scale) }
        val scaledRhs = meter.multiply(rhs, scale)
        val rounded = meter.number(if (strict) {
            BigFraction.of(scaledRhs.ceilInteger(), BIG_ONE) - BigFraction.ONE
        } else BigFraction.of(scaledRhs.negated().ceilInteger(), BIG_ONE).negated())
        val combination = SourceDerivation.Combination(terms)
        val scaled = if (scale == BigFraction.ONE) combination else SourceDerivation.Combination(
            listOf(SourceDerivation.Combination.Term(scale, combination)))
        val consequence = SourceClaim.Consequence(SourceInequality(normalized, rounded))
        observe("DenseFiniteProjectionCovered", 1L)
        return SourceEvidence(scope, consequence, SourceDerivation.IntegerRounding(scaled))
    }
}

private class CutConflictSide(
    val coefficient: BigFraction,
    val rhs: BigFraction,
    val value: BigFraction,
    val strict: Boolean,
    val proof: SourceDerivation,
    val projected: Boolean = false,
)

private class CutConflictSides(
    private val query: LinearAuthorityQuery,
    private val meter: AggregateMeter,
    private val observe: (String, Long) -> Unit,
) {
    private val lower = HashMap<SourceCoordinate, CutConflictSide>()
    private val upper = HashMap<SourceCoordinate, CutConflictSide>()

    fun collect() {
        for ((id, entry) in query.cited.withIndex()) {
            meter.reserve(1L)
            if (id in query.inactive || id in query.cutFamilies || entry.first.supportSize != 1) continue
            val row = entry.first
            val coordinate = checkNotNull(row.singleCoordinate())
            val coefficient = checkNotNull(row.coefficient(coordinate))
            meter.number(coefficient)
            meter.number(row.rhs)
            meter.arithmetic(row.rhs, coefficient)
            meter.reserve(1L, 128L)
            val side = CutConflictSide(coefficient, row.rhs,
                meter.number(row.rhs * coefficient.reciprocal()), row.strict, entry.second)
            val sides = if (coefficient < BigFraction.ZERO) lower else upper
            if (improves(side, sides[coordinate])) {
                meter.reserve(1L, 64L)
                sides[coordinate] = side
            }
        }
    }

    fun opposite(coordinate: SourceCoordinate, needsLower: Boolean): CutConflictSide? {
        val sides = if (needsLower) lower else upper
        sides[coordinate]?.let { return it }
        var best: CutConflictSide? = null
        for ((id, entry) in query.cited.withIndex()) {
            meter.reserve(1L)
            val row = entry.first
            if (id in query.inactive || id in query.cutFamilies || row.supportSize !in 2..128) continue
            val coefficient = row.coefficient(coordinate) ?: continue
            meter.number(coefficient)
            if ((coefficient < BigFraction.ZERO) != needsLower) continue
            observe("SelectedCutBoundProjectionRows", 1L)
            var residual = meter.number(row.rhs)
            var strict = row.strict
            meter.reserve(row.supportSize.toLong(), 256L + row.supportSize * 64L)
            val terms = ArrayList<SourceDerivation.Combination.Term>()
            terms += SourceDerivation.Combination.Term(BigFraction.ONE, entry.second)
            val complete = row.forEachCoefficient { other, weight ->
                meter.reserve(1L)
                if (other == coordinate) return@forEachCoefficient true
                meter.number(weight)
                val side = (if (weight > BigFraction.ZERO) lower else upper)[other]
                if (side == null || side.projected) {
                    return@forEachCoefficient false
                }
                meter.arithmetic(weight, side.coefficient)
                val multiplier = meter.number(weight.negated() * side.coefficient.reciprocal())
                residual = meter.add(residual, meter.multiply(multiplier, side.rhs))
                strict = strict || side.strict
                terms += SourceDerivation.Combination.Term(multiplier, side.proof)
                true
            }
            if (complete) {
                meter.arithmetic(residual, coefficient)
                val projected = CutConflictSide(coefficient, residual,
                    meter.number(residual * coefficient.reciprocal()), strict,
                    SourceDerivation.Combination(terms), projected = true)
                observe("SelectedCutBoundProjectedSides", 1L)
                if (improves(projected, best)) best = projected
            }
        }
        if (best != null) {
            meter.reserve(1L, 128L)
            sides[coordinate] = best
        }
        return best
    }

    private fun improves(candidate: CutConflictSide, previous: CutConflictSide?): Boolean {
        if (previous == null) return true
        meter.arithmetic(candidate.value, previous.value)
        val stronger = if (candidate.coefficient < BigFraction.ZERO) {
            candidate.value > previous.value
        } else {
            candidate.value < previous.value
        }
        return stronger ||
            (candidate.value == previous.value && candidate.strict && !previous.strict)
    }
}

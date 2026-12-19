package com.eignex.klause.lp.cut

import com.eignex.klause.lp.commonRowDenominator
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.rowDivisor
import com.eignex.klause.lp.scaledRowCoefficient
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRoundingLimit
import com.eignex.klause.solver.evidence.mixedIntegerRounding
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength

/**
 * Source-level cut produced in `lp/cut` with an exact [SourceDerivation] proof so open/exact linear
 * routes separate exclusively through `lp/cut` without a parallel cut framework.
 */
internal class SourceModelCut(
    val owner: Int,
    val inequality: SourceInequality,
    val derivation: SourceDerivation,
    val mixed: Boolean = false,
    owners: Set<Int> = setOf(owner),
    val family: CutFamily = if (mixed) CutFamily.SOURCE_MIXED_ROUNDING else CutFamily.SOURCE_ROUNDING,
) {
    val owners: Set<Int> = owners.toSet()

    init {
        require(owner in this.owners && this.owners.all { it >= 0 })
    }
}

/**
 * Bounded exact integer rounding and mixed-integer rounding cuts over a [SourceProofContext],
 * owned by `lp/cut`.
 */
internal class SourceModelCuts private constructor(
    val rows: List<SourceModelCut>,
    val work: Long,
    val observations: Map<String, Long>,
) {
    fun withAdditional(
        additional: List<SourceModelCut>,
        maximumCandidates: Int = Int.MAX_VALUE,
    ): SourceModelCuts {
        require(maximumCandidates >= additional.size)
        val retained = minOf(rows.size, maximumCandidates - additional.size)
        if (additional.isEmpty() && retained == rows.size) return this
        val combined = ArrayList<SourceModelCut>(retained + additional.size)
        for (index in 0 until retained) combined.add(rows[index])
        for (cut in additional) combined.add(cut)
        return SourceModelCuts(combined, work, observations)
    }

    companion object {
        fun replay(rows: List<SourceModelCut>): SourceModelCuts {
            require(rows.size <= 64)
            return SourceModelCuts(rows, 0L, emptyMap())
        }

        fun prepare(
            source: SourceProofContext,
            cancellation: ExecutionControl,
            maximumWork: Long = 65_536L,
            onWork: (Long) -> Unit = {},
        ): SourceModelCuts? {
            var work = 0L
            try {
                if (cancellation()) return null
                val cuts = ArrayList<SourceModelCut>()
                val observations = linkedMapOf(
                    "MixedRowsVisited" to 0L,
                    "MixedEligibleRows" to 0L,
                    "MixedMissingBounds" to 0L,
                    "MixedIntegralShiftedRhs" to 0L,
                    "MixedRetentionLimited" to 0L,
                    "MixedWidthLimited" to 0L,
                    "BoundScanLimited" to 0L,
                    "RowScanLimited" to 0L,
                )
                fun observe(name: String) {
                    observations[name] = (observations[name] ?: 0L) + 1L
                }
                val bounds = HashMap<Pair<SourceCoordinate, Boolean>, Pair<SourceInequality, SourceDerivation>>()
                for ((id, premise) in source.premises) {
                    if (cancellation()) return null
                    val row = premise.inequality
                    val cost = if (row.supportSize == 1) 2L else 1L
                    if (cost > minOf(32_768L, maximumWork) - work) {
                        observe("BoundScanLimited")
                        break
                    }
                    work += cost
                    if (row.supportSize != 1) continue
                    val (coordinate, coefficient) = row.coefficients.entries.singleOrNull() ?: continue
                    if (coordinate.kind != SourceCoordinate.Kind.Real ||
                        premise.guards.isNotEmpty() || premise.integerPins.isNotEmpty() ||
                        listOf(coefficient, row.rhs).any {
                            it.num.magnitudeBitLength() > 4096 || it.den.magnitudeBitLength() > 4096
                        }
                    ) continue
                    bounds.getOrPut(coordinate to (coefficient > BigFraction.ZERO)) {
                        row to SourceDerivation.Premise(id)
                    }
                }
                var mixedCount = 0
                for ((owner, entry) in source.premises.entries.withIndex()) {
                    if (cancellation()) return null
                    val row = entry.value.inequality
                    val coefficients = row.coefficients
                    val cost = 1L + coefficients.size * 12L
                    if (cost > maximumWork - work) {
                        observe("RowScanLimited")
                        break
                    }
                    work += cost
                    val mixed = coefficients.keys.any { it.kind == SourceCoordinate.Kind.Real }
                    if (coefficients.isEmpty() || coefficients.keys.any { it.kind == SourceCoordinate.Kind.Boolean }) {
                        continue
                    }
                    val values = coefficients.values
                    if ((values + row.rhs).any {
                            it.num.magnitudeBitLength() > 4096 || it.den.magnitudeBitLength() > 4096
                        }
                    ) continue
                    val integerValues = coefficients.filterKeys { it.kind == SourceCoordinate.Kind.Integer }.values
                    if (integerValues.isEmpty()) continue
                    if (mixed) observe("MixedRowsVisited")
                    val scale = commonRowDenominator(
                        integerValues,
                        before = { _, _ -> if (cancellation()) return null },
                        accept = { it.magnitudeBitLength() <= 4096 },
                    ) ?: continue
                    val divisor = rowDivisor(integerValues, coefficient = { value ->
                        if (cancellation()) return null
                        value.scaledRowCoefficient(scale)
                    })
                    if (divisor.isZero()) continue
                    val multiplier = BigFraction.of(scale, divisor)
                    val normalized = SourceInequality(
                        coefficients.mapValues { (_, value) -> value * multiplier },
                        row.rhs * multiplier,
                        row.strict,
                    )
                    val combination = SourceDerivation.Combination(
                        listOf(SourceDerivation.Combination.Term(multiplier, SourceDerivation.Premise(entry.key))),
                    )
                    if (mixed) {
                        val sides = coefficients.filterKeys { it.kind == SourceCoordinate.Kind.Real }
                            .map { (id, value) ->
                                bounds[id to (value > BigFraction.ZERO)] ?: bounds[id to (value < BigFraction.ZERO)]
                            }
                        if (sides.any { it == null }) {
                            observe("MixedMissingBounds")
                            continue
                        }
                        val selected = sides.filterNotNull()
                        val conclusion = try {
                            mixedIntegerRounding(normalized, selected.map { it.first }, cancellation)
                        } catch (_: SourceRoundingLimit) {
                            observe("MixedWidthLimited")
                            continue
                        }
                        if (cancellation()) return null
                        if (conclusion == null) {
                            observe("MixedIntegralShiftedRhs")
                            continue
                        }
                        observe("MixedEligibleRows")
                        if (mixedCount >= 64) {
                            observe("MixedRetentionLimited")
                            continue
                        }
                        if ((conclusion.coefficients.values + conclusion.rhs).any {
                                it.num.magnitudeBitLength() > 4096 || it.den.magnitudeBitLength() > 4096
                            }
                        ) {
                            observe("MixedWidthLimited")
                            continue
                        }
                        val proof = SourceDerivation.MixedIntegerRounding(combination, selected.map { it.second })
                        cuts += SourceModelCut(owner, conclusion, proof, mixed = true)
                        mixedCount++
                        continue
                    }
                    val scaled = row.rhs * multiplier
                    val rhs = if (row.strict) BigFraction.of(scaled.ceilInteger(), BIG_ONE) - BigFraction.ONE
                    else BigFraction.of(scaled.negated().ceilInteger(), BIG_ONE).negated()
                    if (rhs == scaled && !row.strict) continue
                    val conclusion = SourceInequality(coefficients.mapValues { (_, value) -> value * multiplier }, rhs)
                    val proof = SourceDerivation.IntegerRounding(combination)
                    cuts += SourceModelCut(owner, conclusion, proof)
                }
                return SourceModelCuts(cuts, work, observations)
            } finally {
                onWork(work)
            }
        }
    }
}

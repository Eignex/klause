package com.eignex.klause.evidence

import com.eignex.util.numbers.BigFraction

internal fun inequality(
    rhs: Long,
    vararg coefficients: Pair<SourceCoordinate, Long>,
    strict: Boolean = false,
): SourceInequality = SourceInequality(
    coefficients.associate { (coordinate, value) -> coordinate to BigFraction.ofLong(value) },
    BigFraction.ofLong(rhs),
    strict,
)

internal fun premise(
    rhs: Long,
    vararg coefficients: Pair<SourceCoordinate, Long>,
    strict: Boolean = false,
    guards: Map<Int, Boolean> = emptyMap(),
    pins: Map<SourceCoordinate, BigFraction> = emptyMap(),
): SourcePremise = SourcePremise(inequality(rhs, *coefficients, strict = strict), guards, pins)

// The sum of the derived inequalities, each with weight one.
internal fun unitSum(vararg proofs: SourceDerivation): SourceDerivation =
    SourceDerivation.Combination(proofs.map { SourceDerivation.Combination.Term(BigFraction.ONE, it) })

// Verifies the claim in the scope of this context.
internal fun SourceProofContext.check(claim: SourceClaim, proof: SourceDerivation): SourceEvidenceCheck =
    SourceEvidenceVerifier(this).verify(SourceEvidence(scope, claim, proof))

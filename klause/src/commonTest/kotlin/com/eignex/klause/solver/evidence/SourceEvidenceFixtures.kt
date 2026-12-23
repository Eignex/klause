package com.eignex.klause.solver.evidence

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

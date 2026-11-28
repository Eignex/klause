package com.eignex.klause.solver.evidence

import com.eignex.util.numbers.BigFraction

internal fun SourceProofContext.hasDeclaredBinarySides(coordinate: SourceCoordinate): Boolean {
    if (coordinate.kind != SourceCoordinate.Kind.Integer) return false
    val lower = premise("int/${coordinate.id}/lower") ?: return false
    val upper = premise("int/${coordinate.id}/upper") ?: return false
    return lower.isBinarySide(coordinate, BigFraction.MINUS_ONE, BigFraction.ZERO) &&
        upper.isBinarySide(coordinate, BigFraction.ONE, BigFraction.ONE)
}

private fun SourcePremise.isBinarySide(coordinate: SourceCoordinate, coefficient: BigFraction,
    rhs: BigFraction): Boolean = guards.isEmpty() && integerPins.isEmpty() && !inequality.strict &&
    inequality.supportSize == 1 && inequality.coefficient(coordinate) == coefficient && inequality.rhs == rhs

package com.eignex.klause.bnb.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun SourceProofContext.linearValue(sample: Sample, cancellation: ExecutionControl): BigFraction? {
    if (cancellation() || !affineObjectiveAvailable) return null
    var value = objectiveConstant
    for ((coordinate, weight) in objective) {
        if (cancellation()) return null
        val scalar = when (coordinate.kind) {
            SourceCoordinate.Kind.Boolean -> {
                if (coordinate.id !in 0 until sample.numBoolVars) return null
                if (sample.boolValue(coordinate.id)) BigFraction.ONE else BigFraction.ZERO
            }
            SourceCoordinate.Kind.Integer -> {
                if (coordinate.id !in 0 until sample.numIntVars) return null
                BigFraction.ofInteger(sample.exactIntValue(coordinate.id))
            }
            SourceCoordinate.Kind.Real -> sample.exactReals?.getOrNull(coordinate.id) ?: return null
        }
        value += weight * scalar
    }
    return value
}

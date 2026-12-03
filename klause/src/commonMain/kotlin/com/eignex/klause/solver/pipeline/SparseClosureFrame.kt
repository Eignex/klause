package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put

internal fun sparseClosureFrame(
    source: SourceProofContext,
    center: Sample,
    candidate: Sample,
    offer: Pair<Long, BigFraction>,
    rejection: SourceEvidenceCheck.Rejected,
    allowance: Long,
    remainingWork: Long,
    remainingAllocation: Long,
    workBeforeCapture: Long,
    privateCutoff: BigFraction?,
): JsonObject {
    val premises = source.premises.entries.toList()
    val condition = source.scope.condition
    val ordinal = rejection.reason.substringAfterLast(' ').toIntOrNull()
    val rejected = ordinal?.let(premises::getOrNull)
    return buildJsonObject {
        put("schema", "klause-sparse-closure-frame-v1")
        put("revision", source.scope.revision.identity)
        put("sourceSemantics", source.scope.revision.semantics)
        put("objectiveIdentity", source.scope.objective?.identity)
        put("objectiveSense", source.scope.objective?.sense?.name)
        put("offeredVersion", offer.first)
        put("offeredCutoff", offer.second.toString())
        put("privateCutoff", privateCutoff?.toString())
        put("turnAllowance", allowance)
        put("remainingWork", remainingWork)
        put("remainingAllocation", remainingAllocation)
        put("ownerWorkBeforeCapture", workBeforeCapture)
        put("rejection", rejection.reason)
        if (rejected != null) {
            put("rejectedRow", rejected.key)
            val row = rejected.value.inequality
            val activity = row.coefficients.entries.fold(BigFraction.ZERO) { sum, (coordinate, coefficient) ->
                sum + coefficient * coordinateValue(center, coordinate)
            }
            put("rejectedActivity", activity.toString())
            put("rejectedResidual", (activity - row.rhs).toString())
        }
        put("coordinateOrder", JsonArray(source.coordinates.map { JsonPrimitive(it.frameKey()) }))
        put("center", framePoint(center))
        put("candidate", framePoint(candidate))
        put("objective", frameTerms(source.objective))
        put("objectiveConstant", source.objectiveConstant.toString())
        put("condition", buildJsonObject {
            put("bools", JsonObject(condition.bools.mapKeys { it.key.toString() }.mapValues { JsonPrimitive(it.value) }))
            put("lower", frameTerms(condition.lower))
            put("upper", frameTerms(condition.upper))
            put("integerRows", JsonArray(condition.integerRows.map(::frameRow)))
        })
        put("premises", JsonArray(premises.map { (id, premise) ->
            buildJsonObject {
                put("id", id)
                put("row", frameRow(premise.inequality))
                put("guards", JsonObject(premise.guards.mapKeys { it.key.toString() }
                    .mapValues { JsonPrimitive(it.value) }))
                put("integerPins", frameTerms(premise.integerPins))
            }
        }))
    }
}

internal fun framePoint(sample: Sample): JsonObject = buildJsonObject {
    put("bools", JsonArray((0 until sample.numBoolVars).map { JsonPrimitive(sample.boolValue(it)) }))
    put("integers", JsonArray((0 until sample.numIntVars).map { JsonPrimitive(sample.exactIntValue(it).toString()) }))
    put("reals", JsonArray(requireNotNull(sample.exactReals).map { JsonPrimitive(it.toString()) }))
}

private fun frameRow(row: SourceInequality): JsonObject = buildJsonObject {
    put("terms", frameTerms(row.coefficients))
    put("rhs", row.rhs.toString())
    put("strict", row.strict)
}

private fun frameTerms(terms: Map<SourceCoordinate, BigFraction>): JsonObject =
    JsonObject(terms.mapKeys { it.key.frameKey() }.mapValues { JsonPrimitive(it.value.toString()) })

private fun SourceCoordinate.frameKey(): String = "${kind.name}:$id"

private fun coordinateValue(sample: Sample, coordinate: SourceCoordinate): BigFraction = when (coordinate.kind) {
    SourceCoordinate.Kind.Boolean -> if (sample.boolValue(coordinate.id)) BigFraction.ONE else BigFraction.ZERO
    SourceCoordinate.Kind.Integer -> BigFraction.of(sample.exactIntValue(coordinate.id), BIG_ONE)
    SourceCoordinate.Kind.Real -> requireNotNull(sample.exactReals)[coordinate.id]
}

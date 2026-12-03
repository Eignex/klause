package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.boolean
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long
import kotlinx.serialization.json.longOrNull
import kotlinx.serialization.json.put
import kotlin.time.Duration.Companion.nanoseconds

internal fun replaySparseClosure(
    source: SourceProofContext,
    frame: JsonObject,
    originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
    reroute: Boolean,
    recenter: Boolean,
    cancellation: ExecutionControl,
): JsonObject {
    val center = readFrameSample(frame.getValue("center").jsonObject)
    val cutoff = frame.getValue("offeredCutoff").jsonPrimitive.content.exactFraction()
    val limit = frame.getValue("remainingWork").jsonPrimitive.long
    val allocation = frame.getValue("remainingAllocation").jsonPrimitive.long
    val failure = SourceEvidenceCheck.Rejected(frame.getValue("rejection").jsonPrimitive.content)
    val version = frame.getValue("offeredVersion").jsonPrimitive.long
    val rebuilt = sparseClosureFrame(source, center, center, version to cutoff, failure, limit, limit,
        allocation, 0L, null)
    val boundFields = listOf("sourceSemantics", "objectiveSense", "coordinateOrder", "objective", "objectiveConstant",
        "condition", "premises")
    val mismatch = boundFields.firstOrNull { rebuilt[it] != frame[it] }
    if (mismatch != null) return buildJsonObject {
        put("status", "FrameMismatch")
        put("field", mismatch)
    }

    val remainingWall = frame["remainingWallNanos"]?.jsonPrimitive?.longOrNull
    val stop = if (remainingWall == null) cancellation
    else cancellation or ExecutionControl.after(remainingWall.nanoseconds)
    val funding = SourceLpFunding(limit, allocation).also { it.grant(limit) }
    val budget = SourceLpBudget(funding = funding)
    val verifier = SourceEvidenceVerifier(source.withLinearAuthority())
    val control = BoundedIncumbentCheck(budget, stop)
    fun evaluate(sample: Sample): JsonObject {
        val checked = verifier.verify(SourceEvidence(source.scope, SourceClaim.Witness(sample),
            SourceDerivation.SourceWitness), control)
        val value = if (checked == SourceEvidenceCheck.Checked && !control()) source.linearValue(sample, control) else null
        val accepted = value != null && !control() && originalCheck(sample, value, control) && !control()
        return buildJsonObject {
            put("workingCheck", checked.toString())
            put("working", value?.toString())
            put("original", value?.toString().takeIf { accepted })
            if (accepted) put("checkedWitness", framePoint(sample))
        }
    }

    var status = "Completed"
    var baseline: JsonObject? = null
    var closure: JsonObject? = null
    var closed: List<Int> = emptyList()
    var checkedPaths = 0
    val acceptedPaths = mutableListOf<JsonObject>()
    var pathLength: Int? = null
    val networks = mutableListOf<FrozenCapacityReroute>()
    var stopped: String? = null
    val failedWorkingChecks = linkedMapOf<String, Int>()
    fun proposeFrom(anchor: Sample, anchorValue: BigFraction): Sample? {
        val network = FrozenCapacityReroute.capture(source, anchor, funding, control) ?: return null
        networks += network
        var retained: Sample? = null
        network.propose(funding, control) { sample, integer, length ->
            checkedPaths++
            val checked = evaluate(sample)
            val value = checked.readOriginalValue()
            if (value != null && value < cutoff && value < anchorValue) {
                acceptedPaths += buildJsonObject {
                    put("coordinate", integer)
                    put("pathLength", length)
                    put("from", anchorValue.toString())
                    put("original", value.toString())
                    put("work", funding.spent)
                }
                retained = sample
                closure = checked
                closed = closed + integer
                pathLength = length
                status = "Completed"
                true
            } else {
                val stage = when {
                    value != null -> "OriginalNotImproving"
                    checked["working"] != JsonNull -> "OriginalUnavailable"
                    else -> checked.getValue("workingCheck").jsonPrimitive.content
                }
                failedWorkingChecks[stage] = (failedWorkingChecks[stage] ?: 0) + 1
                false
            }
        }
        return retained
    }
    try {
        baseline = evaluate(center)
        val originalCenter = baseline.readOriginalValue()
        if (originalCenter == null) status = "CenterRejected"
        else {
            val proposal = frozenClosures(source, center, funding, control)
            if (proposal == null) status = "NoSupportedClosure"
            else {
                closure = evaluate(proposal.sample)
                closed = proposal.closed
            }
            if (reroute && (closure?.readOriginalValue()?.let { it < cutoff && it < originalCenter } != true)) {
                val first = proposeFrom(center, originalCenter)
                if (first == null) status = "NoCheckedReroute"
                else if (recenter && !control()) {
                    proposeFrom(first, requireNotNull(closure?.readOriginalValue()))
                }
            }
        }
    } catch (_: IncumbentCheckExhausted) {
        stopped = "CheckAllowanceSpent"
    }
    if (stop()) stopped = "DeadlineSpent"
    if (funding.paused && stopped == null) stopped = "CheckAllowanceSpent"
    val centerValue = baseline?.readOriginalValue()
    val closureValue = closure?.readOriginalValue()
    if (closureValue == null && stopped != null) status = stopped
    return buildJsonObject {
        put("status", status)
        put("stop", stopped)
        put("offeredVersion", version)
        put("cutoff", cutoff.toString())
        put("center", baseline ?: JsonNull)
        put("candidate", closure ?: JsonNull)
        put("closedCoordinates", JsonArray(closed.map(::JsonPrimitive)))
        put("saving", if (centerValue != null && closureValue != null) (centerValue - closureValue).toString() else null)
        put("networkRecognized", networks.isNotEmpty())
        put("supplyRows", networks.firstOrNull()?.supplyRows ?: 0)
        put("networkPasses", networks.size)
        put("testedClosures", networks.sumOf { it.testedClosures })
        put("foundPaths", networks.sumOf { it.foundPaths })
        put("checkedPaths", checkedPaths)
        put("acceptedPaths", JsonArray(acceptedPaths))
        put("pathLength", pathLength)
        put("failedChecks", JsonObject(failedWorkingChecks.mapValues { JsonPrimitive(it.value) }))
        put("strictOriginalImprovement", status == "Completed" && centerValue != null &&
            closureValue != null && closureValue < centerValue && closureValue < cutoff)
        put("workLimit", limit)
        put("work", funding.spent)
        put("allocationLimit", allocation)
        put("allocation", funding.allocated)
        put("remainingWallNanos", remainingWall)
    }
}

private data class FrozenClosures(val sample: Sample, val closed: List<Int>)

private fun frozenClosures(
    source: SourceProofContext,
    sample: Sample,
    funding: SourceLpFunding,
    control: ExecutionControl,
): FrozenClosures? {
    val columns = sample.numIntVars
    if (control() || !funding.reserveAllocation(512L + 112L * (columns + sample.numRealVars))) return null
    control.charge(1L + source.premiseCount.toLong() * 32L + columns * 8L)
    val directCosts = source.objective.filterKeys { it.kind == SourceCoordinate.Kind.Integer }.mapKeys { it.key.id }
    val bridgedCosts = if (directCosts.isEmpty()) JointCapacityPoseRank.activationCosts(source, control) else null
    val costs = bridgedCosts ?: directCosts
    val linked = BooleanArray(columns)
    val loaded = BooleanArray(columns)
    val exactReals = requireNotNull(sample.exactReals)
    for (premise in source.premises.values) {
        if (control()) return null
        val row = premise.inequality
        if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict ||
            row.supportSize != 2 || !row.rhs.isZero
        ) continue
        val terms = row.coefficients.entries
        val integer = terms.singleOrNull { it.key.kind == SourceCoordinate.Kind.Integer } ?: continue
        val real = terms.singleOrNull { it.key.kind == SourceCoordinate.Kind.Real } ?: continue
        if (integer.value >= BigFraction.ZERO || real.value <= BigFraction.ZERO) continue
        val coordinate = integer.key.id
        if (coordinate !in linked.indices || real.key.id !in exactReals.indices) continue
        linked[coordinate] = true
        if (!exactReals[real.key.id].isZero) loaded[coordinate] = true
    }
    val eligible = costs.entries.filter { (column, cost) ->
        column in linked.indices && linked[column] && !loaded[column] &&
            cost > BigFraction.ZERO && sample.exactIntValue(column) == BIG_ONE
    }
    val selected = listOfNotNull(eligible.maxWithOrNull(Comparator { first, second -> first.value.compareTo(second.value) }))
    if (selected.isEmpty() || control()) return null
    control.charge(16L * selected.size)
    val savings = selected.fold(BigFraction.ZERO) { sum, entry -> sum + entry.value }
    val integers = sample.ints
    for (entry in selected) integers[entry.key] = 0L
    val reals = exactReals.toMutableList()
    if (bridgedCosts != null) {
        val objective = source.objective.keys.single()
        val coefficient = source.premises.values.firstNotNullOfOrNull { premise ->
            if (control()) return null
            if (premise.guardCount != 0 || premise.integerPinCount != 0 || premise.inequality.strict) null
            else premise.inequality.coefficient(objective)?.takeIf { it < BigFraction.ZERO }
        } ?: return null
        reals[objective.id] += savings * coefficient.reciprocal()
    }
    val proposed = sample.copy(ints = integers, exactInts = null, exactReals = reals,
        reals = DoubleArray(reals.size) { reals[it].toDouble() })
    return FrozenClosures(proposed, selected.map { it.key })
}

private fun JsonObject.readOriginalValue(): BigFraction? =
    this["original"]?.jsonPrimitive?.content?.takeUnless { it == "null" }?.exactFraction()

private fun readFrameSample(frame: JsonObject): Sample {
    val bools = frame.getValue("bools").jsonArray.map { it.jsonPrimitive.boolean }.toBooleanArray()
    val integers = frame.getValue("integers").jsonArray.map { it.jsonPrimitive.content.toLong() }.toLongArray()
    val reals = frame.getValue("reals").jsonArray.map { it.jsonPrimitive.content.exactFraction() }
    return Sample(bools, integers, DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals)
}

private fun String.exactFraction(): BigFraction {
    val numerator = parseBigInt(substringBefore('/'))
    val divisor = substringAfter('/', "")
    return BigFraction.of(numerator, if (divisor.isEmpty()) BIG_ONE else parseBigInt(divisor))
}

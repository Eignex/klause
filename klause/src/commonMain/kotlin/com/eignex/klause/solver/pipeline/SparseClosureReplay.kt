package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.boolean
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long
import kotlinx.serialization.json.put

internal fun replaySparseClosure(
    source: SourceProofContext,
    frame: JsonObject,
    originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
    allowFreeAxes: Boolean,
    cancellation: ExecutionControl,
): JsonObject {
    val center = readFrameSample(frame.getValue("center").jsonObject)
    val candidate = readFrameSample(frame.getValue("candidate").jsonObject)
    val cutoff = frame.getValue("offeredCutoff").jsonPrimitive.content.exactFraction()
    val limit = frame.getValue("remainingWork").jsonPrimitive.long
    val allocation = frame.getValue("remainingAllocation").jsonPrimitive.long
    val failure = SourceEvidenceCheck.Rejected(frame.getValue("rejection").jsonPrimitive.content)
    val version = frame.getValue("offeredVersion").jsonPrimitive.long
    val rebuilt = sparseClosureFrame(source, center, candidate, version to cutoff, failure, limit, limit,
        allocation, 0L, null)
    val boundFields = listOf("sourceSemantics", "objectiveSense", "coordinateOrder", "objective", "objectiveConstant",
        "condition", "premises", "rejectedRow", "rejectedResidual")
    val mismatch = boundFields.firstOrNull { rebuilt[it] != frame[it] }
    if (mismatch != null) return buildJsonObject {
        put("status", "FrameMismatch")
        put("field", mismatch)
    }

    val funding = SourceLpFunding(limit, allocation).also { it.grant(limit) }
    val budget = SourceLpBudget(funding = funding)
    val stages = linkedMapOf<String, Long>()
    val verifier = SourceEvidenceVerifier(source.withLinearAuthority())
    val control = BoundedIncumbentCheck(budget, cancellation)
    val arithmetic = CapacityClosureArithmetic(funding, control)
    fun check(sample: Sample): SourceEvidenceCheck =
        verifier.verify(SourceEvidence(source.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness), control)

    fun observe(stage: String, cost: Long) {
        stages[stage] = (stages[stage] ?: 0L) + cost
    }

    fun evaluate(sample: Sample, initial: SourceEvidenceCheck): JsonObject {
        var projectedCheck: SourceEvidenceCheck? = null
        val exact = if (initial == SourceEvidenceCheck.Checked) sample else if (!control()) {
            val projected = projectCapacityCenterBounds(source, sample, funding, control, arithmetic, ::observe)
            if (projected != null) projectedCheck = check(projected)
            if (projectedCheck == SourceEvidenceCheck.Checked) projected
            else repairCapacityCenterEqualities(source, projected ?: sample, funding, control, arithmetic,
                ::observe, borrowPairs = true, allowFreeAxes = allowFreeAxes)
        } else null
        val checked = exact?.takeIf {
            it.ints.contentEquals(sample.ints) && it.bools.contentEquals(sample.bools) &&
                !control() && check(it) == SourceEvidenceCheck.Checked
        }
        val value = checked?.let { source.linearValue(it, control) }
        val accepted = value != null && !control() && originalCheck(requireNotNull(checked), value, control) &&
            !control()
        return buildJsonObject {
            put("before", initial.toString())
            put("afterBoundProjection", projectedCheck?.toString())
            put("working", value?.toString())
            put("original", value?.toString().takeIf { accepted })
            put("withinCutoff", accepted && requireNotNull(value) < cutoff)
            if (accepted) put("checkedWitness", framePoint(requireNotNull(checked)))
        }
    }

    var status = "Completed"
    var baseline: JsonObject? = null
    var closure: JsonObject? = null
    try {
        val centerBefore = check(center)
        val closureBefore = check(candidate)
        baseline = evaluate(center, centerBefore)
        closure = evaluate(candidate, closureBefore)
    } catch (_: IncumbentCheckExhausted) {
        status = "CheckAllowanceSpent"
    } catch (_: CapacityClosureArithmeticUnavailable) {
        status = "ArithmeticUnavailable"
    }
    if (funding.spent > limit || funding.allocated > allocation) status = "GrantExceeded"
    if (cancellation() && status == "Completed") status = "DeadlineSpent"
    val originalCenter = baseline?.readOriginalValue()
    val originalClosure = closure?.readOriginalValue()
    return buildJsonObject {
        put("status", status)
        put("allowFreeAxes", allowFreeAxes)
        put("offeredVersion", version)
        put("cutoff", cutoff.toString())
        put("center", baseline ?: JsonNull)
        put("candidate", closure ?: JsonNull)
        put("strictOriginalImprovement", status == "Completed" && originalCenter != null &&
            originalClosure != null && originalClosure < originalCenter && originalClosure < cutoff)
        put("workLimit", limit)
        put("work", funding.spent)
        put("allocationLimit", allocation)
        put("allocation", funding.allocated)
        put("operations", budget.operations)
        put("preparationWork", budget.measuredPreparationWork)
        put("floatWork", budget.measuredFloatWork)
        put("refinementWork", budget.measuredRefinementWork)
        put("checkingWork", budget.measuredBoundCertificationWork)
        put("stages", buildJsonObject { stages.forEach { (name, value) -> put(name, value) } })
    }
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

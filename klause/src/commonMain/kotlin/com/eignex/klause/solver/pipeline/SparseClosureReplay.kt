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
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put

internal fun replaySparseClosure(
    source: SourceProofContext,
    frame: JsonObject,
    originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
    seatFullRank: Boolean,
    cancellation: ExecutionControl,
): JsonObject {
    val live = frame.getValue("live").jsonObject
    val geometry = frame.getValue("geometry").jsonObject
    fun field(name: String): String = live.getValue(name).jsonPrimitive.content
    require(field("branch") == "true" && field("dimension") == "0")
    require(field("bools") == "{}" && field("lower") == "{}" && field("upper") == "{}" && field("rows").isEmpty())
    val integers = live.getValue("ints").jsonArray.map { it.jsonPrimitive.content.toLong() }.toLongArray()
    val reals = live.getValue("realBits").jsonArray.map { Double.fromBits(it.jsonPrimitive.content.toLong()) }.toDoubleArray()
    val received = Sample(booleanArrayOf(), integers, reals)
    val rawExact = received.copy(exactReals = reals.map { requireNotNull(BigFraction.ofDouble(it)) })
    val offeredCutoff = field("cutoff")
    val cutoff = BigFraction.of(parseBigInt(offeredCutoff.substringBefore('/')),
        parseBigInt(offeredCutoff.substringAfter('/')))
    val version = field("version").toLong()
    val work = field("work").toLong()
    val allocation = field("allocation").toLong()
    val rebuilt = sparseClosureFrame(source, rawExact, rawExact, version to cutoff,
        SourceEvidenceCheck.Rejected("captured receipt"), work, work, allocation, 0L, null)
    val boundFields = listOf("sourceSemantics", "objectiveSense", "coordinateOrder", "objective", "objectiveConstant",
        "condition", "premises")
    val mismatch = boundFields.firstOrNull { rebuilt[it] != geometry[it] }
    if (mismatch != null) return buildJsonObject {
        put("status", "FrameMismatch")
        put("field", mismatch)
    }

    val funding = SourceLpFunding(work, allocation).also { it.grant(work) }
    val budget = SourceLpBudget(funding = funding)
    val control = BoundedIncumbentCheck(budget, cancellation)
    val arithmetic = CapacityClosureArithmetic(funding, control)
    val verifier = SourceEvidenceVerifier(source.withLinearAuthority())
    val stages = linkedMapOf<String, Long>()
    var originalCenter: BigFraction? = null
    var checks = 0L
    fun observe(name: String, units: Long) {
        stages[name] = (stages[name] ?: 0L) + units
    }
    fun checkWorking(sample: Sample, checking: ExecutionControl): BigFraction? {
        arithmetic.reserve(512L + 16L * source.coordinateCount + 128L * source.premiseCount)
        val evidence = SourceEvidence(source.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
        return if (!checking() && verifier.verify(evidence, checking) == SourceEvidenceCheck.Checked)
            source.linearValue(sample, checking) else null
    }
    val trial = ExactCapacityClosureSearch(source, funding, control, arithmetic, ::checkWorking,
        { _, sample, checking -> checkWorking(sample, checking) },
        { sample, value, checking ->
            val start = funding.spent
            val accepted = originalCheck(sample, value, checking)
            observe("OriginalCheckWork", funding.spent - start)
            checks++
            if (checks == 1L && accepted) originalCenter = value
            accepted
        }, ::observe, seatFullRank = seatFullRank)
    var status = "Completed"
    val result = try {
        val support = UnloadedCapacityClosures.capture(source, received, funding, control, arithmetic)
        if (support != null && support.hasUnloadedOffer(received, control)) {
            trial.search(received, cutoff, support) { observe("ConsumedCenter", 1L) }
        } else {
            status = "NoCapacitySupport"
            null
        }
    } catch (_: IncumbentCheckExhausted) {
        status = "AllowanceSpent"
        null
    } catch (_: CapacityClosureArithmeticUnavailable) {
        status = "ArithmeticUnavailable"
        null
    }
    if (funding.spent > work || funding.allocated > allocation) status = "GrantExceeded"
    return buildJsonObject {
        put("status", status)
        put("seatFullRank", seatFullRank)
        put("liveSourceRevision", field("source"))
        put("offeredVersion", version)
        put("cutoff", cutoff.toString())
        put("workLimit", work)
        put("allocationLimit", allocation)
        put("work", funding.spent)
        put("allocation", funding.allocated)
        put("originalChecks", checks)
        put("originalCenter", originalCenter?.toString())
        put("originalCandidate", result?.value?.toString())
        if (result != null) put("checkedWitness", framePoint(result.point))
        put("stages", buildJsonObject { stages.forEach { (name, value) -> put(name, value) } })
    }
}

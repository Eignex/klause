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
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.boolean
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long
import kotlinx.serialization.json.put
import kotlin.time.TimeSource

internal fun replaySparseClosure(
    source: SourceProofContext,
    frame: JsonObject,
    originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
    recourse: Boolean,
    interval: Boolean,
    alternate: Boolean,
    bundle: Boolean,
    delta: Boolean,
    borrowPairs: Boolean,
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
    val control = BoundedIncumbentCheck(budget, cancellation)
    val workingPassBytes by lazy {
        var bytes = 512L + 16L * source.coordinateCount
        if (!source.allPremises { _, premise ->
                if (control()) return@allPremises false
                val entries = premise.inequality.supportSize.toLong() + premise.guardCount + premise.integerPinCount
                bytes += 64L + 96L * entries
                control.charge(4L + entries)
                true
            }
        ) throw IncumbentCheckExhausted()
        bytes
    }
    val verifier by lazy {
        val retained = workingPassBytes + 512L + 256L * (source.coordinateCount + source.premiseCount)
        if (!funding.reserveAllocation(retained)) throw IncumbentCheckExhausted()
        SourceEvidenceVerifier(source.withLinearAuthority())
    }
    fun check(sample: Sample): SourceEvidenceCheck {
        val copies = if (source.semanticsChecker == null) 1L else 2L
        if (!funding.reserveAllocation(copies * workingPassBytes)) throw IncumbentCheckExhausted()
        return verifier.verify(
            SourceEvidence(source.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness), control,
        )
    }

    fun observe(stage: String, cost: Long) {
        stages[stage] = (stages[stage] ?: 0L) + cost
    }

    fun evaluate(
        sample: Sample,
        initial: SourceEvidenceCheck,
        prechecked: Boolean = false,
        onChecked: (Sample) -> Unit = {},
    ): JsonObject {
        var projectedCheck: SourceEvidenceCheck? = null
        var equalityCheck: SourceEvidenceCheck? = null
        val exact = if (initial == SourceEvidenceCheck.Checked) sample else if (!control()) {
            val projected = projectFrozenRealBounds(source, sample, funding, control, ::observe)
            if (projected != null) projectedCheck = check(projected)
            if (projectedCheck == SourceEvidenceCheck.Checked) projected
            else if (recourse && projected != null && !control()) {
                val before = funding.spent
                val bytes = funding.allocated
                try {
                    val repaired = repairFrozenEqualities(source, projected, funding, control, ::observe, interval,
                        borrowPairs)
                    if (repaired != null) equalityCheck = check(repaired)
                    repaired.takeIf { equalityCheck == SourceEvidenceCheck.Checked }
                } finally {
                    observe("ActiveEqualityWork", funding.spent - before)
                    observe("ActiveEqualityAllocation", funding.allocated - bytes)
                }
            } else null
        } else null
        val checked = exact?.takeIf {
            it.ints.contentEquals(sample.ints) && it.bools.contentEquals(sample.bools) &&
                !control() && (prechecked || check(it) == SourceEvidenceCheck.Checked)
        }
        val value = checked?.let { source.linearValue(it, control) }
        val accepted = value != null && !control() && originalCheck(requireNotNull(checked), value, control) &&
            !control()
        if (accepted) onChecked(requireNotNull(checked))
        return buildJsonObject {
            put("before", initial.toString())
            put("afterBoundProjection", projectedCheck?.toString())
            put("afterActiveEqualities", equalityCheck?.toString())
            put("working", value?.toString())
            put("original", value?.toString().takeIf { accepted })
            put("withinCutoff", accepted && requireNotNull(value) < cutoff)
            if (accepted) put("checkedWitness", framePoint(requireNotNull(checked)))
        }
    }

    var status = "Completed"
    var baseline: JsonObject? = null
    var closure: JsonObject? = null
    var chosenColumns = IntArray(0)
    try {
        val centerBefore = check(center)
        val closureBefore = check(candidate)
        var exactCenter: Sample? = null
        baseline = evaluate(center, centerBefore) { exactCenter = it }
        if (!alternate) closure = evaluate(candidate, closureBefore)
        else {
            val anchor = exactCenter
            val anchorValue = baseline.readOriginalValue()
            if (anchor != null && anchorValue != null) {
                val before = funding.spent
                val bytes = funding.allocated
                try {
                    frozenAlternateClosure(source, anchor, funding, control, ::observe, bundle) { moved, columns ->
                        val checkWork = funding.spent
                        val checkBytes = funding.allocated
                        val start = TimeSource.Monotonic.markNow()
                        val initial = try {
                            val reduced = if (delta) {
                                try {
                                    checkFrozenCapacityDelta(source, anchor, moved, control,
                                        CapacityClosureArithmetic(funding, control), workingPassBytes, ::observe)
                                } catch (_: CapacityClosureArithmeticUnavailable) {
                                    null
                                }
                            } else null
                            if (reduced == null) {
                                observe("FullWorkingChecks", 1L)
                                check(moved)
                            } else {
                                observe("DeltaWorkingChecks", 1L)
                                reduced
                            }
                        } finally {
                            observe("CandidateWorkingNanos", start.elapsedNow().inWholeNanoseconds)
                            observe("CandidateWorkingWork", funding.spent - checkWork)
                            observe("CandidateWorkingAllocation", funding.allocated - checkBytes)
                        }
                        if (initial != SourceEvidenceCheck.Checked) {
                            observe("AlternateClosureWorkingRejected", 1L)
                            return@frozenAlternateClosure false
                        }
                        val proof = evaluate(moved, initial, prechecked = true)
                        val value = proof.readOriginalValue()
                        if (value == null || value >= anchorValue || value >= cutoff) {
                            observe("AlternateClosureOriginalDeclined", 1L)
                            return@frozenAlternateClosure false
                        }
                        closure = proof
                        chosenColumns = columns
                        true
                    }
                } finally {
                    observe("AlternateClosureWork", funding.spent - before)
                    observe("AlternateClosureAllocation", funding.allocated - bytes)
                }
            }
        }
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
        put("recourse", recourse)
        put("interval", interval)
        put("alternate", alternate)
        put("bundle", bundle)
        put("delta", delta)
        put("borrowPairs", borrowPairs)
        put("chosenColumns", JsonArray(chosenColumns.map(::JsonPrimitive)))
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

private fun projectFrozenRealBounds(
    source: SourceProofContext,
    sample: Sample,
    funding: SourceLpFunding,
    control: ExecutionControl,
    observe: (String, Long) -> Unit,
): Sample? {
    val size = sample.numRealVars
    if (control() || !funding.reserveAllocation(256L + 96L * size)) return null
    val values = requireNotNull(sample.exactReals).toMutableList()
    var changed = 0L
    fun restrict(coordinate: SourceCoordinate, bound: BigFraction, upper: Boolean) {
        if (coordinate.kind != SourceCoordinate.Kind.Real) return
        val current = values[coordinate.id]
        if (if (upper) current > bound else current < bound) {
            values[coordinate.id] = bound
            changed++
        }
    }

    source.scope.condition.forEachNumericBound { coordinate, bound, upper ->
        control.charge(1L)
        restrict(coordinate, bound, upper)
    }
    for (premise in source.premises.values) {
        if (control()) return null
        val row = premise.inequality
        if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.supportSize != 1 || row.strict) continue
        val (coordinate, coefficient) = row.coefficients.entries.single()
        if (coordinate.kind != SourceCoordinate.Kind.Real || coefficient.isZero) continue
        control.charge(8L)
        restrict(coordinate, row.rhs * coefficient.reciprocal(), coefficient > BigFraction.ZERO)
    }
    observe("ProjectedRealBounds", changed)
    return if (changed == 0L) null else sample.copy(reals = DoubleArray(size) { values[it].toDouble() },
        exactReals = values)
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

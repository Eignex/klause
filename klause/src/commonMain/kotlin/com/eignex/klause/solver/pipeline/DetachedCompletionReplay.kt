package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactBasisLimits
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpExactCapture
import com.eignex.klause.lp.engine.LpExactReplayEvent
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.engine.verifyExactBasis
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.simplex.basis.RationalBasisLimits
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
import com.eignex.util.numbers.plus
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put

internal fun replayDetachedCompletion(
    source: SourceProofContext,
    frame: JsonObject,
    capture: ByteArray,
    originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
    exactBasis: Boolean,
    dualBound: Boolean,
    coupledCycles: Boolean,
    premiseScreen: Boolean,
    composeCycles: Boolean,
    cancellation: ExecutionControl,
): JsonObject {
    require(!dualBound || exactBasis)
    fun field(key: String) = frame.getValue(key).jsonPrimitive.content
    require(field("bools") == "{}" && field("lower") == "{}" && field("upper") == "{}" && field("rows").isEmpty())
    val cutoff = detachedFraction(field("cutoff"))
    val work = field("work").toLong()
    val allocation = field("allocation").toLong()
    val exactReals = field("center").split(',').map(::detachedFraction)
    val fixed = field("ints").split(',').map(String::toLong).toLongArray()
    val vector = field("vector").split(',').map { Double.fromBits(it.toLong()) }.toDoubleArray()
    val ordered = field("coordinates").split(',').map {
        SourceCoordinate(SourceCoordinate.Kind.valueOf(it.substringBefore(':')), it.substringAfter(':').toInt())
    }
    val group = Sample(BooleanArray(0), fixed, DoubleArray(exactReals.size) { exactReals[it].toDouble() },
        exactReals = exactReals)
    val snapshot = LpExactCapture.decode(capture)
    val capturedBasis = requireNotNull((snapshot.events.single() as LpExactReplayEvent.Solve).warm)
    val model = requireNotNull(snapshot.initialState.ownerWorkingModel())
    require(model.n == ordered.size && ordered.toSet().size == ordered.size && vector.size == exactReals.size)
    require(ordered.count { it.kind == SourceCoordinate.Kind.Integer } == fixed.size)
    val verifier = SourceEvidenceVerifier(source.withLinearAuthority())

    fun checkedValue(sample: Sample, control: ExecutionControl): BigFraction? {
        val evidence = SourceEvidence(source.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
        if (verifier.verify(evidence, control) != SourceEvidenceCheck.Checked) return null
        return source.linearValue(sample, control)
    }

    val setupFunding = SourceLpFunding(work, allocation).also { it.grant(work) }
    val setup = BoundedIncumbentCheck(SourceLpBudget(funding = setupFunding), cancellation)
    var witnessBytes = 512L + 16L * source.coordinateCount
    val footprint = source.allPremises { _, premise ->
        if (setup()) return@allPremises false
        val entries = premise.inequality.supportSize.toLong() + premise.guardCount + premise.integerPinCount
        witnessBytes += 64L + 96L * entries
        setup.charge(4L + entries)
        true
    }
    val pins = ordered.withIndex().all { (column, coordinate) ->
        if (coordinate.kind == SourceCoordinate.Kind.Real) return@all coordinate.id in exactReals.indices
        if (coordinate.kind != SourceCoordinate.Kind.Integer || coordinate.id !in fixed.indices) return@all false
        if (setup()) return@all false
        setup.charge(8L)
        val value = snapshot.initialState.model.column(column)
        value.bounds.fixed && value.origin.value + requireNotNull(value.bounds.lower).number.value ==
            BigFraction.ofLong(fixed[coordinate.id])
    }
    val authenticated = footprint && pins && checkedValue(group, setup) == cutoff &&
        originalCheck(group, cutoff, setup) && !setup()
    if (!authenticated) return buildJsonObject {
        put("status", "FrameMismatch")
        put("setupWork", setupFunding.spent)
        put("setupAllocation", setupFunding.allocated)
    }
    val completed = frame["completedHeadings"]?.jsonPrimitive?.content?.let {
        Basis(it.split(',').map(String::toInt).toIntArray(),
            field("completedStatuses").split(',').map(VarStatus::valueOf).toTypedArray())
    }
    val opening = completed == null && snapshot.settings.label == "detached-opening-basis"
    val completionWorkLimit = snapshot.settings.workLimit.takeIf { opening } ?: 0L
    var solveWork = 0L
    var solveTermination: String? = null
    val completion = if (opening) {
        require(completionWorkLimit > 0L)
        RevisedSimplex(model, cancellation, workLimit = completionWorkLimit).use { solver ->
            solver.boundProbeWork(completionWorkLimit)
            solver.solve(capturedBasis)?.takeIf { it.optimal }.also {
                solveWork = solver.lastMetrics.workOps
                solveTermination = solver.lastTermination?.name
            }
        }
    } else null
    if (opening && completion == null) return buildJsonObject {
        put("status", "NoCompletedBasis")
        put("completionWorkLimit", completionWorkLimit)
        put("completionWork", solveWork)
        put("completionTermination", solveTermination)
        put("setupWork", setupFunding.spent)
        put("setupAllocation", setupFunding.allocated)
    }
    val basis = completed ?: completion?.basis ?: capturedBasis
    if (completed != null) {
        val recorded = field("completedVector").split(',').map { Double.fromBits(it.toLong()) }
        require(recorded.size == vector.size)
        for (coordinate in vector.indices) vector[coordinate] = recorded[coordinate]
    }
    if (completion != null) {
        for ((column, coordinate) in ordered.withIndex()) {
            if (coordinate.kind == SourceCoordinate.Kind.Real) vector[coordinate.id] = completion.primal[column]
        }
    }
    val funding = SourceLpFunding(work, allocation).also { it.grant(work) }
    val budget = SourceLpBudget(funding = funding)
    val control = BoundedIncumbentCheck(budget, cancellation)
    val arithmetic = CapacityClosureArithmetic(funding, control)
    val stages = linkedMapOf<String, Long>()
    var workingCandidateValue: BigFraction? = null
    var seatedObjective: BigFraction? = null
    var lowerBound: BigFraction? = null
    var complementary = false
    var acceptedCycle: ExactCapacityClosureSearch.Proof? = null
    fun observe(name: String, value: Long) { stages[name] = (stages[name] ?: 0L) + value }
    val trial = ExactCapacityClosureSearch(source, funding, control, arithmetic,
        { sample, checking ->
            val copies = if (source.semanticsChecker == null) 1L else 2L
            arithmetic.reserve(witnessBytes * copies)
            checkedValue(sample, checking)?.also { workingCandidateValue = it }
        }, { _, _, _ -> null }, originalCheck, ::observe)
    var status = "Completed"
    val checked = try {
        if (coupledCycles) {
            val before = funding.spent
            val bytes = funding.allocated
            val cycles = try {
                CoupledCapacityCycles.capture(source, group, arithmetic, control, ::observe)
            } finally {
                observe("CycleCaptureWork", funding.spent - before)
                observe("CycleCaptureAllocation", funding.allocated - bytes)
            }
            val screen = if (cycles != null && premiseScreen) {
                val screenWork = funding.spent
                val screenBytes = funding.allocated
                try {
                    CapacityCyclePremiseScreen.capture(source, group, arithmetic, control, ::observe)
                } catch (_: CapacityClosureArithmeticUnavailable) {
                    observe("CycleScreenDeclined", 1L)
                    null
                } finally {
                    observe("CycleIndexWork", funding.spent - screenWork)
                    observe("CycleIndexAllocation", funding.allocated - screenBytes)
                }
            } else null
            val movedWork = funding.spent
            val movedBytes = funding.allocated
            try {
                cycles?.tryMoves(screen, composeCycles) { proposed ->
                    val checkStarted = funding.spent
                    val checkBytes = funding.allocated
                    try {
                        val target = acceptedCycle?.value ?: cutoff
                        val checkedPoint = trial.checkDetachedRecourse(proposed, target, allowRepair = false)
                            ?: return@tryMoves false
                        acceptedCycle = checkedPoint
                        true
                    } finally {
                        observe("CycleCheckWork", funding.spent - checkStarted)
                        observe("CycleCheckAllocation", funding.allocated - checkBytes)
                    }
                }
            } finally {
                observe("CycleMoveWork", funding.spent - movedWork)
                observe("CycleMoveAllocation", funding.allocated - movedBytes)
            }
            acceptedCycle
        } else {
            val point = if (!exactBasis) group.copy(reals = vector, exactReals = null) else {
                val grant = LpCertificationGrant(funding.availableWork / 2L, funding.remainingAllocation / 2L)
                val limits = ExactBasisLimits(RationalBasisLimits(dimension = model.m),
                    ReconstructionLimits(maxWork = grant.work, maxAllocation = grant.allocation))
                val basisCheck = verifyExactBasis(model, basis, cancellation = control, limits = grant.restrict(limits),
                    primalOnly = !dualBound)
                budget.observe(refinement = basisCheck.metrics.work)
                funding.charge(0L, basisCheck.metrics.allocation)
                observe("basisWork", basisCheck.metrics.work)
                observe("basisAllocation", basisCheck.metrics.allocation)
                observe("basisVerificationChecks", basisCheck.metrics.verificationChecks.toLong())
                observe("basisRestarts", basisCheck.metrics.restarts.toLong())
                observe("basisMaxBits", basisCheck.metrics.maxBits.toLong())
                observe("basisPhase${basisCheck.metrics.phase.name}", 1L)
                for (phase in basisCheck.metrics.operations) {
                    observe("basisWork${phase.phase.name}", phase.work)
                    observe("basisAllocation${phase.phase.name}", phase.allocation)
                }
                basisCheck.metrics.decline?.let { observe("basis${it.name}", 1L) }
                lowerBound = basisCheck.bound?.value
                complementary = basisCheck.complementary
                basisCheck.witness?.let { witness ->
                    seatedObjective = witness.objective
                    arithmetic.reserve(256L + 96L * exactReals.size)
                    control.charge(1L + 8L * ordered.size)
                    val lifted = exactReals.toMutableList()
                    for ((column, coordinate) in ordered.withIndex()) {
                        if (coordinate.kind == SourceCoordinate.Kind.Real) lifted[coordinate.id] = witness.primal[column]
                        else require(coordinate.kind == SourceCoordinate.Kind.Integer &&
                            witness.primal[column] == BigFraction.ofLong(fixed[coordinate.id]))
                    }
                    group.copy(reals = DoubleArray(lifted.size) { lifted[it].toDouble() }, exactReals = lifted)
                }
            }
            point?.let { trial.checkDetachedRecourse(it, cutoff, allowRepair = !exactBasis) }
        }
    } catch (_: IncumbentCheckExhausted) {
        status = "CheckAllowanceSpent"
        acceptedCycle
    } catch (_: CapacityClosureArithmeticUnavailable) {
        status = "ArithmeticUnavailable"
        acceptedCycle
    }
    if (funding.spent > work || funding.allocated > allocation) status = "GrantExceeded"
    if (cancellation() && status == "Completed") status = "DeadlineSpent"
    return buildJsonObject {
        put("status", status)
        put("cutoff", cutoff.toString())
        put("working", workingCandidateValue?.toString())
        put("seatedObjective", seatedObjective?.toString())
        put("lowerBound", lowerBound?.toString())
        put("complementary", complementary)
        put("checked", checked?.value?.toString())
        checked?.point?.let { point ->
            put("integerChanges", buildJsonObject {
                for (id in 0 until point.numIntVars) if (point.intValue(id) != group.intValue(id)) {
                    put(id.toString(), point.intValue(id))
                }
            })
            put("realChanges", buildJsonObject {
                point.exactReals?.forEachIndexed { id, value ->
                    if (value != exactReals[id]) put(id.toString(), value.toString())
                }
            })
        }
        put("workLimit", work)
        put("allocationLimit", allocation)
        put("work", funding.spent)
        put("allocation", funding.allocated)
        put("setupWork", setupFunding.spent)
        put("setupAllocation", setupFunding.allocated)
        put("completionWorkLimit", completionWorkLimit)
        put("completionWork", solveWork)
        put("completionTermination", solveTermination)
        put("completedHeadings", basis.basicVars.joinToString(","))
        put("completedStatuses", basis.status.joinToString(",") { it.name })
        put("completedVector", vector.joinToString(",") { it.toBits().toString() })
        put("stages", buildJsonObject { stages.forEach { (name, value) -> put(name, value) } })
    }
}

private fun detachedFraction(text: String): BigFraction {
    val numerator = parseBigInt(text.substringBefore('/'))
    val denominator = text.substringAfter('/', "")
    return BigFraction.of(numerator, if (denominator.isEmpty()) BIG_ONE else parseBigInt(denominator))
}

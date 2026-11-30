@file:Suppress("INVISIBLE_REFERENCE", "INVISIBLE_MEMBER")

package com.eignex.klause.bench.profile

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.lab.configureLabPaths
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityCapture
import com.eignex.klause.lp.optimization.LinearAuthorityResult
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.IncumbentProximity
import com.eignex.klause.solver.pipeline.JointRepairNeighborhood
import com.eignex.klause.solver.pipeline.LinearAuthorityInvocation
import com.eignex.klause.solver.pipeline.OpenTheorySolveState
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionPolicy
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.incumbentCompletionCheck
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.times
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.io.File
import kotlin.time.Duration.Companion.milliseconds

internal object PrivateCompanionFrameReplay {
    private const val SOURCE_SHA = "351ed046eb56e07662b3c2dba35800f5d2cee3fac18c1bd7fbc8dea4a0dcd8db"
    private const val PIN_SHA = "764bf08c95902b0682beb86a7a92d3498072957d7a6448114df46fd36e07334e"
    private const val CENTER = "1001001011011101111101111011110110101111101111111100111"
    private const val ASPIRATION = "5105731590215866269/8796093022208000"
    private const val SELECTOR_EXPANSION = "selector-expansion"
    private const val ARCHIVE_POSES = "archive-poses"
    private const val RADIUS_REPLAY = "radius-replay"
    private const val RADIUS_POINTS = "radius-points"
    private val cutoff = BigFraction.of(bigIntOf(2553121107218655L), bigIntOf(4398046511104L))

    @JvmStatic
    fun main(args: Array<String>) {
        configureLabPaths()
        val out = File(requireNotNull(System.getenv("OUT"))).apply { mkdirs() }
        val mode = args.firstOrNull()
        val poses = args.drop(1)
        if (mode == ARCHIVE_POSES) {
            require(poses.size == 2 &&
                poses[0].matches(Regex("[a-f0-9]{64}")) && poses[1].matches(Regex("[01]{55}:[01]{55}")))
        } else {
            require(args.size <= 1 && mode in setOf(
                null, "fixed-poses", "fixed-poses-sparse", "single-pin-neighbors", SELECTOR_EXPANSION,
                RADIUS_REPLAY, RADIUS_POINTS,
            ))
        }
        val reference = Catalog.uncapped("miplib3").problems.single { it.name == "egout" }
        val bytes = CorpusFiles.open(CorpusFetcher.resolve(reference.source)).use { it.readNBytes(1_048_577) }
        inspect(bytes, out, fixedPoseMode = mode, archivedPoses = poses)
    }

    internal fun inspect(
        bytes: ByteArray, out: File, fixedPoseMode: String? = null, archivedPoses: List<String> = emptyList(),
    ) {
        require(sha256(bytes) == SOURCE_SHA)
        val started = System.nanoTime()
        val stop = ExecutionControl.after(30_000.milliseconds)
        val source = requireNotNull(Mps.parse(bytes.decodeToString()).toLinearSourceProblem(cancellation = stop))
        require(source.objective?.sense == ObjectiveSense.MINIMIZE)
        val interpretation = source.semantics.effective
        val feasibility = requireNotNull(interpretation.feasibilityTolerance)
        val optimality = requireNotNull(interpretation.optimalityTolerance)
        val absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(10_000_000L))
        val relativeGap = SemanticRational.of(bigIntOf(1L), bigIntOf(10_000L))
        require(feasibility.absolute == absolute && feasibility.relative == SemanticRational.ZERO)
        require(optimality.absolute == absolute && optimality.relative == relativeGap)
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, maximize = false, cancellation = stop))
        val policy = SourceExecutionPolicy()
        val request = SourceExecutionRequest(invocation, policy,
            ExecutionOptions.parse(listOf("portfolio-progress=false")),
            finiteRequest = { shape ->
                policy.finiteRequest(shape, FiniteEngine.MIXED, cancellation = stop, randomSeed = 1, prepareOnly = true)
            }, cores = 1, randomSeed = 1, timeout = stop, cancellation = stop)
        val finite = SourceSetup.execute(request, SourceExecutionCallbacks()) as SourceExecutionResult.Finite
        require(finite.result.outcome == FiniteSolveOutcome.PreparedOnly)
        val prepared = finite.result.preparation
        val model = prepared.executableProblem()
        require(model.numBoolVars == 0 && model.numIntVars == 55 && model.numRealVars == 87)
        val objective = requireNotNull(prepared.objective)
        val working = JointRepairLpCapture.captureContext(model, objective, stop)
        require(working.scope.revision.semantics == "klause-ir-exact-v1" &&
            working.scope.objective?.sense == ObjectiveSense.MINIMIZE && working.scope.condition == SourceCondition())
        val integers = CENTER.map { it.digitToInt().toLong() }.toLongArray()
        val center = Sample(BooleanArray(0), integers, DoubleArray(model.numRealVars))
        val pins = linkedMapOf<SourceCoordinate, BigFraction>()
        for (id in CENTER.indices) {
            if (id != 0 && id != 14) {
                pins[SourceCoordinate(SourceCoordinate.Kind.Integer, id)] = BigFraction.ofLong(integers[id])
            }
        }
        val pinCsv = pins.entries.joinToString(",") { (coord, value) -> "${coord.id}=$value" }
        require(sha256(pinCsv.encodeToByteArray()) == PIN_SHA)
        require(IncumbentProximity.radius(model.numIntVars) == 6)
        val receiving = working.atScope(working.scope.copy(condition = SourceCondition(lower = pins, upper = pins)))
        require(receiving.scope.condition.lower.entries.toList() == pins.entries.toList() &&
            receiving.scope.condition.upper.entries.toList() == pins.entries.toList())
        val original = requireNotNull(invocation.linearSource)
        val originalCheck = original.incumbentCompletionCheck(prepared.sourceMapping)
        val frame = frameText(working)
        val frameDigest = sha256(frame.encodeToByteArray())
        val neighbors = fixedPoseMode == "single-pin-neighbors"
        if (fixedPoseMode != null) {
            require(frameDigest == "566284096c771be87d94fcd0daa0cdce9260c786d305f347304ab284720e70e4")
            val binaryIds = if (fixedPoseMode in setOf("fixed-poses", "fixed-poses-sparse")) listOf(0, 14)
            else CENTER.indices.toList()
            for (id in binaryIds) requireBinary(working, id)
        }
        out.resolve("working-frame.txt").writeText(frame)
        out.resolve("frame.json").writeText(buildJsonObject {
            put("sourceSha256", SOURCE_SHA)
            put("workingFrameSha256", frameDigest)
            put("workingRevision", working.scope.revision.identity)
            put("archivedProposal", 4)
            put("archivedQuery", 4)
            put("pins", pinCsv)
            put("pinSha256", PIN_SHA)
            put("center", CENTER)
            put("radius", 6)
            put("cutoff", cutoff.toString())
            put("aspiration", ASPIRATION)
            put("direction", ObjectiveSense.MINIMIZE.name)
            put("sourcePremises", working.premises.size)
            put("coordinates", working.coordinates.size)
            put("sharedPreparationNanos", System.nanoTime() - started)
            put("archivedWarmStateAvailable", false)
            put("externalMpsCheckerSupported", false)
            put("feasibilityAbsoluteTolerance", "1/10000000")
            put("feasibilityRelativeTolerance", "0")
            put("optimalityAbsoluteTolerance", "1/10000000")
            put("optimalityRelativeTolerance", "1/10000")
        }.toString())
        if (fixedPoseMode == SELECTOR_EXPANSION || fixedPoseMode == RADIUS_REPLAY) {
            runExpansion(out, working, receiving, center, request, stop, originalCheck, prepared.reconstruct,
                compareRadius = fixedPoseMode == RADIUS_REPLAY)
            return
        }
        if (fixedPoseMode == ARCHIVE_POSES) {
            val originalNames = source.variables.filter { it.integer }.joinToString(",") { it.name }
            require(sha256(originalNames.encodeToByteArray()) == archivedPoses[0])
            require(original.view.sourceIntegerCoordinates == CENTER.indices.toList())
            prepared.sourceMapping?.let { mapping ->
                val retained = requireNotNull(mapping.retainedCoordinates(stop))
                require(retained.intCount == center.numIntVars && CENTER.indices.all { retained.int(it) == it })
            }
            runArchivePoses(out, working, center, request, stop, archivedPoses[1], originalCheck, prepared.reconstruct)
            return
        }
        if (fixedPoseMode == RADIUS_POINTS) {
            inspectRadiusPoints(out, working, center, request, stop, originalCheck, prepared.reconstruct)
            return
        }
        if (fixedPoseMode != null) {
            val changedPins: List<SourceCoordinate?> = if (neighbors) pins.keys.toList() else listOf(null)
            val funding: SourceLpFunding? = if (neighbors) poseFunding(request) else null
            out.resolve("poses.jsonl").bufferedWriter().use { result ->
                for (changedPin in changedPins) {
                    for (value0 in 0L..1L) {
                        for (value14 in 0L..1L) {
                            val admissionClosed = funding?.exhausted == true ||
                                System.nanoTime() - started >= 26_000_000_000L
                            if (neighbors && admissionClosed) return
                            val fixed = receiving.scope.condition.lower.toMutableMap()
                            changedPin?.let { fixed[it] = BigFraction.ONE - fixed.getValue(it) }
                            fixed[integerCoordinate(0)] = BigFraction.ofLong(value0)
                            fixed[integerCoordinate(14)] = BigFraction.ofLong(value14)
                            val label = buildJsonObject {
                                put("integer0", value0)
                                put("integer14", value14)
                                changedPin?.let {
                                    put("changedPin", it.id)
                                    put("changedPinValue", fixed.getValue(it).toString())
                                }
                            }
                            result.appendLine(runPose(receiving, center, request, stop, fixed, label,
                                originalCheck, prepared.reconstruct, sparse = fixedPoseMode != "fixed-poses",
                                sharedFunding = funding))
                            result.flush()
                        }
                    }
                }
            }
            return
        }
        out.resolve("arms.jsonl").bufferedWriter().use { result ->
            for ((repeat, order) in listOf(listOf(false, true), listOf(true, false)).withIndex()) {
                for (cuts in order) {
                    result.appendLine(runArm(working, receiving, center, request, stop, cuts, repeat, originalCheck,
                        prepared.reconstruct))
                    result.flush()
                }
            }
        }
    }

    private fun inspectRadiusPoints(
        out: File,
        working: SourceProofContext,
        center: Sample,
        request: SourceExecutionRequest,
        stop: ExecutionControl,
        originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
        lift: (Sample) -> Sample,
    ) {
        val capture = LinearAuthorityCapture(16, 300_000L, 16_777_216L, stop)
        val trace = runArm(working, working, center, request, stop, cuts = false, repeat = 0,
            originalCheck, lift, label = "radius-with-point-capture", capture = capture)
        out.resolve("radius-capture-arm.json").writeText(trace)
        out.resolve("capture.json").writeText(buildJsonObject {
            put("attempted", capture.attempted)
            put("retained", capture.records.size)
            put("limited", capture.limited)
            put("entries", capture.entries)
            put("bytes", capture.bytes)
        }.toString())
        val funding: SourceLpFunding = poseFunding(request)
        val seen = mutableSetOf<String>()
        out.resolve("point-poses.jsonl").bufferedWriter().use { report ->
            for (record in capture.records) {
                if (stop() || funding.exhausted) break
                val point = record.point ?: continue
                require(point.keys.containsAll(CENTER.indices.map(::integerCoordinate)))
                val bits = buildString {
                    for (id in CENTER.indices) {
                        val value = point.getValue(integerCoordinate(id)).toDouble()
                        if (value !in 0.0..1.0) break
                        append(if (value < 0.5) '0' else if (value > 0.5) '1'
                        else if (CENTER[id] == '0') '1' else '0')
                    }
                }
                if (bits.length != CENTER.length || !seen.add(bits)) continue
                val fixed = bits.indices.associate { id ->
                    integerCoordinate(id) to BigFraction.ofLong(bits[id].digitToInt().toLong())
                }
                val changed = bits.indices.filter { bits[it] != CENTER[it] }
                val label = buildJsonObject {
                    put("query", record.id)
                    put("state", record.state)
                    put("binarySignature", bits)
                    put("hammingDistance", changed.size)
                    put("changedCoordinates", JsonArray(changed.map(::JsonPrimitive)))
                }
                val condition = record.context.scope.condition
                require(fixed.all { (coordinate, value) ->
                    (condition.lower[coordinate]?.let { value >= it } ?: true) &&
                        (condition.upper[coordinate]?.let { value <= it } ?: true)
                })
                report.appendLine(runPose(working, center, request, stop, fixed, label, originalCheck, lift,
                    sparse = true, sharedFunding = funding))
                report.flush()
            }
        }
    }

    private fun runArchivePoses(
        out: File,
        working: SourceProofContext,
        center: Sample,
        request: SourceExecutionRequest,
        stop: ExecutionControl,
        signatures: String,
        originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
        lift: (Sample) -> Sample,
    ) {
        val funding: SourceLpFunding = poseFunding(request)
        out.resolve("archive-poses.jsonl").bufferedWriter().use { report ->
            for ((index, bits) in signatures.split(':').withIndex()) {
                val fixed = bits.indices.associate { id ->
                    integerCoordinate(id) to BigFraction.ofLong(bits[id].digitToInt().toLong())
                }
                val changed = bits.indices.filter { bits[it] != CENTER[it] }
                val label = buildJsonObject {
                    put("reference", index)
                    put("binarySignature", bits)
                    put("hammingDistance", changed.size)
                    put("changedCoordinates", JsonArray(changed.map(::JsonPrimitive)))
                }
                report.appendLine(runPose(working, center, request, stop, fixed, label, originalCheck, lift,
                    sparse = true, sharedFunding = funding))
                report.flush()
            }
        }
    }

    private fun runExpansion(
        out: File,
        working: SourceProofContext,
        receiving: SourceProofContext,
        center: Sample,
        request: SourceExecutionRequest,
        stop: ExecutionControl,
        originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
        lift: (Sample) -> Sample,
        compareRadius: Boolean,
    ) {
        val funding: SourceLpFunding = poseFunding(request)
        funding.grant(20_000_000L)
        val budget = SourceLpBudget(maxOperations = request.theory.sourceLpOperations, funding = funding)
        val construction = object : ExecutionControl() {
            override fun isCancelled(): Boolean = stop() || funding.paused
            override fun deadline() = stop.deadline()
            override val accounting = WorkMeter { units -> budget.observe(preparation = units) }
        }
        val selector = requireNotNull(JointRepairNeighborhood.prepare(
            working, center.numIntVars, center.numRealVars, construction, privateObjective = true))
        // Root rank is unavailable without the archived LP point. Selection uses the root coordinate.
        val root = (0 until selector.advisoryRoots).single { selector.advisoryRoot(it) == 14 }
        val coordinates = center.ints.map { BigFraction.ofLong(it) }
        val pair = selector.advisoryNeighborhood(coordinates, root, cutoff, budget, stop)
            as JointRepairNeighborhood.AdvisorySelection.Ready
        require(pair.kind == JointRepairNeighborhood.AdvisorySelection.Kind.Pair && !pair.closed)
        val reproducedPins = pair.condition.lower.toSourcePins()
        require(reproducedPins.entries.toList() == receiving.scope.condition.lower.entries.toList())
        require(pair.condition.upper == pair.condition.lower && pair.condition.bools.isEmpty() &&
            pair.condition.cutoff == cutoff && selector.visitedEntries == 421L)
        val pairVisits = selector.visitedEntries
        val expansion = selector.advisoryNeighborhood(coordinates, root, cutoff, budget, stop,
            expand = true, previous = pair.condition)
        val condition = (expansion as? JointRepairNeighborhood.AdvisorySelection.Ready)?.condition
        val free = coordinates.indices.filter { condition != null && it !in condition.lower }
        val released = free.filter { it in pair.condition.lower }
        val repinned = condition?.lower?.keys.orEmpty().filter { it !in pair.condition.lower }
        val selected = expansion is JointRepairNeighborhood.AdvisorySelection.Ready && released.isNotEmpty()
        out.resolve("selection.json").writeText(buildJsonObject {
            put("rootCoordinate", 14)
            put("archivedRootIndex", 0)
            put("replayRootIndex", root)
            put("pairVisits", pairVisits)
            put("expansionVisits", selector.visitedEntries - pairVisits)
            when (expansion) {
                is JointRepairNeighborhood.AdvisorySelection.Ready -> {
                    put("disposition", if (selected) "selected" else "repeated-or-narrower")
                    put("kind", expansion.kind.name)
                    put("closed", expansion.closed)
                }
                is JointRepairNeighborhood.AdvisorySelection.Declined -> {
                    put("disposition", expansion.limit.name)
                    put("row", expansion.row)
                    put("column", expansion.column)
                    put("peer", expansion.peer)
                    put("declinedFreePrefix", JsonArray(expansion.freed.map(::JsonPrimitive)))
                }
                JointRepairNeighborhood.AdvisorySelection.Unavailable -> put("disposition", "unavailable")
            }
            put("free", JsonArray(free.map(::JsonPrimitive)))
            put("releasedArchivedPins", JsonArray(released.map(::JsonPrimitive)))
            put("repinnedArchivedFree", JsonArray(repinned.map(::JsonPrimitive)))
            put("remainingPins", condition?.lower?.entries?.joinToString(",") { (id, value) -> "$id=$value" })
            put("fundedWork", funding.spent)
            put("fundedAllocation", funding.allocated)
        }.toString())
        if (condition == null || released.size < 2) return
        require(condition.cutoff == cutoff && condition.bools.isEmpty() && condition.upper == condition.lower &&
            condition.lower.all { (id, value) -> coordinates[id] == value })
        val pins = condition.lower.toSourcePins()
        val expanded = working.atScope(working.scope.copy(condition = SourceCondition(lower = pins, upper = pins)))
        if (compareRadius) {
            require(free == listOf(0, 3, 6, 10, 14, 19))
            val control = "selector-expansion" to expanded
            val wider = "radius-only" to working
            out.resolve("radius-pairs.jsonl").bufferedWriter().use { report ->
                for ((repeat, order) in listOf(listOf(control, wider), listOf(wider, control)).withIndex()) {
                    for ((name, scope) in order) {
                        report.appendLine(runArm(working, scope, center, request, stop, cuts = false, repeat,
                            originalCheck, lift, label = name))
                        report.flush()
                    }
                }
            }
            return
        }
        out.resolve("expanded-query.json").writeText(
            runArm(working, expanded, center, request, stop, cuts = false, repeat = 0, originalCheck, lift))
        if (free.size > IncumbentProximity.radius(center.numIntVars)) return
        out.resolve("expanded-poses.jsonl").bufferedWriter().use { report ->
            for (mask in 0 until (1 shl free.size)) {
                if (funding.exhausted || stop()) break
                val fixed = pins.toMutableMap()
                for ((position, id) in free.withIndex()) {
                    fixed[integerCoordinate(id)] = BigFraction.ofLong((mask shr position and 1).toLong())
                }
                val label = buildJsonObject {
                    put("mask", mask)
                    put("flippedArchivedPins", JsonArray(released.filter { id ->
                        fixed.getValue(integerCoordinate(id)) != pair.condition.lower.getValue(id)
                    }.map(::JsonPrimitive)))
                }
                report.appendLine(runPose(expanded, center, request, stop, fixed, label, originalCheck, lift,
                    sparse = true, sharedFunding = funding))
                report.flush()
            }
        }
    }

    private fun integerCoordinate(id: Int): SourceCoordinate = SourceCoordinate(SourceCoordinate.Kind.Integer, id)

    private fun Map<Int, BigFraction>.toSourcePins(): Map<SourceCoordinate, BigFraction> =
        mapKeys { (id, _) -> integerCoordinate(id) }

    private fun runArm(
        working: SourceProofContext,
        receiving: SourceProofContext,
        center: Sample,
        request: SourceExecutionRequest,
        containingStop: ExecutionControl,
        cuts: Boolean,
        repeat: Int,
        originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
        lift: (Sample) -> Sample,
        label: String = if (cuts) "generated-rows" else "original-rows",
        capture: LinearAuthorityCapture? = null,
    ): String {
        val started = System.nanoTime()
        val stop = ExecutionControl.after(4_000.milliseconds) or containingStop
        val params = request.theory.copy(randomSeed = 8, timeout = stop, cancellation = stop,
            sourceLpWorkLimit = request.theory.sourceLpWorkLimit / 2,
            sourceLpAllocationLimit = request.theory.sourceLpAllocationLimit / 2,
            sourceIncumbentCompletion = false, sourceRefutationCenterStep = false)
        val state = OpenTheorySolveState(params)
        val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
        val budget = SourceLpBudget(maxOperations = params.sourceLpOperations,
            onWork = { state.smt.observeSourceLp(it) }, funding = funding)
        funding.grant(20_000_000L)
        val preparationCharge = 1L + receiving.scope.condition.coordinateRestrictionCount
        budget.observe(preparation = 16L * preparationCharge)
        funding.charge(0L, 256L * preparationCharge)
        val query = requireNotNull(prepareQuery(receiving, center, budget, stop))
        val authority = LinearAuthority(budget, retainLp = true, aggregateCuts = params.sourceAggregateCuts)
        authority.capture = capture
        val checksStarted = System.nanoTime()
        val consultations = mutableListOf<String>()
        val verification = SourceEvidenceVerifier(query.withLinearAuthority())
        val publicationVerifier = SourceEvidenceVerifier(working.withLinearAuthority())
        val search = LinearAuthorityInvocation(query, params, state = state, borrowedAuthority = authority,
            boundOrdered = true, guidance = true, funding = funding, cuts = cuts, useSourceGap = false,
            guideIncumbent = false, proximityCenter = center, proximityRounding = true,
            boundProximityFloatToOffer = true, borrowedBudget = budget)
        var workingCheck: SourceEvidenceCheck? = null
        var originalChecked = false
        var publicationNanos = 0L
        var publicationWork = 0L
        var checkedValue: BigFraction? = null
        var liftedPoint: Sample? = null
        var disposition = "consultation-limit"
        try {
            for (attempt in 1..12) {
                if (stop()) {
                    disposition = "time-limit"
                    break
                }
                val before = search.work
                val result = search.runSlice(ExecutionControl { search.hasIncumbent }, 10L, 64L) { _, _ -> }
                consultations.add("$attempt:${search.work - before}:${budget.measuredPreparationWork}:" +
                    "${budget.measuredFloatWork}:${budget.measuredBoundCertificationWork}")
                val snapshot = result ?: search.snapshot(TerminationReason.BudgetExhausted)
                val sample = snapshot.incumbent
                val value = snapshot.value
                if (sample != null && value != null) {
                    val checkStarted = System.nanoTime()
                    val checking = object : ExecutionControl() {
                        override fun isCancelled(): Boolean {
                            charge(1L)
                            return stop() || funding.exhausted
                        }

                        override fun deadline() = stop.deadline()

                        override val accounting = WorkMeter { units ->
                            publicationWork += units
                            budget.observe(boundCertification = units)
                        }
                    }
                    val evidence =
                        SourceEvidence(query.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
                    val queryCheck = verification.verify(evidence, checking)
                    workingCheck = if (queryCheck == SourceEvidenceCheck.Checked)
                        publicationVerifier.verify(evidence.copy(scope = working.scope), checking) else queryCheck
                    originalChecked = workingCheck == SourceEvidenceCheck.Checked && value < cutoff &&
                        originalCheck(sample, value, checking) && !checking()
                    publicationNanos = System.nanoTime() - checkStarted
                    checkedValue = value.takeIf { originalChecked }
                    if (originalChecked) liftedPoint = lift(sample)
                    disposition = if (originalChecked) "lifted-original-checked" else "publication-unaccepted"
                    break
                }
                if (result != null) {
                    disposition = result.reason.toString()
                    break
                }
            }
        } finally {
            search.close()
            authority.close()
        }
        val counters = search.stats.smt.completeSearchStages.orEmpty().toSortedMap()
        return buildJsonObject {
            put("repeat", repeat)
            put("arm", label)
            put("archivedProposal", 4)
            put("archivedQuery", 4)
            put("cuts", cuts)
            put("receivingPins", receiving.scope.condition.lower.size)
            put("disposition", disposition)
            put("scopeObjective", requireNotNull(query.scope.objective).sense.name)
            put("affineObjective", "working-source-objective")
            put("workingCheck", workingCheck?.toString())
            put("originalChecked", originalChecked)
            put("liftedAcceptedWorkingObjective", checkedValue?.toString())
            liftedPoint?.let { point ->
                put("liftedIntegers", JsonArray(point.ints.map(::JsonPrimitive)))
                put("liftedReals", JsonArray(requireNotNull(point.exactReals).map { JsonPrimitive(it.toString()) }))
            }
            put("querySetupNanos", checksStarted - started)
            put("totalNanos", System.nanoTime() - started)
            put("publicationNanos", publicationNanos)
            put("publicationWork", publicationWork)
            put("lpOperations", budget.operations)
            put("lpActiveNanos", budget.activeNanos)
            put("lpPreparationWork", budget.measuredPreparationWork)
            put("lpFloatWork", budget.measuredFloatWork)
            put("lpContinuationWork", budget.measuredContinuationWork)
            put("lpRefinementWork", budget.measuredRefinementWork)
            put("lpBoundCertificationWork", budget.measuredBoundCertificationWork)
            put("lpConflictCertificationWork", budget.measuredConflictCertificationWork)
            put("fundedWork", funding.spent)
            put("fundedAllocation", funding.allocated)
            put("consultations", JsonArray(consultations.map(::JsonPrimitive)))
            put("stages", buildJsonObject { counters.forEach { (key, value) -> put(key, value) } })
        }.toString()
    }

    private fun prepareQuery(
        receiving: SourceProofContext,
        center: Sample,
        budget: SourceLpBudget,
        stop: ExecutionControl,
    ): SourceProofContext? {
        val query = IncumbentProximity.prepare(receiving, center, cutoff, budget, stop,
            relativeImprovement = false) ?: return null
        val objective = requireNotNull(query.scope.objective)
        require(objective.identity.substringAfter("/proximity/") == "$CENTER/6/$ASPIRATION") {
            "prepared scope drifted from lab 13824: ${objective.identity}"
        }
        require(objective.sense == ObjectiveSense.MINIMIZE &&
            query.objective == receiving.objective && query.objectiveConstant == receiving.objectiveConstant)
        val target = query.premises.getValue("incumbent-proximity-target").inequality
        val radius = query.premises.getValue("incumbent-proximity-radius").inequality
        val hamming = CENTER.withIndex().associate { (id, bit) ->
            SourceCoordinate(SourceCoordinate.Kind.Integer, id) to BigFraction.ofLong(if (bit == '1') -1L else 1L)
        }
        require(target.coefficients == receiving.objective && target.rhs.toString() == ASPIRATION && !target.strict)
        require(radius.coefficients == hamming &&
            radius.rhs == BigFraction.ofLong(6L - CENTER.count { it == '1' }) && !radius.strict)
        require(query.scope.condition == receiving.scope.condition)
        return query
    }

    private fun requireBinary(working: SourceProofContext, id: Int) {
        val coordinate = SourceCoordinate(SourceCoordinate.Kind.Integer, id)
        for ((side, coefficient, rhs) in listOf(
            Triple("lower", BigFraction.MINUS_ONE, BigFraction.ZERO),
            Triple("upper", BigFraction.ONE, BigFraction.ONE),
        )) {
            val premise = working.premises.getValue("int/$id/$side")
            require(premise.guards.isEmpty() && premise.integerPins.isEmpty())
            require(premise.inequality.coefficients == mapOf(coordinate to coefficient) &&
                premise.inequality.rhs == rhs && !premise.inequality.strict)
        }
    }

    private fun poseFunding(request: SourceExecutionRequest): SourceLpFunding =
        SourceLpFunding(request.theory.sourceLpWorkLimit / 2, request.theory.sourceLpAllocationLimit / 2)

    private fun runPose(
        receiving: SourceProofContext,
        center: Sample,
        request: SourceExecutionRequest,
        containingStop: ExecutionControl,
        pins: Map<SourceCoordinate, BigFraction>,
        label: JsonObject,
        originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
        lift: (Sample) -> Sample,
        sparse: Boolean,
        sharedFunding: SourceLpFunding?,
    ): String {
        val started = System.nanoTime()
        val stop = ExecutionControl.after(4_000.milliseconds) or containingStop
        val funding = sharedFunding ?: poseFunding(request)
        val startWork = funding.spent
        val startAllocation = funding.allocated
        val budget = SourceLpBudget(maxOperations = request.theory.sourceLpOperations, funding = funding)
        funding.grant(funding.remainingWork)
        require(pins.size == center.numIntVars)
        val condition = receiving.scope.condition.copy(lower = pins, upper = pins)
        val preparationCharge = 1L + condition.coordinateRestrictionCount
        budget.observe(preparation = 16L * preparationCharge)
        funding.charge(0L, 256L * preparationCharge)
        val query = prepareQuery(receiving.atScope(receiving.scope.copy(condition = condition)), center, budget, stop)
        var consultations = 0
        val result: LinearAuthorityResult = if (query == null) {
            LinearAuthorityResult()
        } else {
            LinearAuthority(budget, retainLp = sparse).use { authority ->
                if (!sparse) {
                    consultations++
                    authority.check(query, stop)
                } else {
                    var lastWork: Long
                    var progress: LinearAuthorityResult
                    do {
                        consultations++
                        lastWork = funding.spent
                        progress = authority.advance(query, stop)
                    } while (progress.paused && !stop() && !funding.paused && funding.spent > lastWork)
                    progress
                }
            }
        }
        val verifier = query?.let { SourceEvidenceVerifier(it.withLinearAuthority()) }
        val checkStarted = System.nanoTime()
        var checkWork = 0L
        val checking = object : ExecutionControl() {
            override fun isCancelled(): Boolean = stop() || funding.exhausted
            override fun deadline() = stop.deadline()
            override val accounting = WorkMeter { units ->
                checkWork += units
                budget.observe(boundCertification = units)
            }
        }
        val refutation = result.evidence?.takeIf { it.claim == SourceClaim.Refutation }
        val refutationCheck = refutation?.let { requireNotNull(verifier).verify(it, checking) }
        val sample = result.incumbent
        val witnessCheck = sample?.let {
            requireNotNull(verifier).verify(
                SourceEvidence(requireNotNull(query).scope, SourceClaim.Witness(it), SourceDerivation.SourceWitness),
                checking)
        }
        val value = sample?.takeIf { witnessCheck == SourceEvidenceCheck.Checked }?.let {
            val context = requireNotNull(query)
            context.objective.entries.fold(context.objectiveConstant) { total, (coordinate, coefficient) ->
                val coordinateValue = when (coordinate.kind) {
                    SourceCoordinate.Kind.Integer -> BigFraction.of(it.exactIntValue(coordinate.id), BIG_ONE)
                    SourceCoordinate.Kind.Real -> requireNotNull(it.exactReals)[coordinate.id]
                    SourceCoordinate.Kind.Boolean -> error("egout has no Boolean coordinates")
                }
                total + coefficient * coordinateValue
            }
        }
        val originalChecked = value != null && value < cutoff &&
            originalCheck(requireNotNull(sample), value, checking) && !checking()
        val checkNanos = System.nanoTime() - checkStarted
        val lifted = if (originalChecked) lift(requireNotNull(sample)) else null
        return buildJsonObject {
            label.forEach { (name, value) -> put(name, value) }
            put("queryPrepared", query != null)
            put("route", if (sparse) "sparse" else "dense")
            put("consultations", consultations)
            put("paused", result.paused)
            put("primalStages", buildJsonObject { result.primalStages.forEach { (key, value) -> put(key, value) } })
            put("disposition", when {
                refutationCheck == SourceEvidenceCheck.Checked -> "checked-refutation"
                originalChecked -> "lifted-original-checked"
                else -> "unresolved"
            })
            put("refutationCheck", refutationCheck?.toString())
            put("witnessCheck", witnessCheck?.toString())
            put("workingObjective", value?.toString())
            put("originalChecked", originalChecked)
            lifted?.let {
                put("liftedIntegers", JsonArray(it.ints.map(::JsonPrimitive)))
                put("liftedReals", JsonArray(requireNotNull(it.exactReals).map { coordinate ->
                    JsonPrimitive(coordinate.toString())
                }))
            }
            put("timedOut", stop())
            put("fundingExhausted", funding.exhausted)
            put("totalNanos", System.nanoTime() - started)
            put("externalCheckNanos", checkNanos)
            put("externalCheckWork", checkWork)
            put("lpOperations", budget.operations)
            put("lpActiveNanos", budget.activeNanos)
            put("lpPreparationWork", budget.measuredPreparationWork)
            put("lpFloatWork", budget.measuredFloatWork)
            put("lpContinuationWork", budget.measuredContinuationWork)
            put("lpRefinementWork", budget.measuredRefinementWork)
            put("lpBoundCertificationWork", budget.measuredBoundCertificationWork)
            put("lpConflictCertificationWork", budget.measuredConflictCertificationWork)
            put("fundedWork", funding.spent - startWork)
            put("fundedAllocation", funding.allocated - startAllocation)
        }.toString()
    }

    private fun frameText(context: SourceProofContext): String = buildString {
        appendLine(context.scope.revision.semantics)
        appendLine(context.scope.objective?.sense)
        appendLine(context.coordinates.joinToString(",") { "${it.kind.name}:${it.id}" })
        appendLine("${context.objectiveConstant} ${coefficients(context.objective)}")
        for ((name, premise) in context.premises) {
            val row = premise.inequality
            appendLine("$name ${row.strict} ${row.rhs} ${premise.guards} " +
                "${coefficients(premise.integerPins)} ${coefficients(row.coefficients)}")
        }
    }

    private fun coefficients(values: Map<SourceCoordinate, BigFraction>): String =
        values.entries.joinToString(",") { (coordinate, value) -> "${coordinate.kind.name}:${coordinate.id}=$value" }
}

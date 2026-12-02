@file:Suppress("INVISIBLE_REFERENCE", "INVISIBLE_MEMBER")

package com.eignex.klause.bench.profile

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.lab.configureLabPaths
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityResult
import com.eignex.klause.lp.optimization.LinearPinnedObjective
import com.eignex.klause.lp.optimization.LinearPinnedRefutation
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.LinearCapacityExchange
import com.eignex.klause.solver.pipeline.LinearAuthorityInvocation
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionPolicy
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.TheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.incumbentCompletionCheck
import com.eignex.klause.solver.pipeline.linearAuthorityContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.io.File
import kotlin.time.Duration.Companion.seconds

internal object ConflictDirectedEgoutProfile {
    private const val SOURCE_SHA = "351ed046eb56e07662b3c2dba35800f5d2cee3fac18c1bd7fbc8dea4a0dcd8db"
    private const val FRAME_SHA = "54887fc1a95932a19807c5484c803fedd4cf8f47df2a5985cad189b29a7564bb"
    private const val CENTER = "1001001011011101111101111011110110101111101111111100111"
    private const val MAX_POSES = 16
    private val cutoff = BigFraction.of(bigIntOf(2553121107218655L), bigIntOf(4398046511104L))
    private val aspiration = BigFraction.of(bigIntOf(5105731590215866269L), bigIntOf(8796093022208000L))

    private enum class Strategy(val label: String) {
        Traversal("full-radius"),
        Refutation("conflict-directed"),
        Nearest("bound-directed"),
        Predicted("predicted-objective"),
        SeededPrediction("initial-binary-projection"),
        BinaryCandidates("binary-candidates"),
        DiversifiedCandidates("diversified-candidates"),
        LinkedCapacities("capacity-projection"),
        ForcedSupport("forced-move-support"),
        AdaptiveDive("adaptive-source-dive"),
        RadiusBoundedBeam("radius-bounded-beam"),
        CapacityExchanges("compose-capacity-exchanges"),
        ReleasedCapacityGroups("released-capacity-groups"),
        PromotedCapacityExchanges("promoted-capacity-exchanges"),
        ReusedCapacityBounds("reused-capacity-bounds");

        val ranksObjective: Boolean get() = this == Predicted || seedsProjection
        val seedsProjection: Boolean get() = this == SeededPrediction || searchesBinary || exploresSource
        val searchesBinary: Boolean get() = this == BinaryCandidates || diversifies
        val diversifies: Boolean get() = this == DiversifiedCandidates || linksCapacities
        val linksCapacities: Boolean get() = this == LinkedCapacities || this == RadiusBoundedBeam
        val exploresSource: Boolean get() = this == ForcedSupport || this == AdaptiveDive ||
            this == CapacityExchanges || this == ReleasedCapacityGroups
    }

    @JvmStatic
    fun main(args: Array<String>) {
        require(args.size in 1..2 && args[0].matches(Regex("[01]{55}")))
        val arms = when (args.getOrNull(1)) {
            null -> listOf(Strategy.Traversal, Strategy.Refutation)
            "objective-bound" -> listOf(Strategy.Traversal, Strategy.Nearest)
            "predicted-objective" -> listOf(Strategy.Nearest, Strategy.Predicted)
            "initial-binary-projection" -> listOf(Strategy.Predicted, Strategy.SeededPrediction)
            "binary-candidates" -> listOf(Strategy.SeededPrediction, Strategy.BinaryCandidates)
            "diversified-candidates" -> listOf(Strategy.BinaryCandidates, Strategy.DiversifiedCandidates)
            "capacity-projection" -> listOf(Strategy.DiversifiedCandidates, Strategy.LinkedCapacities)
            "forced-move-support" -> listOf(Strategy.LinkedCapacities, Strategy.ForcedSupport)
            "adaptive-source-dive" -> listOf(Strategy.ForcedSupport, Strategy.AdaptiveDive)
            "radius-bounded-beam" -> listOf(Strategy.LinkedCapacities, Strategy.RadiusBoundedBeam)
            "compose-capacity-exchanges" -> listOf(Strategy.AdaptiveDive, Strategy.CapacityExchanges)
            "released-capacity-groups" -> listOf(Strategy.CapacityExchanges, Strategy.ReleasedCapacityGroups)
            "promoted-capacity-exchanges" -> listOf(Strategy.CapacityExchanges, Strategy.PromotedCapacityExchanges)
            "reused-capacity-bounds" -> listOf(Strategy.PromotedCapacityExchanges, Strategy.ReusedCapacityBounds)
            else -> error("unknown replay strategy")
        }
        configureLabPaths()
        val out = File(requireNotNull(System.getenv("OUT"))).apply { mkdirs() }
        val stop = ExecutionControl.after(30.seconds)
        val reference = Catalog.uncapped("miplib3").problems.single { it.name == "egout" }
        val bytes = CorpusFiles.open(CorpusFetcher.resolve(reference.source)).use { it.readNBytes(1_048_577) }
        require(sha256(bytes) == SOURCE_SHA)
        val source = requireNotNull(Mps.parse(bytes.decodeToString()).toLinearSourceProblem(cancellation = stop))
        require(source.objective?.sense == ObjectiveSense.MINIMIZE)
        val semantics = source.semantics.effective
        val absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(10_000_000L))
        val relativeGap = SemanticRational.of(bigIntOf(1L), bigIntOf(10_000L))
        val feasibility = requireNotNull(semantics.feasibilityTolerance)
        val optimality = requireNotNull(semantics.optimalityTolerance)
        val magnitudes = requireNotNull(semantics.magnitudes)
        require(semantics.numericAuthority == NumericAuthority.BINARY64_LITERALS)
        require(feasibility.absolute == absolute && feasibility.relative == SemanticRational.ZERO)
        require(optimality.absolute == absolute && optimality.relative == relativeGap)
        require(magnitudes.infiniteBound == SemanticRational.of(parseBigInt("1" + "0".repeat(20))))
        require(magnitudes.smallCoefficient == SemanticRational.of(bigIntOf(1L), bigIntOf(10_000_000_000_000_000L)))
        require(magnitudes.largeCoefficient == SemanticRational.of(parseBigInt("1" + "0".repeat(100))))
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
        require(model.numBoolVars == 0 && model.numIntVars == CENTER.length && model.numRealVars == 87)
        val affine = model.withFactors(model.factors.filterNot { it is DifferenceSystem }.toTypedArray())
        val original = requireNotNull(affine.linearAuthorityContext(
            requireNotNull(prepared.objective), ObjectiveSense.MINIMIZE, stop, numericalIndicators = true))
        val frame = frameText(original)
        val frameDigest = sha256(frame.encodeToByteArray())
        out.resolve("frame.txt").writeText(frame)
        require(frameDigest == FRAME_SHA) { "prepared frame digest is $frameDigest" }
        val integer = original.coordinates.filter { it.kind == SourceCoordinate.Kind.Integer }
        require(integer.map { it.id } == CENTER.indices.toList())
        for (coordinate in integer) {
            val lower = original.premises.getValue("int/${coordinate.id}/lower")
            val upper = original.premises.getValue("int/${coordinate.id}/upper")
            require(lower.guardCount == 0 && lower.integerPinCount == 0 &&
                lower.inequality == SourceInequality(mapOf(coordinate to BigFraction.MINUS_ONE), BigFraction.ZERO))
            require(upper.guardCount == 0 && upper.integerPinCount == 0 &&
                upper.inequality == SourceInequality(mapOf(coordinate to BigFraction.ONE), BigFraction.ONE))
        }
        val hamming = integer.associateWith {
            if (CENTER[it.id] == '1') BigFraction.MINUS_ONE else BigFraction.ONE
        }
        val rows = original.premises + mapOf(
            "proximity-radius" to SourcePremise(SourceInequality(hamming, BigFraction.ofLong(
                6L - CENTER.count { it == '1' }))),
            "proximity-target" to SourcePremise(SourceInequality(original.objective, aspiration)),
        )
        val target = SourceProofContext(
            original.scope.copy(revision = original.scope.revision.copy(identity = SOURCE_SHA + "/private")),
            original.coordinates, rows, original.objective, original.objectiveConstant,
        )
        val originalCheck = requireNotNull(invocation.linearSource).incumbentCompletionCheck(prepared.sourceMapping)
        out.resolve("arms.jsonl").bufferedWriter().use { report ->
            for (repeat in 0..1) {
                for (strategy in (if (repeat == 0) arms else arms.reversed())) {
                    val trial = Trial(target, request.theory, integer.toSet(), hamming, stop,
                        originalCheck, prepared.reconstruct)
                    report.appendLine(trial.run(repeat, strategy))
                    report.flush()
                }
            }
        }
        val oracle = Trial(target, request.theory, integer.toSet(), hamming, stop,
            originalCheck, prepared.reconstruct)
        out.resolve("positive-control.json").writeText(oracle.run(0, Strategy.Refutation, suppliedPose = args[0]))
    }

    private class Trial(
        private val target: SourceProofContext,
        params: TheoryParams,
        private val binary: Set<SourceCoordinate>,
        private val hamming: Map<SourceCoordinate, BigFraction>,
        containingStop: ExecutionControl,
        private val originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
        private val lift: (Sample) -> Sample,
    ) {
        private val stop = ExecutionControl.after(4.seconds) or containingStop
        private val funding = SourceLpFunding(minOf(params.sourceLpWorkLimit / 2, 20_000_000L),
            params.sourceLpAllocationLimit / 2)
        private val settings = params.copy(randomSeed = 8, timeout = stop, cancellation = stop,
            sourceIncumbentCompletion = false, sourceRefutationCenterStep = false)
        private val budget = SourceLpBudget(maxOperations = params.sourceLpOperations, funding = funding)
        private val checking = object : ExecutionControl() {
            override fun isCancelled(): Boolean = stop() || funding.paused
            override fun deadline() = stop.deadline()
            override val accounting = WorkMeter { units -> budget.observe(boundCertification = units) }
        }
        private val nextRows = target.premises.filterValues { row ->
            row.guards.isEmpty() && row.integerPins.isEmpty() &&
                row.inequality.coefficients.keys.all { it.kind == SourceCoordinate.Kind.Integer }
        }.toMutableMap()
        private val estimates = linkedMapOf<String, SourcePremise>()
        private val estimateCoordinate = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        private var leastEstimate: BigFraction? = null
        private val base = SourceProofContext(
            target.scope.copy(revision = target.scope.revision.copy(identity = SOURCE_SHA + "/recourse")),
            target.coordinates, target.premises - "proximity-target", target.objective, target.objectiveConstant,
        )
        private val poseReceipts = mutableListOf<String>()
        private var value: BigFraction? = null
        private var witness: Sample? = null
        private var disposition = "pose-cap"
        private var masterTurns = 0
        private var traversalTurns = 0
        private var redundantScoringRows = 0

        fun run(repeat: Int, strategy: Strategy, suppliedPose: String? = null): String {
            val started = System.nanoTime()
            funding.grant(funding.remainingWork)
            if (strategy.seedsProjection) {
                val linkCapacities = strategy.linksCapacities || strategy.exploresSource
                val projected = InitialBinaryProjection(target, checking, ::chargePreparation)
                    .project(linkCapacities)
                for ((name, row) in projected) {
                    nextRows[name] = SourcePremise(row)
                }
            }
            LinearAuthority(budget, retainLp = true).use { authority ->
                if (strategy == Strategy.Traversal) {
                    search(target, authority)?.let { sample -> accept(target, sample) }
                } else {
                    recover(authority, suppliedPose, strategy)
                }
            }
            return buildJsonObject {
                put("repeat", repeat)
                put("arm", if (suppliedPose == null) strategy.label else "positive-control")
                put("disposition", disposition)
                put("checkedObjective", value?.toString())
                put("pose", witness?.ints?.joinToString(""))
                witness?.exactReals?.let { values ->
                    put("liftedReals", JsonArray(values.map { JsonPrimitive(it.toString()) }))
                }
                put("masterConsultations", masterTurns)
                put("traversalConsultations", traversalTurns)
                put("maximumRedundantScoringRows", redundantScoringRows)
                put("poses", JsonArray(poseReceipts.map(::JsonPrimitive)))
                put("projectedRows", buildJsonObject {
                    for ((name, premise) in nextRows) {
                        if (!name.startsWith("feedback/") && !name.startsWith("initial/")) continue
                        val row = premise.inequality
                        put(name, "${coefficients(row.coefficients)} <= ${row.rhs}")
                    }
                })
                put("recourseOperations", budget.operations)
                put("recourseFloatWork", budget.measuredFloatWork)
                put("work", funding.spent)
                put("allocation", funding.allocated)
                put("wallNs", System.nanoTime() - started)
            }.toString()
        }

        private fun recover(authority: LinearAuthority, suppliedPose: String?, strategy: Strategy) {
            val objectiveBound = strategy != Strategy.Refutation
            var pose = suppliedPose ?: CENTER
            val tried = hashSetOf<String>()
            val refutedFlips = IntArray(CENTER.length)
            val maximum = if (suppliedPose == null) MAX_POSES else 1
            repeat(maximum) { round ->
                if (checking()) return
                if (!tried.add(pose)) {
                    disposition = "duplicate-pose"
                    return
                }
                val pins = binary.associateWith { BigFraction.ofLong(pose[it.id].digitToInt().toLong()) }
                val fixed = SourceCondition(lower = pins, upper = pins)
                val recourse = if (objectiveBound) base else target
                val pinned = recourse.atScope(recourse.scope.copy(condition = fixed))
                val result: LinearAuthorityResult = checkPose(authority, pinned)
                val sample = result.incumbent
                if (strategy == Strategy.PromotedCapacityExchanges || strategy == Strategy.ReusedCapacityBounds) {
                    if (sample != null) replayPromoted(sample, strategy == Strategy.ReusedCapacityBounds)
                    else disposition = "no-checked-center"
                    return
                }
                if (sample != null && (!objectiveBound || workingValue(sample) <= targetValue)) {
                    poseReceipts += "$pose:witness"
                    accept(target.atScope(target.scope.copy(condition = fixed)), sample)
                    return
                }
                val refutation = result.evidence?.takeIf { it.claim == SourceClaim.Refutation }
                val proof = refutation ?: result.bound.takeIf { objectiveBound }
                val cut = proof?.let { project(it, pinned, pins) }
                val stages = result.primalStages.filterKeys { it.contains("CLAIM") || it.contains("Termination") }
                val certificate = proof?.derivation?.let { it::class.simpleName }
                if (cut == null) {
                    poseReceipts += "$pose:projection-unavailable:$certificate:$stages"
                    disposition = "recourse-unresolved"
                    return
                }
                poseReceipts += "$pose:checked-projection:$certificate:${cut.supportSize}"
                nextRows["feedback/$round"] = SourcePremise(cut)
                if (strategy.exploresSource) {
                    when (strategy) {
                        Strategy.ForcedSupport -> exploreForcedSupport(authority, cut)
                        Strategy.AdaptiveDive -> exploreAdaptiveDive(authority, cut)
                        Strategy.CapacityExchanges -> exploreCapacityExchanges(authority, cut)
                        Strategy.ReleasedCapacityGroups -> exploreReleasedCapacityGroups(authority, cut)
                        else -> error("strategy does not explore source scopes")
                    }
                    return
                }
                if (round + 1 == maximum || checking()) return
                if (strategy.ranksObjective && proof.derivation is LinearPinnedObjective) estimate(round, cut)
                if (strategy.diversifies && proof.claim == SourceClaim.Refutation) {
                    for (id in CENTER.indices) if (pose[id] != CENTER[id]) refutedFlips[id]++
                }
                val ranked = strategy.ranksObjective && leastEstimate != null
                pose = if (strategy.searchesBinary) {
                    val search = ProjectedBinarySearch(CENTER, 6, nextRows.values.map { it.inequality },
                        estimates.values.map { it.inequality }, refutedFlips, checking, ::spendPreparation,
                        excludeRedundantRows = strategy == Strategy.RadiusBoundedBeam)
                    redundantScoringRows = maxOf(redundantScoringRows, search.redundantRows)
                    search.next(1 + (round + 1) % 6, tried) ?: run {
                        disposition = "no-binary-proposal"
                        return
                    }
                } else {
                    val choice = search(master(round, ranked), null, seekBetter = ranked) ?: return
                    choice.ints.joinToString("")
                }
            }
        }

        private fun forcedRoots(cut: SourceInequality, closes: Boolean? = null, limit: Int = 4): List<SourceCoordinate> {
            if (!spendPreparation(32L * binary.size, 128L * binary.size)) return emptyList()
            val coefficients = cut.coefficients
            val singletonRows = nextRows.values.map { it.inequality }.filter { it.supportSize == 1 }
            return binary.mapNotNull { coordinate ->
                if (closes != null && (CENTER[coordinate.id] == '1') != closes) return@mapNotNull null
                val possible = fixedValue(CENTER[coordinate.id] == '0')
                val weight = coefficients[coordinate] ?: return@mapNotNull null
                val gain = if (possible == BigFraction.ONE) weight else weight.negated()
                val permitted = singletonRows.all { row ->
                    row.coefficients[coordinate]?.let { it * possible <= row.rhs } ?: true
                }
                (coordinate to gain).takeIf { gain < BigFraction.ZERO && permitted }
            }.sortedWith { left, right -> left.second.compareTo(right.second) }.take(limit).map { it.first }
        }

        private fun exploreForcedSupport(authority: LinearAuthority, cut: SourceInequality) {
            disposition = "forced-support-exhausted"
            for (root in forcedRoots(cut)) {
                if (checking()) return
                val forced = fixedValue(CENTER[root.id] == '0')
                val exploratory = target.atScope(target.scope.copy(
                    condition = SourceCondition(lower = mapOf(root to forced), upper = mapOf(root to forced)),
                ))
                val relaxation: LinearAuthorityResult = checkPose(authority, exploratory)
                relaxation.incumbent?.let {
                    poseReceipts += "root/${root.id}:witness"
                    accept(exploratory, it)
                    return
                }
                if (!spendPreparation(32L * binary.size, 128L * binary.size)) return
                val released = binary.mapNotNull { coordinate ->
                    if (coordinate == root) return@mapNotNull null
                    val value = relaxation.relaxedPoint[coordinate] ?: return@mapNotNull null
                    val center = CENTER[coordinate.id].digitToInt()
                    val distance = kotlin.math.abs(value - center)
                    (coordinate to distance).takeIf { distance.isFinite() && distance > 1e-8 }
                }.sortedByDescending { it.second }.take(12).map { it.first }.toSet()
                if (released.isEmpty()) {
                    poseReceipts += "root/${root.id}:no-relaxation-support"
                    continue
                }
                val pins = (binary - released).associateWith {
                    if (it == root) forced else fixedValue(CENTER[it.id] == '1')
                }
                val conditioned = target.atScope(target.scope.copy(
                    condition = SourceCondition(lower = pins, upper = pins),
                ))
                poseReceipts += "root/${root.id}:released:${released.joinToString(",") { it.id.toString() }}"
                search(conditioned, authority)?.let {
                    accept(conditioned, it)
                    return
                }
            }
        }

        private class Dive(val root: SourceCoordinate, val pins: Map<SourceCoordinate, BigFraction>)

        private fun exploreAdaptiveDive(authority: LinearAuthority, cut: SourceInequality) {
            disposition = "adaptive-dive-exhausted"
            val preferred = ArrayDeque(forcedRoots(cut).map { root ->
                Dive(root, mapOf(root to fixedValue(CENTER[root.id] == '0')))
            })
            val alternatives = ArrayDeque<Dive>()
            repeat(24) {
                if (checking()) return
                val dive = preferred.removeFirstOrNull() ?: alternatives.removeFirstOrNull() ?: return
                val query = target.atScope(target.scope.copy(
                    condition = SourceCondition(lower = dive.pins, upper = dive.pins),
                ))
                val result: LinearAuthorityResult = checkPose(authority, query)
                val label = "root/${dive.root.id}/decisions/${dive.pins.size}"
                result.incumbent?.let { sample ->
                    poseReceipts += "$label:witness"
                    accept(query, sample)
                    if (witness != null) return
                }
                if (dive.pins.size == 8 || result.evidence?.claim == SourceClaim.Refutation) {
                    poseReceipts += "$label:${if (dive.pins.size == 8) "depth-limit" else "refutation"}"
                    return@repeat
                }
                if (!spendPreparation(32L * binary.size, 128L * binary.size)) return
                val fractional: List<Pair<SourceCoordinate, BigFraction>> = result.fractional
                val choice = fractional.asSequence()
                    .filter { (coordinate, _) -> coordinate in binary && coordinate !in dive.pins }
                    .map { (coordinate, value) -> coordinate to value.toDouble() }
                    .filter { (_, value) -> value.isFinite() && value in 0.0..1.0 }
                    .maxByOrNull { (coordinate, value) -> kotlin.math.abs(value - CENTER[coordinate.id].digitToInt()) }
                if (choice == null) {
                    poseReceipts += "$label:no-fractional-point"
                    return@repeat
                }
                val (coordinate, value) = choice
                val roundingUp = value >= 0.5
                poseReceipts += "$label:split:${coordinate.id}:${if (roundingUp) 1 else 0}"
                preferred.addLast(Dive(dive.root, dive.pins + (coordinate to fixedValue(roundingUp))))
                alternatives.addLast(Dive(dive.root, dive.pins + (coordinate to fixedValue(!roundingUp))))
            }
        }

        private class LocalExchange(val changes: Set<Int>, val objective: BigFraction)

        private fun replayPromoted(center: Sample, reuseBounds: Boolean) {
            val source = SourceProofContext(base.scope, base.coordinates, base.premises - "proximity-radius",
                base.objective, base.objectiveConstant, base.semanticsChecker, base.semantics)
            disposition = "promoted-declined"
            val exchange: LinearCapacityExchange =
                LinearCapacityExchange.start(source, center, cutoff, budget, originalCheck, checking,
                    aspiration + source.objectiveConstant, reuseCenterBounds = reuseBounds) ?: return
            exchange.use {
                disposition = "promoted-no-witness"
                val point = it.advance(checking)
                poseReceipts += "promoted-consultations:${it.consultations}"
                poseReceipts += "center-bound-rechecks:${it.reusedCenterBounds}"
                if (point != null) accept(target, point)
            }
        }

        private fun exploreReleasedCapacityGroups(authority: LinearAuthority, cut: SourceInequality) {
            disposition = "capacity-groups-exhausted"
            val graph = SourceCapacityExchanges(base, CENTER, checking, ::spendPreparation)
            val roots = forcedRoots(cut, closes = true, limit = 3)
            val opening = forcedRoots(cut, closes = false, limit = 3).map { it.id }
            for ((index, first) in roots.withIndex()) {
                for (second in roots.drop(index + 1)) {
                    if (!spendPreparation(32L * binary.size, 128L * binary.size)) return
                    val released = (graph.nearbyOpenings(first.id) + graph.nearbyOpenings(second.id) + opening).toSet()
                    if (checking()) return
                    val pins = (binary.filter { it.id !in released }).associateWith { coordinate ->
                        fixedValue(coordinate != first && coordinate != second && CENTER[coordinate.id] == '1')
                    }
                    val condition = SourceCondition(lower = pins, upper = pins)
                    val query = target.atScope(target.scope.copy(condition = condition))
                    val label = "capacity-group/${first.id},${second.id}/${released.sorted().joinToString(",")}"
                    val sample = search(query, authority)
                    poseReceipts += "$label:${if (sample == null) disposition else "witness"}"
                    if (sample != null) {
                        accept(query, sample)
                        if (witness != null) return
                    }
                }
            }
        }

        private fun exploreCapacityExchanges(authority: LinearAuthority, cut: SourceInequality) {
            disposition = "capacity-exchanges-exhausted"
            val graph = SourceCapacityExchanges(base, CENTER, checking, ::spendPreparation)
            val local = mutableListOf<LocalExchange>()
            val tried = hashSetOf<Set<Int>>()
            for (root in forcedRoots(cut, closes = true, limit = 3)) {
                val openings = graph.nearbyOpenings(root.id)
                val options = (0 until (1 shl openings.size)).sortedByDescending { it.countOneBits() }.take(4)
                var best: LocalExchange? = null
                for (option in options) {
                    val changes = openings.filterIndexed { index, _ -> option and (1 shl index) != 0 }.toSet() + root.id
                    val candidate = checkExchange(authority, changes, tried, localTrial = true) ?: continue
                    if (witness != null) return
                    if (best?.let { it.objective <= candidate.objective } != true) best = candidate
                }
                best?.let(local::add)
            }
            val combinations = local.flatMapIndexed { index, first ->
                local.drop(index + 1).map { second ->
                    LocalExchange(first.changes + second.changes, first.objective + second.objective)
                }
            }.sortedWith { left, right -> left.objective.compareTo(right.objective) }
            val additions = listOf(emptySet<Int>()) + forcedRoots(cut, closes = false, limit = 3).map { setOf(it.id) }
            for (added in additions) {
                for (combined in combinations) {
                    if (checking()) return
                    checkExchange(authority, combined.changes + added, tried, localTrial = false)
                    if (witness != null) return
                }
            }
        }

        private fun checkExchange(
            authority: LinearAuthority, changes: Set<Int>, tried: MutableSet<Set<Int>>, localTrial: Boolean,
        ): LocalExchange? {
            if (changes.size > 6 || !tried.add(changes) || !spendPreparation(32L * binary.size, 128L * binary.size)) {
                return null
            }
            val pins = binary.associateWith { fixedValue((CENTER[it.id] == '1') != (it.id in changes)) }
            val condition = SourceCondition(lower = pins, upper = pins)
            val query = if (localTrial) base else target
            val scoped = query.atScope(query.scope.copy(condition = condition))
            val result: LinearAuthorityResult = checkPose(authority, scoped)
            val label = (if (localTrial) "local/" else "combined/") + changes.sorted().joinToString(",")
            val sample = result.incumbent
            if (sample == null) {
                val reason = if (result.evidence?.claim == SourceClaim.Refutation) "refutation" else "unresolved"
                poseReceipts += "$label:$reason"
                return null
            }
            val objective = workingValue(sample)
            if (objective <= targetValue) {
                accept(target.atScope(target.scope.copy(condition = condition)), sample)
                if (witness != null) {
                    poseReceipts += "$label:original-checked"
                    return LocalExchange(changes, objective)
                }
            }
            if (localTrial && originalCheck(sample, objective, checking) && !checking()) {
                poseReceipts += "$label:local-checked:$objective"
                return LocalExchange(changes, objective)
            }
            poseReceipts += "$label:witness-unaccepted"
            return null
        }

        private fun fixedValue(one: Boolean): BigFraction =
            if (one) BigFraction.ONE else BigFraction.ZERO

        private fun spendPreparation(work: Long, allocation: Long): Boolean {
            if (checking() || work >= funding.availableWork || allocation >= funding.remainingAllocation) return false
            chargePreparation(work, allocation)
            return true
        }

        private fun chargePreparation(work: Long, allocation: Long) {
            budget.observe(preparation = work)
            funding.charge(0, allocation)
        }

        private fun estimate(round: Int, cut: SourceInequality) {
            val coefficients = cut.coefficients
            budget.observe(preparation = 16L * (coefficients.size + 1))
            funding.charge(0, 256L * (coefficients.size + 1))
            val intercept = cut.rhs - aspiration
            val lower = coefficients.values.fold(intercept.negated()) { sum, coefficient ->
                if (coefficient < BigFraction.ZERO) sum + coefficient else sum
            }
            leastEstimate = leastEstimate?.takeIf { it >= lower } ?: lower
            estimates["estimate/$round"] = SourcePremise(SourceInequality(
                coefficients + (estimateCoordinate to BigFraction.MINUS_ONE), intercept,
            ))
        }

        private fun master(round: Int, ranked: Boolean): SourceProofContext {
            val objective = if (ranked) mapOf(estimateCoordinate to BigFraction.ONE) else hamming
            val scope = SourceScope(SourceRevision("$SOURCE_SHA/master/$round", target.scope.revision.semantics),
                objective = SourceObjective(if (ranked) "predicted-objective" else "hamming", ObjectiveSense.MINIMIZE))
            if (!ranked) return SourceProofContext(scope, binary, nextRows, objective)
            val condition = SourceCondition(lower = mapOf(estimateCoordinate to requireNotNull(leastEstimate)),
                upper = mapOf(estimateCoordinate to aspiration))
            return SourceProofContext(scope.copy(condition = condition), binary + estimateCoordinate,
                nextRows + estimates, objective)
        }

        private fun checkPose(authority: LinearAuthority, pinned: SourceProofContext): LinearAuthorityResult {
            var result: LinearAuthorityResult
            do {
                val before = funding.spent
                result = authority.advance(pinned, checking, cuts = false)
            } while (result.paused && funding.spent > before && !checking())
            return result
        }

        private fun search(
            query: SourceProofContext, authority: LinearAuthority?, seekBetter: Boolean = false,
        ): Sample? {
            LinearAuthorityInvocation(query, settings, borrowedAuthority = authority, boundOrdered = true,
                guidance = true, funding = funding, cuts = false, useSourceGap = false).use { search ->
                var sample: Sample? = null
                val receive: (Sample, BigFraction) -> Unit = { point, _ -> sample = point }
                val completed = ExecutionControl { !seekBetter && sample != null }
                var remaining = 12
                while (remaining-- > 0) {
                    if (checking()) break
                    if (authority == null) masterTurns++ else traversalTurns++
                    val done = search.runSlice(completed, 10L, 64L, receive)
                    if (!seekBetter) sample?.let { return it }
                    if (done != null) {
                        sample?.let { return it }
                        disposition = "search-${done.reason}"
                        return null
                    }
                }
                sample?.let { return it }
                disposition = if (checking()) "grant-or-time" else "consultation-limit"
                return null
            }
        }

        private fun accept(query: SourceProofContext, sample: Sample) {
            val evidence = SourceEvidence(query.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
            val verified = SourceEvidenceVerifier(query.withLinearAuthority()).verify(evidence, checking)
            val objective = workingValue(sample)
            if (verified == SourceEvidenceCheck.Checked && objective < cutoff &&
                originalCheck(sample, objective, checking) && !checking()) {
                witness = lift(sample)
                value = objective
                disposition = "original-checked"
            } else disposition = "witness-unaccepted"
        }

        private fun workingValue(sample: Sample): BigFraction =
            target.objective.entries.fold(target.objectiveConstant) { total, (id, factor) ->
                val coordinate = if (id.kind == SourceCoordinate.Kind.Integer) BigFraction.ofLong(sample.ints[id.id])
                else requireNotNull(sample.exactReals)[id.id]
                total + factor * coordinate
            }

        private val targetValue = aspiration + target.objectiveConstant

        private fun project(
            proof: SourceEvidence,
            pinned: SourceProofContext,
            pins: Map<SourceCoordinate, BigFraction>,
        ): SourceInequality? {
            if (proof.scope != pinned.scope) return null
            val derivation = when (val wrapper = proof.derivation) {
                is LinearPinnedRefutation -> wrapper.conflict
                is LinearPinnedObjective -> wrapper.bound
                else -> return null
            }
            val combination = derivation as? SourceDerivation.Combination ?: return null
            val terms = if (proof.derivation is LinearPinnedObjective) combination.terms +
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("proximity-target"))
            else combination.terms
            val weights = mutableListOf<SourceDerivation.Combination.Term>()
            val coefficients = linkedMapOf<SourceCoordinate, BigFraction>()
            var rhs = BigFraction.ZERO
            for (term in terms) {
                if (checking() || term.weight < BigFraction.ZERO) return null
                val cited = term.derivation
                if (cited is SourceDerivation.Assumption && cited.coordinate in pins) continue
                val row = (cited as? SourceDerivation.Premise)?.id?.let { target.premise(it) } ?: return null
                if (row.guards.isNotEmpty() || row.integerPins.isNotEmpty() || row.inequality.strict) return null
                val cost = 1L + row.inequality.supportSize
                budget.observe(preparation = 16L * cost)
                funding.charge(0, 128L * cost)
                rhs += term.weight * row.inequality.rhs
                for ((id, coefficient) in row.inequality.coefficients) {
                    val sum = (coefficients[id] ?: BigFraction.ZERO) + coefficient * term.weight
                    if (sum.isZero) coefficients.remove(id) else coefficients[id] = sum
                }
                weights += term
            }
            if (weights.isEmpty() || coefficients.keys.any { it !in pins }) return null
            val activity = coefficients.entries.fold(BigFraction.ZERO) { total, (id, coefficient) ->
                total + coefficient * pins.getValue(id)
            }
            if (activity <= rhs) return null
            val cut = SourceInequality(coefficients, rhs)
            val evidence = SourceEvidence(target.scope, SourceClaim.Consequence(cut),
                SourceDerivation.Combination(weights))
            return cut.takeIf {
                SourceEvidenceVerifier(target).verify(evidence, checking) == SourceEvidenceCheck.Checked && !checking()
            }
        }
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

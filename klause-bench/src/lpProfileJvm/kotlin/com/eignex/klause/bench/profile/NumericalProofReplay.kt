package com.eignex.klause.bench.profile

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsCompiled
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.pipeline.LinearAuthorityInvocation
import com.eignex.klause.solver.pipeline.LinearInvocationResult
import com.eignex.klause.solver.pipeline.LinearLearnedUnitMode
import com.eignex.klause.solver.pipeline.SourceProofLearning
import com.eignex.klause.solver.pipeline.TheoryParams
import com.eignex.klause.solver.pipeline.linearAuthorityContext
import com.eignex.klause.solver.search.FrontierPriorityInheritance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long
import kotlin.time.TimeSource.Monotonic

internal fun runNumericalProofReplay(
    text: String,
    identity: String,
    options: Map<String, String>,
    stop: ExecutionControl,
) {
    val policy = SemanticOverrides(feasibilityTolerance = SourceTolerance(SemanticRational.ZERO),
        optimalityTolerance = OptimalityTolerance(),
        magnitudes = SourceMagnitudes(SemanticRational.of(parseBigInt("100000000000000000000"))),
    )
    val parsed = Mps.parse(text, policy)
    val source = checkNotNull(parsed.toLinearSourceProblem(policy, stop))
    val compiled = parsed.toProblem(semanticOverrides = policy)
    require(compiled.sourceExact && compiled.model.numBoolVars == 0)
    val objective = checkNotNull(compiled.objective).toLinearObjective()
    val minimized = if (compiled.maximize) objective.negated() else objective
    val context = checkNotNull(compiled.model.linearAuthorityContext(
        minimized, ObjectiveSense.MINIMIZE, stop, numericalIndicators = true,
    ))
    val verifier = SourceEvidenceVerifier(context.withLinearAuthority())
    val segmentLimit = options["proof-segments"]?.toLong()
    require(segmentLimit == null || segmentLimit > 0L)
    val sliceOffers = options["proof-slice-offers"]?.let { offers ->
        Json.parseToJsonElement(offers).jsonArray.map { it.jsonPrimitive.long }.also { work ->
            require(segmentLimit == work.size.toLong() && work.all { it > 0L })
        }
    }
    val sliceStops = options["proof-slice-stops"]?.let { stops ->
        Json.parseToJsonElement(stops).jsonArray.map { it.jsonPrimitive.long }.also {
            require(sliceOffers != null && it.size == sliceOffers.size && it.all { work -> work > 0L })
        }
    }
    val schedule = Json.parseToJsonElement(options.getValue("proof-incumbents")).jsonArray.map {
        if (segmentLimit == null) {
            val publication = it.jsonPrimitive.content
            val work = publication.substringBefore('|').toLong()
            val values = namedReplayValues(publication.substringAfter('|'), compiled)
            work to replaySample(values, compiled, source, stop)
        } else {
            val publication = it.jsonObject
            val segment = publication.getValue("afterSegments").jsonPrimitive.long
            val namedWitness = publication["witness"]
            require((namedWitness == null) != (publication["values"] == null))
            val values = if (namedWitness != null) {
                namedReplayValues(namedWitness.jsonPrimitive.content, compiled)
            } else {
                publication.getValue("values").jsonArray.map { value ->
                    replayValue(value.jsonPrimitive.content)
                }
            }
            require(segment in 0 until segmentLimit)
            val expectedObjective = replayValue(publication.getValue("objective").jsonPrimitive.content)
            segment to replaySample(values, compiled, source, stop, expectedObjective)
        }
    }
    require(schedule.isNotEmpty() && (segmentLimit != null || schedule.first().first == 0L))
    require(schedule.zipWithNext().all { (first, second) -> first.first < second.first })
    for ((_, sample) in schedule) {
        val check = verifier.verify(SourceEvidence(context.scope, SourceClaim.Witness(sample),
            SourceDerivation.SourceWitness), stop)
        require(check == SourceEvidenceCheck.Checked) { "Replay publication rejected by the frontier scope: $check" }
    }
    val nodes = options.getValue("nodes").toLong()
    val sliceWork = options["proof-slice-work"]?.toLong() ?: 64L
    require(sliceWork > 0L)
    val mode = options.getValue("proof-mode")
    val deferFirstCutoff = mode == "SecondCutoffReceiver" || mode == "SecondCutoffReceiverWithheld"
    val priority = when (mode) {
        "WholeCutoffRetainPriority" -> FrontierPriorityInheritance.RankAndFifo
        "WholeCutoffRetainRank" -> FrontierPriorityInheritance.Rank
        "WholeCutoffRetainFifo", "WholeCutoffFifoSkipRefuted", "WholeCutoffFifoNamed", "WholeCutoffFifoTrail",
        "WholeCutoffNamedWithheld", "WholeCutoffFifoTrailWithheld", "WholeCutoffFifoTrailCutoffWithheld" ->
            FrontierPriorityInheritance.Fifo
        "SecondCutoffReceiver", "SecondCutoffReceiverWithheld" -> FrontierPriorityInheritance.Fifo
        else -> null
    }
    val unitMode = when (mode) {
        "WholeCutoffFifoNamed", "WholeCutoffNamedWithheld" -> LinearLearnedUnitMode.Named
        "WholeCutoffFifoTrail", "WholeCutoffFifoTrailWithheld", "WholeCutoffFifoTrailCutoffWithheld" ->
            LinearLearnedUnitMode.Trail
        "SecondCutoffReceiver", "SecondCutoffReceiverWithheld" -> LinearLearnedUnitMode.Trail
        else -> LinearLearnedUnitMode.Opaque
    }
    val wholeCutoff = mode == "WholeCutoff" || mode == "WholeCutoffWithheld" || priority != null
    val proofLearning = when {
        mode == "WholeCutoffWithheld" || mode == "WholeCutoffNamedWithheld" ||
            mode == "WholeCutoffFifoTrailWithheld" -> SourceProofLearning.Withheld
        wholeCutoff -> SourceProofLearning.Automatic
        else -> SourceProofLearning.valueOf(mode)
    }
    val params = TheoryParams(nodeBudget = NodeBudget(nodes), maxDecisions = nodes,
        openWorkLimit = options.getValue("proof-work").toLong(),
        sourceLpWorkLimit = options.getValue("producer-work").toLong(), randomSeed = options.getValue("seed").toLong(),
        sourceProofLearning = proofLearning,
        cancellation = stop,
    )
    println("c sourceSha256=$identity")
    println("c sourcePolicy=exact")
    println("c maximize=${compiled.maximize}")
    var publication = 0
    var offered: Sample? = null
    val observed = ArrayList<Long>()
    val offeredAfter = ArrayList<Long>()
    val importedAfter = ArrayList<Long>()
    val consumedAfter = ArrayList<Long>()
    val settledWork = ArrayList<Long>()
    val started = Monotonic.markNow()
    var solveNs = 0L
    var slices = 0L
    var reachedHorizon = false
    val cutoffEvents = ArrayList<String>()
    val (result, pendingMass) = LinearAuthorityInvocation(
        context, params, external = { offered.also { offered = null } }, boundOrdered = true,
        onIncumbentImport = { importedAfter += slices },
        onIncumbentUse = { consumedAfter += slices },
        observeExternalIncumbents = true, useSourceGap = false, allowCutoffProofUnits = !wholeCutoff,
        learnedSurvivorPriority = priority, learnedUnitMode = unitMode,
        skipLearnedRefutedSibling = mode == "WholeCutoffFifoSkipRefuted" || unitMode != LinearLearnedUnitMode.Opaque,
        withholdCutoffLearning = mode == "WholeCutoffFifoTrailCutoffWithheld" || mode == "SecondCutoffReceiverWithheld",
        deferFirstCutoff = deferFirstCutoff,
        cutoffTrace = { stage, proof, receiver, work ->
            val value = ((proof.claim as SourceClaim.Bound).value as SourceValue.Rational).value
            cutoffEvents += "$stage|$slices|$work|$value|${cutoffCondition(proof.scope.condition)}|" +
                cutoffCondition(receiver)
        },
    ).use { invocation ->
        var done: LinearInvocationResult?
        do {
            val work = invocation.work
            val clock = if (segmentLimit == null) work else slices
            if (publication < schedule.size && schedule[publication].first <= clock) {
                offered = schedule[publication++].second
                observed += work
                offeredAfter += slices
            }
            val slice = if (segmentLimit == null) {
                schedule.getOrNull(publication)?.let { (it.first - work).coerceIn(1L, sliceWork) } ?: sliceWork
            } else sliceOffers?.get(slices.toInt()) ?: sliceWork
            val stopWork = sliceStops?.get(slices.toInt()) ?: slice
            done = invocation.runSliceWithGrant(stop, Long.MAX_VALUE, stopWork, slice) { _, _ -> }
            if (sliceOffers != null) settledWork += invocation.work - work
            slices++
            if (done == null && slices == segmentLimit) {
                reachedHorizon = true
                done = checkNotNull(invocation.runSlice(ExecutionControl { true }, Long.MAX_VALUE, 0L) { _, _ -> })
            }
        } while (done == null)
        solveNs = started.elapsedNow().inWholeNanoseconds
        done to pendingIntegerBoxMass(invocation, compiled, stop)
    }
    println("c proofReplayNs=$solveNs")
    val openWork = result.stats.openTheory
    val decisions = openWork.openBoolDecisions + openWork.openIntDecisions + openWork.openTheoryDecisions
    println("c proofReplayDecisions=$decisions")
    if (sliceOffers == null) println("c proofReplaySliceWork=$sliceWork")
    println("c proofReplaySlices=$slices")
    println("c proofReplayActualWork=${observed.joinToString(",")}")
    println("c proofReplayOfferedAfterSegments=${offeredAfter.joinToString(",")}")
    println("c proofReplayImportedAfterSegments=${importedAfter.joinToString(",")}")
    println("c proofReplayConsumedAfterSegments=${consumedAfter.joinToString(",")}")
    if (sliceOffers != null) {
        println("c proofReplaySliceOffers=${sliceOffers.joinToString(",")}")
        println("c proofReplaySettledWork=${settledWork.joinToString(",")}")
    }
    sliceStops?.let { println("c proofReplaySliceStops=${it.joinToString(",")}") }
    println("c proofReplayReachedHorizon=$reachedHorizon")
    println("c proofReplayTermination=${result.reason}")
    for ((index, event) in cutoffEvents.withIndex()) println("c proofReplayCutoffTrace$index=$event")
    pendingMass?.let { println("c proofReplayPendingIntegerBoxMass=$it") }
    for ((key, count) in result.stats.smt.completeSearchStages.orEmpty()) println("c $key=$count")
    result.bound?.let {
        check(verifier.verify(it, stop) == SourceEvidenceCheck.Checked)
        val bound = ((it.claim as SourceClaim.Bound).value as SourceValue.Rational).value
        val units = bound * BigFraction.ofLong(compiled.objectiveScale).reciprocal()
        println("c proofReplaySourceBound=${if (compiled.maximize) units.negated() else units}")
    }
    result.terminal?.let { check(verifier.verify(it, stop) == SourceEvidenceCheck.Checked) }
    result.incumbent?.let { sample ->
        val values = compiled.columns.map { column ->
            if (column.real) checkNotNull(sample.exactReals)[column.id]
            else BigFraction.of(sample.exactIntValue(column.id), BIG_ONE)
        }
        val witness = checkNotNull(source.checkMpsWitness(values, stop))
        println("o ${checkNotNull(witness.objective)}")
        println(compiled.columns.zip(witness.values).joinToString(" ", prefix = "v ") { (column, value) ->
            "${column.name}=$value"
        })
    }
    println("s " + when (result.terminal?.claim) {
        is SourceClaim.Optimal -> "OPTIMUM FOUND"
        SourceClaim.Refutation -> "UNSATISFIABLE"
        else -> if (result.incumbent != null) "SATISFIABLE" else "UNKNOWN"
    })
}

private fun cutoffCondition(condition: SourceCondition): String = buildString {
    for ((id, value) in condition.bools.entries.sortedBy { it.key }) append("B$id:$value,")
    val order = compareBy<SourceCoordinate>({ it.kind }, { it.id })
    for ((coordinate, value) in condition.lower.toSortedMap(order)) {
        append("${coordinate.kind}${coordinate.id}:L$value,")
    }
    for ((coordinate, value) in condition.upper.toSortedMap(order)) {
        append("${coordinate.kind}${coordinate.id}:U$value,")
    }
    append("rows:${condition.integerRows.size}")
}

private fun pendingIntegerBoxMass(
    invocation: LinearAuthorityInvocation,
    compiled: MpsCompiled,
    stop: ExecutionControl,
): BigFraction? {
    val bounds = compiled.model.intBounds
    val ids = (0 until compiled.model.numIntVars).map { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
    if (ids.any { !bounds.hasLower(it.id) || !bounds.hasUpper(it.id) }) return null
    val limits = ids.map { it to (bigIntOf(bounds.lower(it.id)) to bigIntOf(bounds.upper(it.id))) }
    var pending = BigFraction.ZERO
    val measured = invocation.visitPendingRegions { condition ->
        if (stop() || condition.bools.isNotEmpty() || condition.integerRows.isNotEmpty()) {
            return@visitPendingRegions false
        }
        var mass = BigFraction.ONE
        for ((id, range) in limits) {
            val lower = condition.boundValue(id, false)
            val upper = condition.boundValue(id, true)
            if (lower == null && upper == null) continue
            if ((lower != null && lower.den != BIG_ONE) || (upper != null && upper.den != BIG_ONE)) {
                return@visitPendingRegions false
            }
            val lo = maxOf(range.first, lower?.num ?: range.first)
            val hi = minOf(range.second, upper?.num ?: range.second)
            if (lo > hi) {
                mass = BigFraction.ZERO
                break
            }
            mass *= BigFraction.of(hi - lo + BIG_ONE, range.second - range.first + BIG_ONE)
        }
        pending += mass
        true
    }
    return pending.takeIf { measured && it <= BigFraction.ONE }
}

private fun namedReplayValues(line: String, compiled: MpsCompiled): List<BigFraction> {
    require(line.startsWith("v "))
    val values = line.removePrefix("v ").trim().split(' ').associate {
        it.substringBefore('=') to replayValue(it.substringAfter('='))
    }
    require(values.size == compiled.columns.size)
    return compiled.columns.map { values.getValue(it.name) }
}

private fun replayValue(value: String): BigFraction {
    val numerator = parseBigInt(value.substringBefore('/'))
    val denominator = value.substringAfter('/', "").takeIf(String::isNotEmpty)?.let(::parseBigInt) ?: BIG_ONE
    return BigFraction.of(numerator, denominator)
}

private fun replaySample(
    values: List<BigFraction>,
    compiled: MpsCompiled,
    source: LinearSourceProblem,
    stop: ExecutionControl,
    expectedObjective: BigFraction? = null,
): Sample {
    require(values.size == compiled.columns.size)
    val checked = checkNotNull(source.checkMpsWitness(values, stop))
    require(expectedObjective == null || checked.objective == expectedObjective)
    val ints = LongArray(compiled.model.numIntVars)
    val reals = MutableList(compiled.model.numRealVars) { BigFraction.ZERO }
    for ((column, value) in compiled.columns.zip(checked.values)) {
        if (column.real) reals[column.id] = value else {
            require(value.den == BIG_ONE)
            ints[column.id] = value.num.toLongExact()
        }
    }
    val originalReals = compiled.columns.filter { it.real }.map { it.id }.toSet()
    val derived = reals.indices.filterNot(originalReals::contains)
    require(derived.size <= 1)
    // The exact MPS compilation may represent a mixed objective by a defining real column.
    derived.singleOrNull()?.let { id ->
        reals[id] = checkNotNull(checked.objective) * BigFraction.ofLong(compiled.objectiveScale)
    }
    return Sample(BooleanArray(0), ints, DoubleArray(reals.size) { reals[it].toDouble() }, reals)
}

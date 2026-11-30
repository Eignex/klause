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
import com.eignex.klause.lp.optimization.LinearAuthorityCapture
import com.eignex.klause.lp.optimization.LinearAuthorityCapturedQuery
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
import com.eignex.klause.solver.pipeline.LinearRegionWork
import com.eignex.klause.solver.pipeline.SourceReliabilityBranching
import com.eignex.klause.solver.pipeline.TheoryParams
import com.eignex.klause.solver.pipeline.linearAuthorityContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.toLongExact
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.add
import kotlinx.serialization.json.buildJsonArray
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long
import kotlinx.serialization.json.put
import kotlin.time.TimeSource.Monotonic

private const val MAX_BRANCH_TRACE_QUERIES = 1_024
private const val MAX_BRANCH_TRACE_EVENTS = 2_048
private val traceWorkPhases = listOf(
    "preparation", "float", "continuation", "refinement", "boundCertification", "conflictCertification",
)

internal fun runNumericalBranchingReplay(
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
    val segmentLimit = options.getValue("branch-segments").toLong()
    val sliceWork = options.getValue("branch-slice-work").toLong()
    require(segmentLimit > 0L && sliceWork > 0L)
    val schedule = Json.parseToJsonElement(options.getValue("branch-incumbents")).jsonArray.map {
        val publication = it.jsonObject
        val segment = publication.getValue("afterSegments").jsonPrimitive.long
        require(segment in 0 until segmentLimit)
        val expectedObjective = replayValue(publication.getValue("objective").jsonPrimitive.content)
        val sample = replaySample(publication.getValue("witness").jsonPrimitive.content, compiled, source,
            stop, expectedObjective)
        val check = verifier.verify(SourceEvidence(context.scope, SourceClaim.Witness(sample),
            SourceDerivation.SourceWitness), stop)
        require(check == SourceEvidenceCheck.Checked) { "Replay publication rejected by the frontier scope: $check" }
        segment to sample
    }
    require(schedule.zipWithNext().all { (first, second) -> first.first < second.first })
    val nodes = options.getValue("nodes").toLong()
    val params = TheoryParams(nodeBudget = NodeBudget(nodes), maxDecisions = nodes,
        openWorkLimit = options.getValue("branch-work").toLong(),
        sourceLpWorkLimit = options.getValue("producer-work").toLong(), randomSeed = options.getValue("seed").toLong(),
        sourceReliabilityBranching = SourceReliabilityBranching.valueOf(options.getValue("branch-policy")),
        cancellation = stop,
    )
    println("c sourceSha256=$identity")
    println("c sourcePolicy=exact")
    println("c maximize=${compiled.maximize}")
    var publication = 0
    var offered: Sample? = null
    val offeredAfter = ArrayList<Long>()
    val importedAfter = ArrayList<Long>()
    val usedAfter = ArrayList<Long>()
    var slices = 0L
    val traceEnabled = options.getValue("branch-trace").toBooleanStrict()
    val resetBeforeQuery = options["branch-reset-before-query"]?.toLong()?.takeUnless { it == 0L }
    val saveBeforeQuery = options["branch-save-before-query"]?.toLong()?.takeUnless { it == 0L }
    val frontierCheckpoints = options["branch-frontier-checkpoints"]?.toBooleanStrict() ?: false
    require(resetBeforeQuery == null || (resetBeforeQuery > 1L && traceEnabled))
    require(saveBeforeQuery == null || (resetBeforeQuery != null && saveBeforeQuery in 2L until resetBeforeQuery))
    require(!frontierCheckpoints || resetBeforeQuery == null)
    val trace = if (traceEnabled) ArrayList<JsonObject>() else null
    val workTrace = if (traceEnabled) ArrayList<JsonObject>() else null
    val pendingTrace = if (traceEnabled) ArrayList<SourceCondition>() else null
    var traceLimited = false
    var workTraceLimited = false
    var pendingTraceLimited = false
    val started = Monotonic.markNow()
    val result = LinearAuthorityInvocation(
        context, params, external = { offered.also { offered = null } }, boundOrdered = true,
        onIncumbentImport = { importedAfter += slices }, onIncumbentUse = { usedAfter += slices },
        observeExternalIncumbents = true,
        resetNumericalBeforeQuery = resetBeforeQuery,
        saveNumericalBeforeQuery = saveBeforeQuery,
        frontierCheckpoints = frontierCheckpoints,
        onRegionWork = workTrace?.let { events ->
            { work ->
                if (events.size < MAX_BRANCH_TRACE_EVENTS) {
                    events += branchTraceWork(work, slices)
                } else {
                    workTraceLimited = true
                }
            }
        },
    ).use { invocation ->
        var done: LinearInvocationResult?
        do {
            val capture = trace?.let {
                val retain = minOf(128, MAX_BRANCH_TRACE_QUERIES - it.size)
                LinearAuthorityCapture(retain, 2_000_000L, 64L * 1_024 * 1_024, stop).also(invocation::captureTo)
            }
            if (publication < schedule.size && schedule[publication].first == slices) {
                offered = schedule[publication++].second
                offeredAfter += slices
            }
            done = invocation.runSlice(stop, Long.MAX_VALUE, sliceWork) { _, _ -> }
            if (capture != null) {
                traceLimited = traceLimited || capture.limited
                for (query in capture.records) trace += branchTraceQuery(query, slices)
            }
            slices++
        } while (done == null && slices < segmentLimit)
        println("c branchReplayReachedHorizon=${done == null}")
        val terminal = done ?: checkNotNull(
            invocation.runSlice(ExecutionControl { true }, Long.MAX_VALUE, 0L) { _, _ -> },
        )
        if (pendingTrace != null) {
            pendingTraceLimited = !invocation.visitPendingRegions { condition ->
                if (pendingTrace.size == MAX_BRANCH_TRACE_EVENTS || stop()) {
                    false
                } else {
                    pendingTrace += condition
                    true
                }
            }
        }
        terminal
    }
    println("c branchReplayNs=${started.elapsedNow().inWholeNanoseconds}")
    val openWork = result.stats.openTheory
    if (resetBeforeQuery != null) {
        check(result.stats.smt.completeSearchStages?.get("numericalReplayResets") == 1L)
    }
    val decisions = openWork.openBoolDecisions + openWork.openIntDecisions + openWork.openTheoryDecisions
    println("c branchReplayDecisions=$decisions")
    println("c branchReplaySlices=$slices")
    println("c branchReplayOfferedAfterSegments=${offeredAfter.joinToString(",")}")
    println("c branchReplayImportedAfterSegments=${importedAfter.joinToString(",")}")
    println("c branchReplayUsedAfterSegments=${usedAfter.joinToString(",")}")
    println("c branchReplayTermination=${result.reason}")
    for ((key, count) in result.stats.smt.completeSearchStages.orEmpty()) println("c $key=$count")
    if (trace != null) {
        println("c branchTraceLimited=$traceLimited")
        for ((index, query) in trace.withIndex()) println("c branchTraceQuery${index + 1}=$query")
    }
    if (workTrace != null) {
        println("c branchTraceWorkLimited=$workTraceLimited")
        for ((index, work) in workTrace.withIndex()) {
            println("c branchTraceWork${index + 1}=$work")
        }
    }
    if (pendingTrace != null) {
        println("c branchTracePendingLimited=$pendingTraceLimited")
        for ((index, condition) in pendingTrace.withIndex()) {
            println("c branchTracePending${index + 1}=${scopeCondition(condition)}")
        }
    }
    result.bound?.let {
        check(verifier.verify(it, stop) == SourceEvidenceCheck.Checked)
        val bound = ((it.claim as SourceClaim.Bound).value as SourceValue.Rational).value
        val units = bound * BigFraction.ofLong(compiled.objectiveScale).reciprocal()
        println("c branchReplaySourceBound=${if (compiled.maximize) units.negated() else units}")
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

private fun branchTraceQuery(query: LinearAuthorityCapturedQuery, segment: Long): JsonObject = buildJsonObject {
    put("segment", segment)
    put("scope", scopeCondition(query.context.scope.condition))
    query.parent?.let { put("parent", scopeCondition(it.condition)) }
    query.parentQuery?.let { put("parentQuery", it) }
    put("state", query.state)
    put("boundDisposition", query.boundDisposition)
    val bound = ((query.bound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
    bound?.let { put("bound", it.toString()) }
    put("refutation", query.refutation != null)
    query.incumbent?.let { put("incumbent", it.toString()) }
}

private fun branchTraceWork(work: LinearRegionWork, segment: Long): JsonObject = buildJsonObject {
    put("segment", segment + 1)
    put("scope", scopeCondition(work.condition))
    put("activity", work.activity.name)
    put("workBefore", work.workBefore)
    put("work", work.work)
    put("allocation", work.allocation)
    put("phases", buildJsonObject {
        for ((index, name) in traceWorkPhases.withIndex()) {
            put(name, work.phases[index])
        }
        put("other", work.work - work.phases.sum())
    })
}

private fun scopeCondition(condition: SourceCondition): JsonObject = buildJsonObject {
    put("bools", buildJsonObject {
        for ((id, pin) in condition.bools.toSortedMap()) put(id.toString(), pin)
    })
    put("lower", coefficients(condition.lower))
    put("upper", coefficients(condition.upper))
    put("rows", buildJsonArray {
        for (row in condition.integerRows) {
            add(buildJsonObject {
                put("coefficients", coefficients(row.coefficients))
                put("rhs", row.rhs.toString())
                put("strict", row.strict)
            })
        }
    })
}

private fun coefficients(values: Map<SourceCoordinate, BigFraction>): JsonObject = buildJsonObject {
    for ((coordinate, value) in values.entries.sortedWith(compareBy({ it.key.kind.ordinal }, { it.key.id }))) {
        put("${coordinate.kind.name}:${coordinate.id}", value.toString())
    }
}

private fun replayValue(value: String): BigFraction {
    val numerator = parseBigInt(value.substringBefore('/'))
    val denominator = value.substringAfter('/', "").takeIf(String::isNotEmpty)?.let(::parseBigInt) ?: BIG_ONE
    return BigFraction.of(numerator, denominator)
}

private fun replaySample(
    witness: String,
    compiled: MpsCompiled,
    source: LinearSourceProblem,
    stop: ExecutionControl,
    expectedObjective: BigFraction,
): Sample {
    require(witness.startsWith("v "))
    val named = witness.removePrefix("v ").trim().split(' ').associate { entry ->
        entry.substringBefore('=') to replayValue(entry.substringAfter('='))
    }
    require(named.size == compiled.columns.size)
    val checked = checkNotNull(source.checkMpsWitness(compiled.columns.map { named.getValue(it.name) }, stop))
    require(checked.objective == expectedObjective)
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
        reals[id] = expectedObjective * BigFraction.ofLong(compiled.objectiveScale)
    }
    return Sample(BooleanArray(0), ints, DoubleArray(reals.size) { reals[it].toDouble() }, reals)
}

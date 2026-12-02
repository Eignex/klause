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
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.optimization.LinearAuthorityResult
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteNumericalCompanions
import com.eignex.klause.solver.pipeline.FinitePipelinePreparation
import com.eignex.klause.solver.pipeline.LinearAuthorityInvocation
import com.eignex.klause.solver.pipeline.LinearCheckpointQueryObserver
import com.eignex.klause.solver.pipeline.LinearInvocationResult
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionPolicy
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceReliabilityBranching
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.TheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.toLongExact
import kotlinx.serialization.Serializable
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import kotlinx.serialization.json.putJsonObject

@Serializable
private data class CheckpointPublication(val objective: String, val witness: String)

@Serializable
private data class CheckpointSlice(val offer: Long, val workStop: Long, val publication: CheckpointPublication? = null)

internal fun runNumericalCheckpointReplay(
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
    val seed = options.getValue("seed").toLong()
    val preparation = prepareNumericalReplay(source, seed, stop)
    val model = preparation.executableProblem()
    require(model.numBoolVars == 0 && model.numIntVars == compiled.model.numIntVars &&
        model.numRealVars == compiled.model.numRealVars)
    val context = checkNotNull(FiniteNumericalCompanions.captureContext(
        model, checkNotNull(preparation.objective), stop,
    ))
    val verifier = SourceEvidenceVerifier(context.withLinearAuthority())
    val slices = Json.decodeFromString<List<CheckpointSlice>>(options.getValue("checkpoint-schedule"))
    require(slices.isNotEmpty() && slices.all { it.offer > 0L && it.workStop > 0L })
    val publications = slices.map { slice ->
        slice.publication?.let { publication ->
            checkpointSample(publication, compiled, source, stop).also { sample ->
                val evidence = SourceEvidence(context.scope, SourceClaim.Witness(sample),
                    SourceDerivation.SourceWitness)
                require(verifier.verify(evidence, stop) == SourceEvidenceCheck.Checked)
            }
        }
    }
    val nodes = options.getValue("nodes").toLong()
    val branching = when (options.getValue("checkpoint-mode")) {
        "automatic" -> SourceReliabilityBranching.Automatic
        "withheld" -> SourceReliabilityBranching.Withheld
        else -> error("invalid replay branching mode")
    }
    val params = TheoryParams(nodeBudget = NodeBudget(nodes), maxDecisions = nodes,
        sourceLpWorkLimit = options.getValue("producer-work").toLong(),
        sourceLpAllocationLimit = options.getValue("checkpoint-allocation").toLong(),
        randomSeed = seed, cancellation = stop,
        sourceReliabilityBranching = branching,
    )
    val trace = CheckpointWorkTrace()
    var offered: Sample? = null
    val imported = ArrayList<Int>()
    val consumed = ArrayList<Int>()
    val worked = ArrayList<Long>()
    val result = LinearAuthorityInvocation(context, params, external = { offered }, boundOrdered = true,
        onIncumbentImport = { imported += trace.slice }, onIncumbentUse = { consumed += trace.slice },
        useSourceGap = false, queryObserver = trace,
    ).use { invocation ->
        for ((index, slice) in slices.withIndex()) {
            trace.slice = index
            offered = publications[index]
            val before = invocation.work
            val terminal = invocation.runSliceWithGrant(stop, Long.MAX_VALUE, slice.workStop, slice.offer) { _, _ -> }
            worked += invocation.work - before
            if (terminal != null) break
        }
        invocation.snapshot(TerminationReason.BudgetExhausted)
    }
    println("c sourceSha256=$identity")
    println("c sourcePolicy=exact")
    println("c maximize=${compiled.maximize}")
    println("c checkpointReplaySlices=${worked.size}")
    println("c checkpointReplayCommittedWork=${worked.joinToString(",")}")
    println("c checkpointReplayImportedSlices=${imported.joinToString(",")}")
    println("c checkpointReplayConsumedSlices=${consumed.joinToString(",")}")
    println("c checkpointReplayQueries=${trace.queries}")
    println("c checkpointReplayReason=${result.reason}")
    for ((key, count) in result.stats.smt.completeSearchStages.orEmpty()) println("c $key=$count")
    reportCheckpointResult(result, compiled, verifier, source, preparation, stop)
}

private fun prepareNumericalReplay(
    source: LinearSourceProblem, seed: Long, stop: ExecutionControl,
): FinitePipelinePreparation {
    val engine = FiniteEngine.MIXED
    val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
        ExecutionOperation.OPTIMIZE, engine,
        maximize = source.objective?.sense == ObjectiveSense.MAXIMIZE, cancellation = stop))
    val policy = SourceExecutionPolicy()
    val prepared = SourceSetup.execute(SourceExecutionRequest(invocation, policy,
        ExecutionOptions.parse(emptyList()), finiteRequest = { shape ->
            policy.finiteRequest(shape, engine, cancellation = stop, randomSeed = seed, prepareOnly = true)
        }, randomSeed = seed, timeout = stop, cancellation = stop))
    return (prepared as SourceExecutionResult.Finite).result.preparation
}

private fun reportCheckpointResult(
    result: LinearInvocationResult,
    compiled: MpsCompiled,
    verifier: SourceEvidenceVerifier,
    source: LinearSourceProblem,
    preparation: FinitePipelinePreparation,
    stop: ExecutionControl,
) {
    result.bound?.let {
        check(verifier.verify(it, stop) == SourceEvidenceCheck.Checked)
        val bound = ((it.claim as SourceClaim.Bound).value as SourceValue.Rational).value
        val sourceBound = preparation.sourceMapping?.objectiveAdjustment?.sourceValue(bound) ?: bound
        val units = sourceBound * BigFraction.ofLong(compiled.objectiveScale).reciprocal()
        println("c checkpointReplaySourceBound=${if (compiled.maximize) units.negated() else units}")
    }
    result.terminal?.let { check(verifier.verify(it, stop) == SourceEvidenceCheck.Checked) }
    result.incumbent?.let(preparation.reconstruct)?.let { sample ->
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

private fun checkpointSample(
    publication: CheckpointPublication,
    compiled: MpsCompiled,
    source: LinearSourceProblem,
    stop: ExecutionControl,
): Sample {
    require(publication.witness.startsWith("v "))
    val values = publication.witness.removePrefix("v ").trim().split(' ').associate {
        it.substringBefore('=') to checkpointFraction(it.substringAfter('='))
    }
    require(values.size == compiled.columns.size)
    val checked = checkNotNull(source.checkMpsWitness(compiled.columns.map { values.getValue(it.name) }, stop))
    require(checked.objective == checkpointFraction(publication.objective))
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
    derived.singleOrNull()?.let { id ->
        reals[id] = checkNotNull(checked.objective) * BigFraction.ofLong(compiled.objectiveScale)
    }
    return Sample(BooleanArray(0), ints, DoubleArray(reals.size) { reals[it].toDouble() }, reals)
}

private fun checkpointFraction(value: String): BigFraction = BigFraction.of(
    parseBigInt(value.substringBefore('/')),
    value.substringAfter('/', "").takeIf(String::isNotEmpty)?.let(::parseBigInt) ?: BIG_ONE,
)

private class CheckpointWorkTrace : LinearCheckpointQueryObserver {
    var slice = 0
    var queries = 0
        private set
    private lateinit var condition: SourceCondition
    private var continued = false
    private lateinit var before: Map<String, Long>

    override fun begin(condition: SourceCondition, continued: Boolean, budget: SourceLpBudget) {
        this.condition = condition
        this.continued = continued
        before = budget.queryCharges()
    }

    override fun end(result: LinearAuthorityResult, budget: SourceLpBudget) {
        require(condition.bools.isEmpty() && condition.integerRows.isEmpty())
        val delta = budget.queryCharges().mapValues { (phase, value) -> value - before.getValue(phase) }
        val bound = (result.bound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational
        val observation = buildJsonObject {
            put("query", queries++)
            put("slice", slice)
            put("continued", continued)
            put("paused", result.paused)
            put("evidence", result.evidence?.claim?.let { it::class.simpleName })
            put("bound", bound?.value?.toString())
            putJsonObject("lower") {
                condition.lower.forEach { (at, value) -> put("${at.kind}:${at.id}", value.toString()) }
            }
            putJsonObject("upper") {
                condition.upper.forEach { (at, value) -> put("${at.kind}:${at.id}", value.toString()) }
            }
            putJsonObject("charge") { delta.forEach { (phase, work) -> put(phase, work) } }
        }
        System.err.println("checkpoint query $observation")
    }

    private fun SourceLpBudget.queryCharges(): Map<String, Long> = mapOf(
        "funded" to checkNotNull(funding).spent,
        "allocation" to checkNotNull(funding).allocated,
        "preparation" to measuredPreparationWork,
        "floating" to measuredFloatWork,
        "continuation" to measuredContinuationWork,
        "refinement" to measuredRefinementWork,
        "bound" to measuredBoundCertificationWork,
        "conflict" to measuredConflictCertificationWork,
    )
}

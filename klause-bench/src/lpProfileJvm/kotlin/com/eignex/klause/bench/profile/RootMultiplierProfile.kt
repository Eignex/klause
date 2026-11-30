package com.eignex.klause.bench.profile

import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.formats.opb.toProblem
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatEvidenceModel
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundSlack
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.PdhgStop
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.RestartedPdhg
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.ceilLong
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.certifyLpIntegerBoundOnly
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.toLongExact
import java.io.DataOutputStream
import java.io.File
import java.io.OutputStream
import java.security.DigestOutputStream
import java.security.MessageDigest
import java.util.HexFormat
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeMark
import kotlin.time.TimeSource.Monotonic

internal object RootMultiplierProfile {
    @JvmStatic
    fun main(args: Array<String>) {
        val options = args.associate { it.substringBefore('=') to it.substringAfter('=') }
        val containing = ExecutionControl.after(options.getValue("timeout-ms").toLong().milliseconds)
        val bytes = File(options.getValue("source")).readBytes()
        val sha256 = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes))
        require(sha256 == options.getValue("sha256")) { "source identity differs" }
        if (options.getValue("producer") == "checkpoint-replay") {
            runNumericalCheckpointReplay(bytes.decodeToString(), sha256, options, containing)
            return
        }
        val started = Monotonic.markNow()
        val input = parse(options.getValue("format"), bytes.decodeToString(), options.getValue("mps-policy"))
        val relaxation = CpToLpRelaxation(input.problem, input.objective).build(RootDomains(input.problem),
            cancellation = containing)
        val assemblyNs = started.elapsedNow().inWholeNanoseconds
        val census = options.getValue("producer") == "census"
        val rawModel = relaxation.model
        val model = if (census) rawModel else {
            val authority = requireNotNull(rawModel.authoritativeModel()) { "LP authority unavailable" }
            requireNotNull(LpExactState(authority).toWorkingModel(LpProjectionMeter(cancellation = containing)))
        }
        println("c sourceSha256=$sha256")
        println("c sourcePolicy=${input.policy}")
        println("c maximize=${input.maximize}")
        println("c assemblyNs=$assemblyNs")
        reportShape(model, containing)
        if (census) return
        val workingNs = started.elapsedNow().inWholeNanoseconds
        println("c workingModelNs=$workingNs")
        val queryStarted = Monotonic.markNow()
        val query = containing or ExecutionControl.after(options.getValue("root-ms").toLong().milliseconds)
        val work = options.getValue("producer-work").toLong()
        val warmWork = options.getValue("warm-work").toLong()
        val useSimplex = options.getValue("producer") == "simplex"
        val warm = if (warmWork > 0L) prepareWarm(model, warmWork, work, query) else null
        val setup = if (useSimplex) openSimplex(model, warm?.simplex, work, query) else {
            warm?.simplex?.close()
            null
        }
        val consumer = BoundConsumer(model, input.slack, relaxation.objectiveConstant,
            options.getValue("check-work").toLong(), query, queryStarted)
        consumer.check(baseline = true) { DoubleArray(model.m) }
        try {
            if (useSimplex) {
                val opened = requireNotNull(setup)
                val simplex = opened.simplex
                if (simplex != null) runSimplex(simplex, work, opened.work, query, consumer) else {
                    println("c producerStop=PREPARATION")
                    println("c producerWork=${opened.work}")
                }
            } else {
                runPdhg(model, warm?.result, work, query, consumer)
            }
        } finally {
            setup?.simplex?.close()
        }
        println("c warmRequested=${warmWork > 0L}")
        println("c warmUsable=${warm?.result != null}")
        println("c warmBasisAdopted=${setup?.adopted == true}")
        println("c warmNs=${warm?.nanos ?: 0L}")
        println("c warmWork=${warm?.work ?: 0L}")
        consumer.report()
        val searchStart = Monotonic.markNow()
        runSearch(input, consumer, options.getValue("seed").toLong(), options.getValue("nodes").toLong(), containing)
        println("c searchNs=${searchStart.elapsedNow().inWholeNanoseconds}")
        println("c profileElapsedNs=${started.elapsedNow().inWholeNanoseconds}")
    }

    private fun prepareWarm(model: LpModel, grant: Long, basisWork: Long, stop: ExecutionControl): WarmStart {
        val start = Monotonic.markNow()
        val target = requireNotNull(model.exactState)
        val original = target.model.objective
        val changed = (0 until model.n).firstOrNull { model.costD(it) != 0.0 }
        val costs = List(model.numVars) { if (it == changed) ExactLpNumber.of(0L) else original.cost(it) }
        val edit = LpExactState(target.baseModel.withObjective(original.withCosts(costs)), rows = target.rows)
        val meter = LpProjectionMeter(workLimit = grant, cancellation = stop)
        val previousModel = edit.toWorkingModel(meter) ?: return WarmStart(null, null, meter.work,
            start.elapsedNow().inWholeNanoseconds)
        val solver = RevisedSimplex(previousModel, stop, pricing = LpPricingOptions(basisWorkLimit = basisWork))
        var work = meter.work + solver.takePendingPreparationWork()
        val solved = if (work < grant && !stop()) {
            solver.withFloatAllowance(LpFloatAllowance(grant - work, Int.MAX_VALUE)) { solver.solve() }
        } else null
        work += solver.lastWorkOps + solver.lastMetrics.preparationOps
        if (solved == null) {
            solver.close()
        }
        return WarmStart(solver.takeIf { solved != null }, solved, work, start.elapsedNow().inWholeNanoseconds)
    }

    private fun openSimplex(
        model: LpModel,
        warm: RevisedSimplex?,
        grant: Long,
        stop: ExecutionControl,
    ): SimplexSetup {
        val meter = LpProjectionMeter(workLimit = grant, cancellation = stop)
        var spent = 0L
        if (warm != null) {
            val state = requireNotNull(model.exactState)
            val adopted = state.ownerWorkingModel(meter) != null && warm.adopt(state, stop)
            spent = meter.work + warm.takePendingPreparationWork()
            if (adopted) return SimplexSetup(warm, spent, true)
            warm.close()
        }
        if (stop() || spent >= grant) return SimplexSetup(null, spent, false)
        val simplex = RevisedSimplex(model, stop, pricing = LpPricingOptions(basisWorkLimit = grant))
        return SimplexSetup(simplex, spent + simplex.takePendingPreparationWork(), false)
    }

    private fun runSimplex(
        simplex: RevisedSimplex,
        grant: Long,
        preparation: Long,
        stop: ExecutionControl,
        consumer: BoundConsumer,
    ) {
        val allowance = grant - preparation
        if (allowance <= 0L || stop()) {
            println("c producerStop=PREPARATION")
            println("c producerWork=$preparation")
            return
        }
        var result: FloatLpResult? = null
        simplex.openSolve(LpFloatAllowance(allowance, Int.MAX_VALUE)).use { cursor ->
            for (step in 1..CHECKPOINTS) {
                if (stop()) break
                val target = checkpoint(allowance, step)
                if (target <= cursor.work) continue
                when (val next = cursor.advance(target - cursor.work)) {
                    LpSolveStep.Paused -> consumer.check { simplex.pausedDualProposal(stop) }
                    is LpSolveStep.Completed -> {
                        result = next.value
                        consumer.check { result?.duals }
                        break
                    }
                }
            }
        }
        println("c producerStop=${simplex.lastTermination ?: if (stop()) "CANCELLED" else "WORK"}")
        println("c producerWork=${simplex.currentWork + preparation + simplex.lastMetrics.preparationOps}")
        println("c simplexPivots=${simplex.lastPivots}")
        println("c simplexFactorEntries=${simplex.lastMetrics.factorEntriesBuilt}")
        println("c simplexOptimalCandidate=${result?.optimal == true}")
        println("c simplexWarmStarted=${result?.warmStarted == true}")
        println("c simplexLuMaxFill=${result?.luMaxFill}")
    }

    private fun runPdhg(
        model: LpModel,
        warm: FloatLpResult?,
        grant: Long,
        stop: ExecutionControl,
        consumer: BoundConsumer,
    ) {
        val opening = RestartedPdhg.open(model, stop, grant, warm)
        val producer = opening.producer
        var work = opening.work
        var iterations = 0L
        var restarts = 0L
        var termination = opening.stop
        if (producer != null) {
            if (warm != null) consumer.check { producer.multipliers(stop) }
            for (step in 1..CHECKPOINTS) {
                if (stop()) break
                val target = checkpoint(grant, step)
                if (target <= work) continue
                val progress = producer.advance(stop, target - work, Int.MAX_VALUE)
                work += progress.work
                iterations += progress.iterations
                restarts += progress.restarts
                termination = progress.stop
                if (progress.iterations > 0 || progress.restarts > 0) {
                    consumer.check { producer.multipliers(stop) }
                    consumer.check { producer.multipliers(stop, averaged = true) }
                }
                if (termination == PdhgStop.CANCELLED || termination == PdhgStop.NUMERICAL) break
            }
        }
        println("c producerStop=${if (stop()) PdhgStop.CANCELLED else termination}")
        println("c producerWork=$work")
        println("c pdhgIterations=$iterations")
        println("c pdhgRestarts=$restarts")
    }

    private fun checkpoint(grant: Long, step: Int): Long = grant ushr (CHECKPOINTS - step)

    private fun runSearch(
        input: Input,
        consumer: BoundConsumer,
        seed: Long,
        nodes: Long,
        stop: ExecutionControl,
    ) {
        if (stop()) {
            println("c nativeResult=CancelledBeforeSearch")
            println("s UNKNOWN")
            return
        }
        val floor = finiteObjectiveFloor(input, consumer.bound)
        val consumed = floor?.raised == true && consumer.producerImprovedBaseline
        val consumedNs = consumer.elapsedNs().takeIf { consumed }
        val baked = (floor?.problem ?: input.problem).bake(stop)
        val result = BacktrackSolver(baked).minimize(input.objective,
            BacktrackPresets.satOptimized(randomSeed = seed, cancellation = stop).copy(
                maxInstructions = nodes,
                lpConfig = null,
                lpPlan = LpPlan(),
            ),
        )
        println("c nativeResult=${result::class.simpleName}")
        println("c nativeStrictWorkingModel=${input.slack != null}")
        println("c searchNodes=${result.stats.search.nodes.sum}")
        println("c sourceFloorInstalled=${floor != null}")
        println("c sourceFloorTightened=${floor?.raised == true}")
        val candidate = result.assignment?.let(input.witness)
        println("c witnessRejected=${result.assignment != null && candidate == null}")
        val minimizedObjective = candidate?.objective?.let { if (input.maximize) it.negated() else it }?.let {
            it * BigFraction.ofLong(input.objectiveScale)
        }
        val witnessComparisonNs = consumer.elapsedNs().takeIf { minimizedObjective != null && consumer.bound != null }
        val rootCloses = minimizedObjective != null && consumer.bound?.let { it >= minimizedObjective } == true
        val contradiction = minimizedObjective != null && consumer.bound?.let { it > minimizedObjective } == true
        println("c undercutsCheckedRoot=$contradiction")
        println("c checkedRootCloses=$rootCloses")
        if (candidate != null) {
            println("o ${candidate.objective}")
            println(candidate.values)
        }
        val verdict = when {
            candidate == null && result.assignment != null -> "UNKNOWN"
            result is MinimizeResult.Optimal && input.slack == null -> "OPTIMUM FOUND"
            result is MinimizeResult.Infeasible && input.slack == null -> "UNSATISFIABLE"
            candidate != null -> "SATISFIABLE"
            else -> "UNKNOWN"
        }
        println("s $verdict")
        println("c firstSearchConsumptionNs=$consumedNs")
        println("c firstWitnessComparisonNs=$witnessComparisonNs")
    }

    private const val CHECKPOINTS = 12
}

private data class WarmStart(val simplex: RevisedSimplex?, val result: FloatLpResult?, val work: Long, val nanos: Long)

private data class SimplexSetup(val simplex: RevisedSimplex?, val work: Long, val adopted: Boolean)

private data class SearchFloor(val problem: Problem, val raised: Boolean)

// The root LP is already sealed. Both finite search controls receive the same redundant objective row.
private fun finiteObjectiveFloor(input: Input, checked: BigFraction?): SearchFloor? {
    val objective = input.objective
    val problem = input.problem
    if (input.slack != null || problem.numRealVars != 0 || problem.intBounds.hasOpenSides) return null
    val booleans = objective.boolWeights
    val integers = objective.intCoefficients
    val boolIds = booleans.indices.filter { booleans[it] != 0L }
    val intIds = integers.indices.filter { integers[it] != 0L }
    if (boolIds.isEmpty() == intIds.isEmpty()) return null
    val box = if (intIds.isEmpty()) {
        boolIds.fold(BigFraction.ZERO) { value, id -> value + BigFraction.ofLong(minOf(booleans[id], 0L)) }
    } else {
        intIds.fold(BigFraction.ZERO) { value, id ->
            val coefficient = integers[id]
            val endpoint = if (coefficient > 0L) problem.intBounds.lower(id) else problem.intBounds.upper(id)
            value + BigFraction.ofLong(coefficient) * BigFraction.ofLong(endpoint)
        }
    }
    val offset = BigFraction.ofLong(objective.constant)
    val projected = checked?.minus(offset)?.takeIf { it > box } ?: box
    val lower = projected.ceilInteger()
    val row = if (intIds.isEmpty()) {
        PseudoBoolean(Array(boolIds.size) { bigIntOf(booleans[boolIds[it]]) },
            IntArray(boolIds.size) { Lit.make(boolIds[it], true) }, PbOp.GE, lower)
    } else {
        val ids = intIds.toIntArray()
        if (lower >= bigIntOf(Long.MIN_VALUE) && lower <= bigIntOf(Long.MAX_VALUE)) {
            Linear(LongArray(ids.size) { integers[ids[it]] }, ids, LinearOp.GE, lower.toLongExact())
        } else {
            Linear(ids, Array(ids.size) { bigIntOf(integers[ids[it]]) }, LinearOp.GE, lower)
        }
    }
    val factors = problem.factors + row
    val mask = (problem.impliedFactorMask ?: BooleanArray(problem.numFactors)).copyOf(factors.size)
    mask[mask.lastIndex] = true
    return SearchFloor(problem.withFactors(factors, mask), projected > box)
}

private class BoundConsumer(
    private val model: LpModel,
    private val slack: LpBoundSlack?,
    private val constant: Long,
    private val grant: Long,
    private val stop: ExecutionControl,
    private val start: TimeMark,
) {
    private val entries = (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n]
    private val units = entries.toLong() + model.numVars + model.m
    private val integral = slack == null && model.hasIntegralObjective()
    private val limits = ReconstructionLimits(maxCoordinates = model.numVars, maxEntries = entries + model.m,
        maxAllocation = 256L * 1024L * 1024L)
    private var work = 0L
    private var nanos = 0L
    private var attempts = 0
    private var duplicates = 0
    private var snapshotDeclines = 0
    private var accepted = 0
    private var openDeclines = 0
    private var last: DoubleArray? = null
    private var baselineBound: BigFraction? = null
    private var firstAcceptedNs: Long? = null
    private var firstImprovingNs: Long? = null
    private val trajectory = ArrayList<String>()
    val producerImprovedBaseline: Boolean get() = firstImprovingNs != null
    var bound: BigFraction? = null
        private set

    fun check(baseline: Boolean = false, proposal: () -> DoubleArray?) {
        val scan = 2L * model.m
        if (stop() || work >= grant || scan > grant - work) return
        val before = Monotonic.markNow()
        work += scan
        if (!baseline) attempts++
        val duals = proposal()
        val acceptedBound = when {
            duals == null -> null.also { snapshotDeclines++ }
            last?.contentEquals(duals) == true -> null.also { duplicates++ }
            else -> checked(duals).also { last = duals }
        }
        nanos += before.elapsedNow().inWholeNanoseconds
        if (acceptedBound == null || stop()) return
        val candidate = acceptedBound + BigFraction.ofLong(constant)
        if (baseline) baselineBound = candidate else {
            accepted++
            val elapsed = start.elapsedNow().inWholeNanoseconds
            if (firstAcceptedNs == null) firstAcceptedNs = elapsed
            if (firstImprovingNs == null && (baselineBound?.let { candidate > it } != false)) firstImprovingNs = elapsed
            if (bound?.let { candidate > it } != false) trajectory += "$elapsed@$candidate"
        }
        if (bound?.let { candidate > it } != false) bound = candidate
    }

    private fun checked(duals: DoubleArray): BigFraction? {
        if (slack != null) {
            // A full nominal scan is reserved before the source-tolerance verifier runs.
            val charge = 12L * units
            if (grant - work < charge) return null
            work += charge
            return FloatDeductionCertificate.of(model, duals, slack = slack)?.lowerBound?.let(BigFraction::ofDouble)
        }
        val integer = certifyLpIntegerBoundOnly(model, duals, limits.copy(maxWork = grant - work), stop)
        work += integer.metrics.work
        val exact = integer.bound?.value ?: run {
            if (stop() || work >= grant) return null
            val result = certifyLpBoundOnly(model, duals, limits.copy(maxWork = grant - work), stop)
            work += result.metrics.work
            if (result.bound == null && result.metrics.dualRejection != null) openDeclines++
            result.bound?.value
        } ?: return null
        return if (integral) exact.ceilLong()?.let(BigFraction::ofLong) ?: exact else exact
    }

    fun report() {
        println("c baselineBound=$baselineBound")
        println("c checkedBound=$bound")
        println("c firstCheckedNs=$firstAcceptedNs")
        println("c firstImprovingCheckedNs=$firstImprovingNs")
        println("c checkedTrajectory=${trajectory.joinToString(",")}")
        println("c checkAttempts=$attempts")
        println("c checkDuplicate=$duplicates")
        println("c snapshotDeclines=$snapshotDeclines")
        println("c checkAccepted=$accepted")
        println("c openSideDeclines=$openDeclines")
        println("c checkWork=$work")
        println("c checkNs=$nanos")
        println("c rootElapsedNs=${start.elapsedNow().inWholeNanoseconds}")
    }

    fun elapsedNs(): Long = start.elapsedNow().inWholeNanoseconds
}

private class Input(
    val problem: Problem,
    val objective: LinearObjective,
    val maximize: Boolean = false,
    val objectiveScale: Long = 1L,
    val policy: String = "exact",
    val slack: LpBoundSlack? = null,
    val witness: (Sample) -> Witness?,
)

private data class Witness(val objective: BigFraction, val values: String)

private fun parse(format: String, source: String, mpsPolicy: String): Input = when (format) {
    "OPB" -> {
        val parsed = Opb.parse(source).toProblem()
        val objective = requireNotNull(parsed.objective).toLinearObjective()
        Input(parsed.problem, objective) { sample ->
            val values = buildString {
                append("v")
                repeat(parsed.numDeclaredVars) { append(if (sample.boolValue(it)) " x${it + 1}" else " -x${it + 1}") }
            }
            Witness(objective.evaluateExact(sample), values)
        }
    }
    "XCSP3" -> {
        val parsed = Xcsp3.parse(source)
        val minimized = requireNotNull(parsed.objective).toLinearObjective()
        val maximize = parsed.sense == ObjectiveSense.MAXIMIZE
        Input(parsed.problem, minimized, maximize) { sample ->
            val names = parsed.intVarNames.keys.joinToString(" ")
            val values = parsed.intVarNames.values.joinToString(" ") { sample.exactIntValue(it).toString() }
            val value = minimized.evaluateExact(sample)
            Witness(if (maximize) value.negated() else value,
                "v <instantiation><list>$names</list><values>$values</values></instantiation>")
        }
    }
    "MPS" -> parseMps(source, mpsPolicy)
    else -> error("Unsupported root profile format $format")
}

private fun parseMps(source: String, policy: String): Input {
    val parser = Mps.parse(source)
    require(policy in setOf("exact", "absolute-1e-7"))
    val absolute = if (policy == "exact") SemanticRational.ZERO
    else SemanticRational.of(BIG_ONE, bigIntOf(10_000_000L))
    val magnitude = SemanticRational.of(bigIntOf(10_000_000_000L) * bigIntOf(10_000_000_000L))
    val overrides = SemanticOverrides(feasibilityTolerance = SourceTolerance(absolute),
        optimalityTolerance = OptimalityTolerance(), magnitudes = SourceMagnitudes(magnitude))
    val compiled = parser.toProblem(semanticOverrides = overrides)
    require(compiled.sourceExact) { "MPS working model changed source semantics: ${compiled.sourceDifference}" }
    val original = requireNotNull(parser.toLinearSourceProblem(overrides))
    val objective = requireNotNull(compiled.objective).toLinearObjective()
    val minimized = if (compiled.maximize) objective.negated() else objective
    val tolerance = original.semantics.effective.feasibilityTolerance
    val slack = tolerance?.takeUnless { it.isExact }?.let {
        LpBoundSlack(BigFraction.of(it.absolute.numerator, it.absolute.denominator).toDouble(), 0.0)
    }
    val description = "feasibility=$tolerance,gap=${original.semantics.effective.optimalityTolerance}," +
        "magnitudes=${overrides.magnitudes}"
    return Input(compiled.model, minimized, compiled.maximize, compiled.objectiveScale, description, slack) { sample ->
        val values = compiled.columns.map { column ->
            if (column.real) sample.exactReals?.get(column.id)
                ?: requireNotNull(BigFraction.ofDouble(sample.approximateRealValue(column.id)))
            else BigFraction.of(sample.exactIntValue(column.id), BIG_ONE)
        }
        original.checkMpsWitness(values)?.let { witness ->
            val point = compiled.columns.zip(witness.values).joinToString(" ", prefix = "v ") { (column, value) ->
                "${column.name}=$value"
            }
            Witness(requireNotNull(witness.objective), point)
        }
    }
}

private fun reportShape(model: LpModel, stop: ExecutionControl) {
    val roots = IntArray(model.n + model.m) { it }
    val rows = IntArray(roots.size) { if (it >= model.n) 1 else 0 }
    val view = FloatEvidenceModel(model)
    val stride = PollStride()
    val digest = MessageDigest.getInstance("SHA-256")
    val sink = DataOutputStream(DigestOutputStream(OutputStream.nullOutputStream(), digest))
    var openColumns = 0
    var entries = 0L
    fun root(index: Int): Int {
        var current = index
        while (roots[current] != current) {
            roots[current] = roots[roots[current]]
            current = roots[current]
        }
        return current
    }
    sink.use { output ->
        output.writeInt(model.n)
        output.writeInt(model.m)
        output.writeDouble(model.objConstantD)
        for (row in 0 until model.m) output.writeDouble(model.rhsD(row))
        for (column in 0 until model.numVars) {
            val lower = view.lower(column)
            val upper = view.upper(column)
            output.writeDouble(lower)
            output.writeDouble(upper)
            output.writeDouble(model.costD(column))
            if (column >= model.n) continue
            if (!lower.isFinite() || !upper.isFinite()) openColumns++
            model.forEachInColumnD(column) { row, value ->
                check(!stride.due() || !stop()) { "LP census cancelled" }
                output.writeInt(row)
                output.writeDouble(value)
                if (value != 0.0) {
                    entries++
                    val a = root(column)
                    val b = root(model.n + row)
                    if (a != b) {
                        roots[b] = a
                        rows[a] += rows[b]
                        rows[b] = 0
                    }
                }
            }
            output.writeInt(-1)
        }
    }
    println("c rootColumns=${model.n}")
    println("c rootRows=${model.m}")
    println("c rootNnz=$entries")
    println("c openStructuralColumns=$openColumns")
    println("c largestConnectedRows=${rows.maxOrNull() ?: 0}")
    println("c workingLayoutSha256=${HexFormat.of().formatHex(digest.digest())}")
}

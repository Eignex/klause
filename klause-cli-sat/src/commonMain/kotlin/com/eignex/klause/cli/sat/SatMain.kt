package com.eignex.klause.cli.sat

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.cli.CliHelpSpec
import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.CliMode
import com.eignex.klause.cli.mode.DISCRETE_FORMATS
import com.eignex.klause.cli.mode.DiscreteFormat
import com.eignex.klause.cli.mode.ModeSession
import com.eignex.klause.cli.mode.ParsedDiscrete
import com.eignex.klause.cli.mode.readSource
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.runCli
import com.eignex.klause.cli.runCliMain
import com.eignex.klause.cli.usageError
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.Portfolio
import com.eignex.klause.portfolio.PortfolioBuilder
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.problemProfileOf
import com.eignex.klause.presolve.BakeConfig
import com.eignex.klause.presolve.PresolveClauseEliminator
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.PresolveEmphasis
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.RootBaker
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.bindNumberedObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal val SAT_PROFILE: CliProfile = CliProfile(
    identity = CliIdentity(BuildInfo.ID, BuildInfo.NAME, BuildInfo.VERSION, BuildInfo.versionLine()),
    modes = DISCRETE_FORMATS.map(::SatDiscreteMode),
    help = {
        CliHelpSpec(
            engineHelp = "Engine: cp | ls | portfolio (default: cp)",
            presolveHelp = "Presolve strength: ${PresolveEmphasis.ids()}; append +/-<pass> (${PresolvePass.ids()}) " +
                "(default: ${PresolveEmphasis.DEFAULT.id})",
        )
    },
)

/** Runs the standalone discrete SAT/MaxSAT/PB/XCSP3 CLI without LP or continuous solver dependencies. */
fun main(args: Array<String>) = runCliMain(args, SAT_PROFILE)

internal fun runSatCli(args: Array<String>): Int = runCli(args, SAT_PROFILE)

private class SatDiscreteMode(private val format: DiscreteFormat) : CliMode {
    override val names: List<String> get() = format.names
    override val extensions: List<String> get() = format.extensions
    override fun newSession(): ModeSession = object : ModeSession {
        override fun solve(path: String, context: RunContext, makeOutput: () -> OutputProtocol) {
            val options = context.options
            val parallelism = options.parallel ?: 1
            if (parallelism <= 0) usageError("-p expects a positive integer")
            val engine = options.engine ?: if (parallelism > 1) "portfolio" else "cp"
            if (engine !in setOf("cp", "ls", "portfolio")) {
                usageError("unknown engine `$engine` (expected cp, ls, or portfolio)")
            }
            if (parallelism != 1 && engine != "portfolio") {
                usageError("--parallelism $parallelism requires --engine portfolio")
            }
            val presolve = parsePresolveConfig(options.presolve, engine == "ls")
            val settings = context.config.problemSettings()
            val parsed = context.readSource(path, format.declared) { chars, overrides ->
                format.parse(chars, overrides, settings)
            }
            val loaded = materialize(parsed, settings)
            val output = makeOutput()
            if (loaded == null) {
                output.begin(optimize = false, maximize = false)
                output.onComplete(Verdict.UNSATISFIABLE)
                return
            }
            solveInstance(
                loaded, engine, parallelism, presolve, options.randomSeed ?: 0L,
                context.nodeBudget, context.invocationStop, output,
            )
        }

        override fun output(context: RunContext): OutputProtocol = format.protocol(context.options.enumerate)
        override fun parseWitness(rendered: String): ParsedWitness = format.witness(rendered)
    }
}

private fun parsePresolveConfig(spec: String?, localSearch: Boolean): PresolveConfig = when {
    spec == null -> if (localSearch) PresolveConfig.AUTO.forLocalSearch() else PresolveConfig.AUTO
    else -> try {
        PresolveConfig.parse(spec)
    } catch (e: IllegalStateException) {
        usageError(e.message.orEmpty())
    } catch (_: NoSuchElementException) {
        usageError("invalid presolve spec `$spec`")
    }
}

private class PresolvedDiscrete(
    val problem: BakedProblem,
    val objective: LinearObjective?,
    val mapping: SourceMapping,
    val scope: NumberedBooleanScope?,
) {
    fun lift(sample: Sample): Sample = mapping.reconstructFrom(problem, sample).let { scope?.lift(it) ?: it }
}

private fun presolveDiscrete(problem: Problem, minObj: LinearObjective?, config: PresolveConfig): PresolvedDiscrete? {
    val (boundProblem, boundObj) = if (problem.sourceLayout != null && minObj != null) {
        val bound = requireNotNull(problem.bindNumberedObjective(minObj)) {
            "objective support and private columns exceed the Boolean literal range"
        }
        bound.problem to ((bound.objective as? LinearObjective)?.compactObjective ?: minObj)
    } else problem to minObj
    val scope = boundProblem.sourceLayout?.let { NumberedBooleanScope(it, Assumptions.None) }
    val prepared = Presolver.prepareSource(
        if (scope != null) boundProblem.copy(sourceLayout = null) else boundProblem,
        config, boundObj, finiteLane = true,
    )
    if (prepared.infeasible) return null
    val baked = prepared.problem.bake()
    if (baked.baked is PropagationResult.Unsat) return null
    val bakeConfig = BakeConfig.from(config)
    val currentObjective = prepared.objective ?: boundObj
    val explicit = RootBaker.reseed(baked, bakeConfig)
    val boundedProbing = config.emphasis == PresolveEmphasis.DEFAULT && currentObjective == null &&
        PresolvePass.PROBE_INT_HOLES !in config.overrides && PresolvePass.PROBE_INT_BOUNDS !in config.overrides
    val seeded = if (boundedProbing) RootBaker.reseedBounded(explicit, bakeConfig) else explicit
    if (seeded.baked is PropagationResult.Unsat) return null
    val context = PresolveContext.of(
        currentObjective,
        modelBreaksSymmetry = prepared.problem.hasSymmetryBreaking,
        transformObjective = prepared.transformObjective,
    ).withBakeConfig(bakeConfig).withKeepBinaryComparisons(config.keepsBinaryComparisons(finiteLane = true))
    val presolved = Presolver.runInternal(
        seeded, config, context,
        runBinarySubstitution = config.resolved(PresolvePass.SUBSTITUTE_BINARY_COLUMNS, context),
    )
    if (presolved.infeasible || presolved.problem.baked is PropagationResult.Unsat) return null
    val mapping = prepared.mapping
        .then(SourceMapping(prepared.problem, seeded, TransformationGuarantees.IDENTITY))
        .then(presolved.mapping)
    val targetObjective = (presolved.objective ?: currentObjective)?.let { obj ->
        if (obj.boolWeightValues.size >= presolved.problem.numBoolVars) obj
        else obj.copy(boolWeights = obj.boolWeightValues.copyOf(presolved.problem.numBoolVars))
    }
    return PresolvedDiscrete(presolved.problem, targetObjective, mapping, scope)
}

private fun solveInstance(
    loaded: DiscreteInstance, engine: String, parallelism: Int,
    presolveConfig: PresolveConfig, seed: Long, budget: NodeBudget?, stop: ExecutionControl, output: OutputProtocol,
) {
    val minObj = loaded.objective?.let { if (loaded.maximize) it.negated() else it }
    output.begin(optimize = minObj != null, maximize = loaded.maximize)
    val reduced = presolveDiscrete(loaded.problem, minObj, presolveConfig)
        ?: return output.onComplete(Verdict.UNSATISFIABLE)
    val target = reduced.problem
    val targetObj = reduced.objective
    val lsParams = LocalSearchParams(randomSeed = seed, nodeBudget = budget, cancellation = stop)
    val btParams = BacktrackParams(randomSeed = seed, nodeBudget = budget, cancellation = stop)
    if (targetObj == null) {
        when (val result = when (engine) {
            "ls" -> LocalSearchSolver(target).solve(lsParams)
            "portfolio" -> buildDiscretePortfolio(target, null, parallelism, seed, budget).use { it.solve(stop) }
            else -> BacktrackSolver(target, clauseEliminator = PresolveClauseEliminator).solve(btParams)
        }) {
            is SolveResult.Sat -> {
                output.onSolution(loaded.render(reduced.lift(result.assignment)), null)
                output.onComplete(Verdict.SATISFIABLE)
            }
            is SolveResult.Unsat -> output.onComplete(Verdict.UNSATISFIABLE)
            is SolveResult.Unknown -> output.onComplete(Verdict.UNKNOWN)
        }
    } else {
        when (val result = when (engine) {
            "ls" -> LocalSearchSolver(target).minimize(targetObj, lsParams)
            "portfolio" -> buildDiscretePortfolio(target, targetObj, parallelism, seed, budget).use {
                it.minimize(stop)
            }
            else -> BacktrackSolver(target, clauseEliminator = PresolveClauseEliminator).minimize(targetObj, btParams)
        }) {
            is MinimizeResult.Optimal -> emitOpt(output, loaded, reduced.lift(result.sample), Verdict.OPTIMAL)
            is MinimizeResult.BestFound -> emitOpt(output, loaded, reduced.lift(result.sample), Verdict.BEST_FOUND)
            is MinimizeResult.Infeasible -> output.onComplete(Verdict.UNSATISFIABLE)
            is MinimizeResult.Unbounded -> output.onComplete(Verdict.UNBOUNDED)
            is MinimizeResult.Unknown -> output.onComplete(Verdict.UNKNOWN)
        }
    }
}

private fun emitOpt(output: OutputProtocol, loaded: DiscreteInstance, sample: Sample, verdict: Verdict) {
    output.onExactSolution(loaded.render(sample), loaded.score(sample))
    output.onComplete(verdict)
}

private fun buildDiscretePortfolio(
    target: BakedProblem, objective: LinearObjective?, parallelism: Int, seed: Long, budget: NodeBudget?,
): Portfolio {
    val profile = problemProfileOf(target, optimizing = objective != null)
    val scenario = PortfolioScenario(
        cores = parallelism, arms = maxOf(PortfolioScenario.DEFAULT_ARMS, parallelism + 2),
        kind = if (objective !=
            null) Kind.COP else Kind.CSP, engine = EngineMix.MIXED, seed = seed, nodeBudget = budget,
    )
    val workers = PortfolioBuilder.build(target, scenario, objective, profile = profile)
    return Portfolio.thompson(workers, lanes = parallelism, seed = seed, profile = profile).also {
        it.nodeBudget = budget
        it.exactLinearObjective = objective
    }
}

private class DiscreteInstance(
    val problem: Problem, val objective: LinearObjective?, val maximize: Boolean,
    val score: (Sample) -> BigFraction, val render: (Sample) -> String,
)

private fun materialize(parsed: ParsedDiscrete, settings: ProblemSettings): DiscreteInstance? = when (parsed) {
    is ParsedDiscrete.Deferred -> when (val out = parsed.source.prepare(settings)) {
        is DeferredSourceOutcome.Ready -> {
            val weighted = out.attachment.weightedClauses
            val (problem, objective) = if (weighted != null) materializeWeighted(weighted)
            else (out.attachment.originalSource as Problem) to out.objective
            val eval = out.exactObjectiveValue ?: objective?.let { it::evaluateExact } ?: { BigFraction.ZERO }
            DiscreteInstance(problem, objective, out.sense == ObjectiveSense.MAXIMIZE, eval) {
                parsed.renderBool(it::boolValue)
            }
        }
        is DeferredSourceOutcome.Refuted -> null
        is DeferredSourceOutcome.Declined -> usageError(out.detail ?: "source declined: ${out.reason}")
    }
    is ParsedDiscrete.Xcsp -> {
        val obj = parsed.minimizedObjective?.let { if (parsed.maximize) it.negated() else it }
        DiscreteInstance(parsed.problem, obj, parsed.maximize, { checkNotNull(obj).evaluateExact(it) }) { s ->
            parsed.renderInt { s.intValue(it).toString() }
        }
    }
}

private fun materializeWeighted(source: WeightedClauseSource): Pair<Problem, LinearObjective> {
    val base = source.problem
    val extraVars = source.numSoftClauses
    val weights = LongArray(base.numBoolVars + extraVars)
    val extraFactors = Array(extraVars) { i ->
        val relaxation = base.numBoolVars + i
        weights[relaxation] = source.softWeights[i]
        val clause = source.softLiterals[i]
        Clause(IntArray(clause.size + 1) { k -> if (k < clause.size) clause[k] else Lit.make(relaxation, true) })
    }
    val combined = base.copy(
        numBoolVars = base.numBoolVars + extraVars,
        factors = base.factors + extraFactors,
        sourceLayout = base.sourceLayout,
    )
    return combined to LinearObjectiveSpec(boolWeights = weights, constant = source.fixedCost)
        .toLinearObjective().inBooleanLayout(base.sourceLayout)
}

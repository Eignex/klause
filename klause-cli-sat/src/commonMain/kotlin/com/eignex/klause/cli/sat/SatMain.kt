package com.eignex.klause.cli.sat

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.localsearch.CostShaping
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.meta.alns.Alns
import com.eignex.klause.meta.alns.BacktrackRepair
import com.eignex.klause.meta.coreguided.CoreGuidedSearch
import com.eignex.klause.meta.coreguided.CoreGuidedSolver
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.BacktrackArm
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PoolClauseExchange
import com.eignex.klause.portfolio.Portfolio
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.SharedClausePool
import com.eignex.klause.portfolio.localSearchWorker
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
import com.eignex.klause.propagation.objectiveBoundOverlay
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.UnsoundnessException
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.bindNumberedObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.DeferredSource
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.util.suppressing
import com.eignex.util.concurrent.Mutex
import com.eignex.util.io.CharSource
import com.eignex.util.io.openStandardInput
import com.eignex.util.io.openTextFile
import com.eignex.util.io.useSource
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.process.exitProcess
import com.eignex.util.process.printErrorLine
import kotlin.random.Random

private const val EXIT_OK = 0
private const val EXIT_ERROR = 2
private const val EXIT_UNSOUND = 3
private val COMPRESSION_EXTS = setOf("gz", "xz", "bz2", "zst")

// Caps discrete local-search arms to the top three distinct recipes; extra lanes stay with complete and ALNS arms.
private const val MAX_PORTFOLIO_LS_ARMS = 3

private class SatIoException(message: String, cause: Throwable) : RuntimeException(message, cause)

/** Runs the standalone discrete SAT/MaxSAT/PB/XCSP3 CLI without LP or continuous solver dependencies. */
fun main(args: Array<String>) {
    val code = runSatCli(args)
    if (code != EXIT_OK) exitProcess(code)
}

internal fun runSatCli(args: Array<String>): Int = try {
    execute(args)
    EXIT_OK
} catch (e: FormatException) {
    printErrorLine(e.message.orEmpty())
    EXIT_ERROR
} catch (e: SatIoException) {
    printErrorLine("klause-sat: ${e.message}")
    EXIT_ERROR
} catch (e: UnsoundnessException) {
    printErrorLine("klause-sat: UNSOUND: ${e.message}")
    EXIT_UNSOUND
} catch (e: IllegalArgumentException) {
    printErrorLine("klause-sat: ${e.message}")
    EXIT_ERROR
}

private fun execute(args: Array<String>) {
    if (args.isEmpty() || "-h" in args || "--help" in args) {
        println("${BuildInfo.versionLine()} — standalone discrete CP/SAT/MaxSAT/PB/XCSP3 solver.")
        println(
            "Usage: klause-sat [--format dimacs|wcnf|opb|xcsp3] [-e cp|ls|portfolio] [-p CORES] " +
                "[--presolve SPEC] [-r SEED] [--node-limit N] <file>",
        )
        return
    }
    if (args.singleOrNull() == "--version") {
        println(BuildInfo.versionLine())
        return
    }
    var format: String? = null
    var engine: String? = null
    var parallelism = 1
    var presolveSpec: String? = null
    var seed = 0L
    var nodeLimit: Long? = null
    var path: String? = null
    var i = 0
    while (i < args.size) {
        when (val arg = args[i]) {
            "--format" -> format = requireArg(args, ++i, arg)
            "-e", "--engine" -> engine = requireArg(args, ++i, arg)
            "-p", "--parallelism" -> parallelism = requireArg(args, ++i, arg).toIntOrNull()?.takeIf { it > 0 }
                ?: badArg("$arg expects a positive integer")
            "--presolve" -> presolveSpec = requireArg(args, ++i, arg)
            "-r", "--random-seed" -> seed = requireArg(args, ++i, arg).toLongOrNull()
                ?: badArg("$arg expects an integer")
            "--node-limit" -> nodeLimit = requireArg(args, ++i, arg).toLongOrNull()?.takeIf { it > 0 }
                ?: badArg("--node-limit expects a positive integer")
            else -> {
                if (arg.startsWith('-') && arg != "-") badArg("unknown option `$arg`")
                if (path != null) badArg("unexpected extra argument `$arg`")
                path = arg
            }
        }
        i++
    }
    val input = path ?: badArg("no input file given")
    val selectedEngine = engine ?: if (parallelism > 1) "portfolio" else "cp"
    require(selectedEngine in setOf("cp", "ls", "portfolio")) {
        "unknown engine `$selectedEngine` (expected cp, ls, or portfolio)"
    }
    require(parallelism == 1 || selectedEngine == "portfolio") {
        "--parallelism $parallelism requires --engine portfolio"
    }
    val loaded = loadDiscrete(input, (format ?: detectFormat(input)).lowercase()) ?: return println("s UNSATISFIABLE")
    val presolve = parsePresolveConfig(presolveSpec, selectedEngine == "ls")
    solveInstance(loaded, selectedEngine, parallelism, presolve, seed, nodeLimit?.let(::NodeBudget))
}

private fun parsePresolveConfig(spec: String?, localSearch: Boolean): PresolveConfig = when {
    spec == null -> if (localSearch) PresolveConfig.AUTO.forLocalSearch() else PresolveConfig.AUTO
    else -> try {
        PresolveConfig.parse(spec)
    } catch (e: IllegalStateException) {
        badArg(e.message.orEmpty())
    } catch (_: NoSuchElementException) {
        badArg("invalid presolve spec `$spec`")
    }
}

private fun badArg(message: String): Nothing = throw IllegalArgumentException(message)

private fun requireArg(args: Array<String>, index: Int, flag: String): String =
    args.getOrNull(index) ?: badArg("$flag requires a value")

private class PresolvedDiscrete(
    val problem: BakedProblem,
    val objective: LinearObjective?,
    val mapping: SourceMapping,
    val scope: NumberedBooleanScope?,
) {
    fun lift(sample: Sample): Sample =
        mapping.reconstructFrom(problem, sample).let { scope?.lift(it) ?: it }
}

private fun presolveDiscrete(problem: Problem, minObj: LinearObjective?, config: PresolveConfig): PresolvedDiscrete? {
    val (boundProblem, boundObj) = if (problem.sourceLayout != null && minObj != null) {
        val bound = requireNotNull(problem.bindNumberedObjective(minObj)) {
            "objective support and private columns exceed the Boolean literal range"
        }
        bound.problem to ((bound.objective as? LinearObjective)?.compactObjective ?: minObj)
    } else problem to minObj
    val scope = boundProblem.sourceLayout?.let { NumberedBooleanScope(it, Assumptions.None) }
    val compactProblem = if (scope != null) boundProblem.copy(sourceLayout = null) else boundProblem
    val prepared = Presolver.prepareSource(compactProblem, config, boundObj, finiteLane = true)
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
    val runBinarySub = config.resolved(PresolvePass.SUBSTITUTE_BINARY_COLUMNS, context)
    val presolved = Presolver.runInternal(seeded, config, context, runBinarySubstitution = runBinarySub)
    if (presolved.infeasible || presolved.problem.baked is PropagationResult.Unsat) return null
    val mapping = prepared.mapping
        .then(SourceMapping(prepared.problem, seeded, TransformationGuarantees.IDENTITY))
        .then(presolved.mapping)
    val rawObjective = presolved.objective ?: currentObjective
    val targetObjective = rawObjective?.let { obj ->
        if (obj.boolWeightValues.size >= presolved.problem.numBoolVars) obj
        else obj.copy(boolWeights = obj.boolWeightValues.copyOf(presolved.problem.numBoolVars))
    }
    return PresolvedDiscrete(presolved.problem, targetObjective, mapping, scope)
}

private fun solveInstance(
    loaded: DiscreteInstance, engine: String, parallelism: Int,
    presolveConfig: PresolveConfig, seed: Long, budget: NodeBudget?,
) {
    val minObj = loaded.objective?.let { if (loaded.maximize) it.negated() else it }
    val reduced = presolveDiscrete(loaded.problem, minObj, presolveConfig) ?: return println("s UNSATISFIABLE")
    val target = reduced.problem
    val targetObj = reduced.objective
    val lsParams = LocalSearchParams(randomSeed = seed, nodeBudget = budget)
    val btParams = BacktrackParams(randomSeed = seed, nodeBudget = budget)
    if (targetObj == null) {
        val result = when (engine) {
            "ls" -> LocalSearchSolver(target).solve(lsParams)
            "portfolio" -> buildDiscretePortfolio(target, null, parallelism, seed, budget).use { it.solve() }
            else -> BacktrackSolver(target, clauseEliminator = PresolveClauseEliminator).solve(btParams)
        }
        when (result) {
            is SolveResult.Sat -> println("s SATISFIABLE\n${loaded.render(reduced.lift(result.assignment))}")
            is SolveResult.Unsat -> println("s UNSATISFIABLE")
            is SolveResult.Unknown -> println("s UNKNOWN")
        }
    } else {
        val result = when (engine) {
            "ls" -> LocalSearchSolver(target).minimize(targetObj, lsParams)
            "portfolio" -> buildDiscretePortfolio(target, targetObj, parallelism, seed, budget).use { it.minimize() }
            else -> BacktrackSolver(target, clauseEliminator = PresolveClauseEliminator).minimize(targetObj, btParams)
        }
        when (result) {
            is MinimizeResult.Optimal -> emitOpt(loaded, reduced.lift(result.sample), optimal = true)
            is MinimizeResult.BestFound -> emitOpt(loaded, reduced.lift(result.sample), optimal = false)
            is MinimizeResult.Infeasible -> println("s UNSATISFIABLE")
            is MinimizeResult.Unbounded -> println("s UNBOUNDED")
            is MinimizeResult.Unknown -> println("s UNKNOWN")
        }
    }
}

@Suppress("TooGenericExceptionCaught")
private fun buildDiscretePortfolio(
    target: BakedProblem, objective: LinearObjective?, parallelism: Int, seed: Long, budget: NodeBudget?,
): Portfolio {
    val profile = problemProfileOf(target, optimizing = objective != null)
    val kind = if (objective != null) Kind.COP else Kind.CSP
    val clausePool = SharedClausePool(Mutex(parallelism > 1), booleanOnly = target.numIntVars == 0)
    val solutions = IncumbentExchange.minimizing<Sample>()
    val workers = mutableListOf<PortfolioWorker>()
    fun newBt() = BacktrackSolver(target, clauseEliminator = PresolveClauseEliminator)
    fun lsParams(id: Int, shaped: Boolean) = LocalSearchParams(
        randomSeed = seed + id, costShaping = if (shaped) CostShaping.Linear() else CostShaping.FeasibilityFirst,
        normalizeWeightsByClass = shaped, nodeBudget = budget, pooledIncumbents = solutions,
    )
    fun addBt(label: String, params: BacktrackParams, coreGuided: Boolean = false) {
        val id = workers.size
        val limit = if (coreGuided) target.numBoolVars else Int.MAX_VALUE
        val exchange = PoolClauseExchange(clausePool, id, conditioned = coreGuided, maxExportBoolVars = limit)
        val solver = if (coreGuided) CoreGuidedSolver(target) else newBt()
        workers += PortfolioWorker.of(
            label, id, solver.session(), params.copy(clauseExchange = exchange, nodeBudget = budget), objective,
            withSharedIncumbents = if (coreGuided) null else { p, shared -> p.copy(sharedIncumbents = shared) },
            withBound = { p, bound -> p.copy(objectiveBoundSupplier = bound) },
        ).also {
            it.restartingSearch = true
            if (coreGuided) it.backtrackArm = BacktrackArm.CoreGuided
        }
    }
    try {
        addBt("bt/sat-optimized", BacktrackPresets.satOptimized(randomSeed = seed))
        addBt("bt/conflict-driven", BacktrackPresets.conflictDriven(randomSeed = seed + 1L))
        if (objective != null && CoreGuidedSearch.admits(target, objective) &&
            CoreGuidedSearch.scalarProofs(target, objective)
        ) addBt("bt/core-guided", BacktrackPresets.satOptimized(randomSeed = seed + 2L), coreGuided = true)
        for (arm in LocalSearchCatalog.compatibleArms(
            LocalSearchCatalog.rankedArms(kind, profile), hasRealColumns = false, linearObjective = true,
        ).take(minOf(maxOf(1, parallelism - 1), MAX_PORTFOLIO_LS_ARMS))) {
            val id = workers.size
            val recipe = LocalSearchCatalog.recipe(arm)
            val overlay = if (objective != null && recipe.feasibleDescent == FeasibleDescent.RatchetAsConstraint) {
                objectiveBoundOverlay(target, objective)
            } else null
            val solver = LocalSearchSolver(
                overlay?.first ?: target, recipe.strategy, optimizeStrategy = recipe.optimizeStrategy,
            ).apply { objectiveBound = overlay?.second }
            workers += localSearchWorker("ls/${recipe.label}", id, solver.session(), lsParams(id, true), objective)
        }
        if (objective != null) {
            val id = workers.size
            val alns = Alns(
                inner = LocalSearchSolver(target), repairOperators = BacktrackRepair.Defaults, backtrack = newBt(),
                backtrackParams = BacktrackPresets.conflictDriven(randomSeed = seed + id).copy(nodeBudget = budget),
                pooledIncumbents = solutions, rng = Random(seed + id),
            )
            workers += localSearchWorker("alns/default", id, alns.session(), lsParams(id, shaped = false), objective)
                .also {
                    it.family = ArmFamily.Lns
                    if (parallelism == 1) it.improvementOnly = true
                }
        }
        return Portfolio.thompson(workers, lanes = parallelism, seed = seed, profile = profile).also {
            it.nodeBudget = budget
            it.exactLinearObjective = objective
        }
    } catch (failure: Throwable) {
        for (worker in workers.asReversed()) failure.suppressing { worker.close() }
        throw failure
    }
}

private fun emitOpt(loaded: DiscreteInstance, sample: Sample, optimal: Boolean) {
    val score = loaded.score(sample)
    println("o ${if (score.den == BIG_ONE) score.num else score}")
    println(if (optimal) "s OPTIMUM FOUND" else "s SATISFIABLE")
    println(loaded.render(sample))
}

private class DiscreteInstance(
    val problem: Problem,
    val objective: LinearObjective?,
    val maximize: Boolean,
    val score: (Sample) -> BigFraction,
    val render: (Sample) -> String,
)

// Platform file I/O raises JVM IOException or Native runtime exceptions across targets.
@Suppress("TooGenericExceptionCaught")
private fun loadDiscrete(path: String, format: String): DiscreteInstance? {
    val settings = KlauseConfig.DEFAULT.problemSettings()
    return try {
        val source = if (path == "-") openStandardInput() else openTextFile(path)
        source.useSource { chars -> parseDiscrete(chars, format, settings) }
    } catch (e: Exception) {
        if (e is FormatException || e is IllegalArgumentException || e is UnsoundnessException) throw e
        val label = if (path == "-") "standard input" else "`$path`"
        throw SatIoException("cannot read $label: ${e.message.orEmpty()}", e)
    }
}

private fun parseDiscrete(
    chars: CharSource,
    format: String,
    settings: ProblemSettings,
): DiscreteInstance? = when (format) {
    "dimacs", "cnf", "sat" -> lower(Dimacs.parse(chars), settings) { d, s ->
        buildString {
            append("v")
            for (v in 0 until d.numBoolVars) append(" ${if (s.boolValue(v)) v + 1 else -(v + 1)}")
            append(" 0")
        }
    }
    "wcnf", "maxsat" -> lower(Dimacs.parseWcnf(chars), settings) { d, s ->
        buildString {
            append("v ")
            for (v in 0 until d.numOriginalBoolVars) append(if (s.boolValue(v)) '1' else '0')
        }
    }
    "opb", "pb", "wbo" -> lower(Opb.parse(chars), settings) { d, s ->
        buildString {
            append("v")
            for (v in 0 until d.numDeclaredVars) append(if (s.boolValue(v)) " x${v + 1}" else " -x${v + 1}")
        }
    }
    "xcsp3", "xcsp" -> Xcsp3.parse(chars, settings).let { p ->
        val maximize = p.sense == ObjectiveSense.MAXIMIZE
        // Xcsp3Problem.objective is already stored in minimization direction.
        val obj = p.objective?.toLinearObjective()?.let { if (maximize) it.negated() else it }
        val list = p.intVarNames.keys.joinToString(" ")
        DiscreteInstance(
            p.problem, obj, maximize,
            score = { s -> checkNotNull(obj).evaluateExact(s) },
        ) { s ->
            val vals = p.intVarNames.values.joinToString(" ") { s.intValue(it).toString() }
            "v <instantiation> <list> $list </list> <values> $vals </values> </instantiation>"
        }
    }
    else -> badArg("unknown format `$format`")
}

private fun <S : DeferredSource> lower(
    doc: S,
    settings: ProblemSettings,
    render: (S, Sample) -> String,
): DiscreteInstance? = when (val out = doc.prepare(settings)) {
    is DeferredSourceOutcome.Ready -> {
        val weighted = out.attachment.weightedClauses
        val (problem, objective) = if (weighted != null) {
            materializeWeighted(weighted)
        } else {
            (out.attachment.originalSource as Problem) to out.objective
        }
        val eval = out.exactObjectiveValue ?: objective?.let { it::evaluateExact } ?: { BigFraction.ZERO }
        DiscreteInstance(problem, objective, out.sense == ObjectiveSense.MAXIMIZE, eval) { render(doc, it) }
    }
    is DeferredSourceOutcome.Refuted -> null
    is DeferredSourceOutcome.Declined -> badArg(out.detail ?: "source declined: ${out.reason}")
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
    val objective = LinearObjectiveSpec(boolWeights = weights, constant = source.fixedCost)
        .toLinearObjective()
        .inBooleanLayout(base.sourceLayout)
    return combined to objective
}

private fun detectFormat(path: String): String {
    val name = path.substringAfterLast('/').substringAfterLast('\\')
    val raw = name.substringAfterLast('.', "").lowercase()
    val ext = if (raw in COMPRESSION_EXTS) {
        name.substringBeforeLast('.').substringAfterLast('.', "").lowercase()
    } else {
        raw
    }
    return when (ext) {
        "cnf" -> "dimacs"
        "wcnf" -> "wcnf"
        "opb", "wbo" -> "opb"
        "xml", "xcsp", "xcsp3" -> "xcsp3"
        else -> badArg("unrecognized extension `.$ext`; pass --format")
    }
}

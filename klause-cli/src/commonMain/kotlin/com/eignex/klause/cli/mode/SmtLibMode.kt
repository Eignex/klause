package com.eignex.klause.cli.mode

import com.eignex.klause.cli.BuildInfo
import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.fileName
import com.eignex.klause.cli.nowMillis
import com.eignex.klause.cli.openInputText
import com.eignex.klause.cli.output.BufferedArithmeticOutput
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.arithmeticObjectiveText
import com.eignex.klause.cli.output.sourceQualified
import com.eignex.klause.formats.smtlib.SExprReader
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.formats.smtlib.SmtLibProblem
import com.eignex.klause.formats.smtlib.SmtLibSession
import com.eignex.klause.formats.smtlib.SmtSessionModel
import com.eignex.klause.formats.smtlib.SmtSessionSnapshot
import com.eignex.klause.formats.smtlib.reconstructSessionModel
import com.eignex.klause.formats.smtlib.smtLibSemantics
import com.eignex.klause.formats.smtlib.smtRealTerm
import com.eignex.klause.formats.smtlib.smtRealValue
import com.eignex.klause.formats.smtlib.smtSymbolicTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.result.LinearOptimizationResult
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.coroutines.cancellation.CancellationException
import kotlin.time.TimeSource

internal object SmtLibMode : CliMode {
    override val names = listOf("smtlib", "smt", "smt2")
    override val extensions = listOf("smt2", "smt")
    override val commentPrefix: String = ";"
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        private var latestSourceObjective: BigFraction? = null
        private var latestInterpretation: SmtSessionModel? = null

        override fun runCommands(path: String, context: RunContext): Boolean {
            val source = openInputText(path)
            val stop = context.invocationStop.withBoundedPolling()
            lateinit var session: SmtLibSession
            var initialized = false
            try {
                session = SmtLibSession.forSnapshots(
                    solve = { snapshot ->
                        val queryContext = sessionQueryContext(context, session)
                        val started = nowMillis()
                        val solvable = loadSource(path, queryContext, snapshot, session.reproducibleResourceLimit)
                        queryContext.loadElapsedMs = nowMillis() - started
                        val observations = ArrayList<String>()
                        val captured = SmtSessionOutput(
                            interpretation = { latestInterpretation },
                            comment = observations::add,
                            objective = { latestSourceObjective },
                            emitStatistics = context.statistics,
                        )
                        SolveCore.solve(
                            solvable,
                            queryContext,
                            captured.sourceQualified(queryContext.sourceSemantics, ";", observations::add),
                        )
                        captured.result().copy(observations = observations)
                    },
                    respond = ::println,
                    cancellation = stop,
                    diagnostic = context.diagnostic,
                    openAppend = ::openSmtSessionAppend,
                    version = BuildInfo.VERSION,
                )
                initialized = true
                context.withDiagnostic(session::diagnose) {
                    session.execute(SExprReader(source))
                }
            } catch (_: CancellationException) {
                if (initialized) session.interrupt(
                    if (context.options.timeLimitMs != null && stop()) "wall timeout" else "session interrupted",
                )
            } finally {
                if (initialized) session.close()
                source.close()
            }
            return true
        }

        override fun load(path: String, context: RunContext): Solvable = loadSource(path, context, null, 0L)

        private fun loadSource(
            path: String,
            context: RunContext,
            snapshot: SmtSessionSnapshot?,
            reproducibleLimit: Long,
        ): Solvable {
            val config = context.config
            val overrides = context.sourceOverrides(smtLibSemantics)
            latestSourceObjective = null
            latestInterpretation = null
            val parseStart = TimeSource.Monotonic.markNow()
            val document = snapshot?.parse(overrides) ?: SmtLib.parse(
                { openInputText(path) },
                semanticOverrides = overrides,
            )
            val parseElapsedMs = parseStart.elapsedNow().inWholeMilliseconds
            val stop = context.invocationStop.withBoundedPolling()
            val preparationStop = if (reproducibleLimit > 0L) {
                ExecutionControl { (context.presolveBudget?.remaining() ?: 1L) <= 0L }
            } else null
            var prepared: SmtLibProblem? = null
            val solvable = attachedSourceSolvable(
                SourceAttachment(document, config.problemSettings()),
                context,
                { assignment ->
                    checkNotNull(prepared).reconstructSessionModel(assignment, stop)
                        .also { latestInterpretation = it }.render()
                },
                parseElapsedMs,
                renderFinite = { sample ->
                    val problem = checkNotNull(prepared)
                    latestSourceObjective = problem.objective?.toLinearObjective()?.evaluateExact(sample)
                    problem.reconstructSessionModel(sample, stop).also { latestInterpretation = it }.render()
                },
                preparationStop = preparationStop,
                onPrepared = { invocation ->
                    val problem = invocation.deferredMetadata as? SmtLibProblem
                    prepared = problem
                    cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
                        if (problem != null) {
                            "parsed ${fileName(path)}: bool=${problem.boolVarNames.size} " +
                                "int=${problem.intVarNames.size} real=${problem.realVarNames.size}"
                        } else {
                            "parsed ${fileName(path)}"
                        }
                    }
                },
            )
            return solvable
        }

        override fun output(context: RunContext): OutputProtocol = SmtLibOutput { latestSourceObjective }

        private fun sessionQueryContext(base: RunContext, session: SmtLibSession): RunContext {
            val seed = session.randomSeed ?: base.options.randomSeed
            val verbose = session.verbosity?.let { it > 0L } ?: base.options.verbose
            val limit = session.reproducibleResourceLimit
            val engineParams = if (limit > 0L) {
                base.options.engineParams.filterNot { entry ->
                    entry.substringBefore('=') in REPRODUCIBLE_LIMIT_PARAMS
                } + listOf(
                    "node-limit=$limit",
                    "presolve-work-limit=$limit",
                    "reproducible=true",
                )
            } else {
                base.options.engineParams
            }
            val queryOptions = base.options.copy(
                randomSeed = seed,
                verbose = verbose,
                statistics = true,
                reproducible = base.options.reproducible || limit > 0L,
                parallel = if (limit > 0L) 1 else base.options.parallel,
                engineParams = engineParams,
            )
            return RunContext(
                options = queryOptions,
                config = base.config,
                deadlineAtMs = base.deadlineAtMs,
                deadline = base.invocationDeadline,
                diagnostic = base.diagnostic,
                commentPrefix = base.commentPrefix,
                debugEnabledByEnv = base.debugStats != null,
                nodeBudgetOverride = if (limit > 0L) null else base.nodeBudget,
            )
        }
    }

    private val REPRODUCIBLE_LIMIT_PARAMS = setOf(
        "node-limit",
        "presolve-work-limit",
        "reproducible",
    )
}

// Real values are the sample's certified exact reals.
internal fun renderModel(ints: Map<String, Int>, bools: Map<String, Int>, reals: Map<String, Int>, s: Sample): String =
    buildString {
        append("(\n")
        for ((name, id) in ints) append("  (define-fun $name () Int ${smtInteger(s.intValue(id).toString())})\n")
        for ((name, id) in bools) append("  (define-fun $name () Bool ${s.boolValue(id)})\n")
        for ((name, id) in reals) {
            append("  (define-fun $name () Real ${s.smtRealValue(id)})\n")
        }
        append(")")
    }

internal fun renderOpenTheoryModel(
    ints: Map<String, Int>,
    bools: Map<String, Int>,
    reals: Map<String, Int>,
    assignment: OpenTheoryAssignment,
): String = buildString {
    append("(\n")
    for ((name, id) in ints) append("  (define-fun $name () Int ${smtInteger(assignment.intValue(id))})\n")
    for ((name, id) in bools) append("  (define-fun $name () Bool ${assignment.boolValue(id)})\n")
    for ((name, id) in reals) {
        val value = assignment.smtRealValue(id)
        append("  (define-fun $name () Real $value)\n")
    }
    append(")")
}

internal fun smtInteger(value: String): String = if (value.startsWith('-')) "(- ${value.drop(1)})" else value

internal fun smtReal(value: String): String = smtRealTerm(value)

internal class SmtLibOutput(private val sourceObjective: () -> BigFraction? = { null }) : BufferedArithmeticOutput() {
    override fun formatObjective(objective: Long): String =
        sourceObjective()?.toString() ?: super.formatObjective(objective)

    override fun formatExactObjective(objective: BigFraction): String =
        sourceObjective()?.toString() ?: super.formatExactObjective(objective)

    override fun formatContinuousObjective(objective: Double): String =
        sourceObjective()?.toString() ?: super.formatContinuousObjective(objective)

    private var optimize = false
    private var quadraticResult: QuadraticOptimizationResult? = null
    private var linearResult: LinearOptimizationResult? = null

    override val commentPrefix: String = ";"
    override val streamObjective: Boolean = true
    override val streamFiniteWitness: Boolean = true
    override val objectivePrefix: String = "; objective="

    override fun begin(optimize: Boolean, maximize: Boolean) {
        this.optimize = optimize
        quadraticResult = null
        linearResult = null
    }

    override fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
        quadraticResult = result
        if (rendered != null) {
            best = rendered
            (result as? QuadraticOptimizationResult.WithIncumbent)?.let {
                println("; objective=${smtAlgebraicValue(it.incumbent.value)}")
            }
        }
        val bound = when (result) {
            is QuadraticOptimizationResult.Optimal -> result.bound
            is QuadraticOptimizationResult.UnattainedLimit -> result.bound
            is QuadraticOptimizationResult.BestFound -> result.bound
            is QuadraticOptimizationResult.Unknown -> result.bound
            else -> null
        }
        bound?.let {
            val direction = if (result.sense == ObjectiveSense.MINIMIZE) "lower" else "upper"
            println("; objectiveBoundDirection=$direction")
            println("; objectiveBound=${smtAlgebraicValue(it.value)}")
            println("; objectiveBoundStrict=${it.strict}")
        }
    }

    override fun onLinearResult(result: LinearOptimizationResult) {
        linearResult = result
        val bound = when (val claim = result.terminal?.claim) {
            is SourceClaim.Optimal -> SourceClaim.Bound(claim.value)
            is SourceClaim.Limit -> SourceClaim.Bound(claim.value, strict = true)
            else -> result.bound?.claim as? SourceClaim.Bound
        } ?: return
        val direction = if (result.scope.objective?.sense == ObjectiveSense.MINIMIZE) "lower" else "upper"
        println("; objectiveBoundDirection=$direction")
        println("; objectiveBound=${formatArithmeticObjective(bound.value)}")
        println("; objectiveBoundStrict=${bound.strict}")
    }

    override fun arithmeticWitnessPreamble(): List<String> = listOf("sat")

    override fun formatArithmeticObjective(objective: SourceValue): String = when (objective) {
        is SourceValue.Algebraic -> smtAlgebraicValue(objective.value)
        is SourceValue.Symbolic -> smtSymbolicTerm(objective.value)
        else -> arithmeticObjectiveText(objective)
    }

    override fun completionMetadata(verdict: Verdict): List<String> {
        if (!optimize) return emptyList()
        val status = if (linearResult?.terminal?.claim is SourceClaim.Limit) {
            if (linearResult?.scope?.objective?.sense == ObjectiveSense.MINIMIZE) {
                "unattained-infimum"
            } else {
                "unattained-supremum"
            }
        } else {
            when (val result = quadraticResult) {
                is QuadraticOptimizationResult.UnattainedLimit -> if (result.sense == ObjectiveSense.MINIMIZE) {
                    "unattained-infimum"
                } else {
                    "unattained-supremum"
                }

                else -> verdict.name.lowercase().replace('_', '-')
            }
        }
        return listOf("optimizationStatus=$status")
    }

    override fun statusLine(verdict: Verdict): String = when (verdict) {
        Verdict.SATISFIABLE, Verdict.OPTIMAL, Verdict.BEST_FOUND, Verdict.UNBOUNDED -> "sat"
        Verdict.UNSATISFIABLE -> "unsat"
        Verdict.UNKNOWN -> "unknown"
    }

    // SMT-LIB comments carry only headline search and exact-theory counters.
    override fun keepStat(key: String): Boolean = key in SMT_SEARCH_KEYS || key.startsWith("smt")

    private companion object {
        private val SMT_SEARCH_KEYS = setOf(
            "lsMoves", "lsCompletions", "lsCompletionsRefuted", "lsCompletionsUndecided",
            "lsCompletionsPrecheckRefuted", "lsCompletionsProviderRefuted", "lsCompletionsPostcheckRefuted",
            "nodes", "failures", "propagations", "learned", "learnedMeanSize", "learnedMeanLbd", "relearned",
            "openBoolDecisions", "openIntDecisions", "openTheoryDecisions", "openTheoryChecks",
            "openWork", "openLearned", "openRelearned",
            "openRestarts", "openReductions", "openDropped", "openRetained", "openPeakRetained",
            "openLearnedWatchVisits",
            "openAssertingConflicts", "openNonAssertingConflicts", "openReductionNs",
            "openHintDraws", "openHintProduced", "openHintVars", "openHintSteered", "openHintMoves",
            "openHintNoProvider",
            "openHintIndexAdmitted",
            "openHintIndexSourceLimit",
            "openHintIndexStorageLimit",
            "openHintIndexVisitLimit",
            "openHintIndexInvalidPrimitive",
            "openHintIndexStopped",
            "openHintIndexAborted",
            "openHintCallerConsulted",
            "openHintCallerSelected",
            "openHintComponentConsulted",
            "openHintComponentSelected",
            "openHintPrimitiveSelected",
            "openHintGateSelected",
            "openHintClauseIndexAdmitted",
            "openHintClauseIndexDeclined",
            "openHintClauseConsulted",
            "openHintClauseSelected",
            "openHintClauseDeclined",
            "openHintEarlyPointUnavailable",
            "openHintForwardUncovered",
            "openHintPrimitiveProviderNone",
            "openHintSourceBooleansMax",
            "openHintSourceClausesMax",
            "openHintSourcePrimitiveEntriesMax",
            "openHintRawClausesMax",
            "openHintRawLiteralsMax",
            "openHintRawIncidencesMax",
            "openHintRawVariablesMax",
            "openHintRawLedgerDebits",
            "nraDyadicAttempts", "nraDyadicBases", "nraCoupledWorkDeclines", "nraDyadicPreExtractionDeclines",
        )
    }
}

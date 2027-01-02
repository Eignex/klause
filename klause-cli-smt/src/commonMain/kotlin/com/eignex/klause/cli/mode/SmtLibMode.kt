package com.eignex.klause.cli.mode
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.config.effectiveNodeBudget
import com.eignex.klause.cli.config.presolveBudget
import com.eignex.klause.cli.config.resolvedEngine
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.SolverModeSession
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.fileName
import com.eignex.klause.cli.nowMillis
import com.eignex.klause.cli.openInputText
import com.eignex.klause.formats.smtlib.SExpr
import com.eignex.klause.formats.smtlib.SExprReader
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.formats.smtlib.SmtLibProblem
import com.eignex.klause.formats.smtlib.SmtLibSession
import com.eignex.klause.formats.smtlib.SmtSessionModel
import com.eignex.klause.formats.smtlib.SmtSessionResult
import com.eignex.klause.formats.smtlib.SmtSessionSnapshot
import com.eignex.klause.formats.smtlib.UnsupportedSmtException
import com.eignex.klause.formats.smtlib.reconstructSessionModel
import com.eignex.klause.formats.smtlib.smtLibSemantics
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.io.CharSource
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import com.eignex.util.process.flushStandardOutput
import kotlin.coroutines.cancellation.CancellationException

@InternalKlauseApi
object SmtLibMode : CliMode {
    override val names = listOf("smtlib", "smt", "smt2")
    override val extensions = listOf("smt2", "smt")
    override val commentPrefix: String = ";"
    override val supportsStructuredOutput: Boolean = false
    override fun newSession(): SolverModeSession = Session()

    private class Session : SolverModeSession {
        private var latestSourceObjective: BigFraction? = null
        private var latestInterpretation: SmtSessionModel? = null

        // Set for a script of commands; a source loaded on its own has no checks.
        private var checkTimes: SmtCheckTimes? = null

        override fun runCommands(path: String, context: RunContext): Boolean {
            val checks = SmtCheckTimes(context.clock, comments = context.statistics).also { checkTimes = it }
            var source: CharSource? = openInputText(path)
            val stop = context.invocationStop.withBoundedPolling()
            var session: SmtLibSession? = null
            try {
                val reader = SExprReader(checkNotNull(source))
                val prescan = if (shouldPrescanSession(path, context)) {
                    prescanSession(reader, stop)
                } else {
                    null
                }
                val active = createSession(path, context, usesPersistentSession(context, prescan), stop, checks)
                session = active
                context.withDiagnostic(active::diagnose) {
                    executeWithPrescan(active, reader, prescan) {
                        source?.close()
                        source = null
                        openInputText(path).also { source = it }
                    }
                }
            } catch (_: CancellationException) {
                val reason = if (context.options.timeLimitMs != null && stop()) {
                    "wall timeout"
                } else {
                    "session interrupted"
                }
                val active = session ?: createSession(path, context, persistent = false, stop, checks)
                session = active
                active.interrupt(reason)
            } finally {
                session?.close()
                source?.close()
            }
            return true
        }

        private fun respondLine(line: String) {
            println(line)
            flushStandardOutput()
        }

        private fun solveSnapshot(
            path: String,
            context: RunContext,
            session: SmtLibSession,
            snapshot: SmtSessionSnapshot,
        ): SmtSessionResult {
            val queryContext = sessionQueryContext(context, session, snapshot)
            val started = nowMillis()
            val solvable = loadSource(path, queryContext, snapshot, session.reproducibleResourceLimit)
            queryContext.loadElapsedMs = nowMillis() - started
            val captured = output(context)
            SolveCore.solve(solvable, queryContext, captured.qualified(queryContext.sourceSemantics))
            return captured.result()
        }

        private fun createSession(
            path: String,
            context: RunContext,
            persistent: Boolean,
            stop: ExecutionControl,
            checks: SmtCheckTimes,
        ): SmtLibSession {
            lateinit var session: SmtLibSession
            session = SmtLibSession.forSnapshots(
                solve = { snapshot -> solveSnapshot(path, context, session, snapshot) },
                respond = ::respondLine,
                cancellation = stop,
                diagnostic = context.diagnostic,
                openAppend = ::openSmtSessionAppend,
                version = context.identity.version,
                checks = checks,
                persistent = persistent,
                enumerates = context.options.allSolutions,
            )
            return session
        }

        private fun executeWithPrescan(
            session: SmtLibSession,
            reader: SExprReader,
            prescan: SmtScriptPrescan?,
            reopen: () -> CharSource,
        ) {
            when {
                prescan == null -> session.execute(reader)
                // Reopen on syntax errors so channel redirection and partial output match streaming.
                prescan.parseError -> session.execute(SExprReader(reopen()))
                else -> {
                    for (command in prescan.buffered) if (!session.execute(command)) return
                    if (!prescan.reachedEnd) session.execute(reader)
                }
            }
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
            val document = snapshot?.parse(overrides) ?: SmtLib.parse(
                { openInputText(path) },
                semanticOverrides = overrides,
            )
            context.clock.sourceRead()
            checkTimes?.sourceRead()
            val stop = context.invocationStop.withBoundedPolling()
            val preparationStop = if (reproducibleLimit > 0L) {
                ExecutionControl { context.presolveBudget.remaining() <= 0L }
            } else null
            var prepared: SmtLibProblem? = null
            val solvable = attachedSourceSolvable(
                SourceAttachment(document, config.problemSettings()),
                context,
                { assignment ->
                    latestInterpretation = checkNotNull(prepared).reconstructSessionModel(assignment, stop)
                    ""
                },
                renderFinite = { sample ->
                    val problem = checkNotNull(prepared)
                    latestSourceObjective = problem.objective?.toLinearObjective()?.evaluateExact(sample)
                    latestInterpretation = problem.reconstructSessionModel(sample, stop)
                    ""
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

        override fun output(context: RunContext): SmtSessionOutput =
            SmtSessionOutput({ latestInterpretation }, { latestSourceObjective }, context.statistics)

        private fun sessionQueryContext(
            base: RunContext,
            session: SmtLibSession,
            snapshot: SmtSessionSnapshot? = null,
        ): RunContext {
            val seed = session.randomSeed ?: base.options.randomSeed
            val verbose = session.verbosity?.let { it > 0L } ?: base.options.verbose
            val limit = session.reproducibleResourceLimit
            val engineParams = if (limit > 0L) {
                base.options.engineParams.filterNot { entry ->
                    entry.substringBefore('=') in REPRODUCIBLE_LIMIT_PARAMS
                } + listOf(
                    "${ExecutionOption.nodeLimit.id}=$limit",
                    "${ExecutionOption.presolveWorkLimit.id}=$limit",
                    "${ExecutionOption.reproducible.id}=true",
                )
            } else {
                // The containing allowance already carries the caller's limit.
                base.options.engineParams.filterNot { it.substringBefore('=') == ExecutionOption.nodeLimit.id }
            }
            val nodeBudget = if (limit > 0L) null else base.effectiveNodeBudget.let { snapshot?.nodeBudget(it) ?: it }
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
                deadline = base.invocationDeadline,
                diagnostic = base.diagnostic,
                commentPrefix = base.commentPrefix,
                debugEnabledByEnv = base.debugStats != null,
                nodeBudgetOverride = nodeBudget,
            )
        }
    }

    private val REPRODUCIBLE_LIMIT_PARAMS = setOf(
        ExecutionOption.nodeLimit.id,
        ExecutionOption.presolveWorkLimit.id,
        ExecutionOption.reproducible.id,
    )
}

@InternalKlauseApi
data class SmtScriptPrescan(
    val persistent: Boolean,
    val buffered: List<SExpr>,
    val parseError: Boolean = false,
) {
    val reachedEnd: Boolean get() = !persistent && !parseError
}

internal fun canUseIncrementalSession(context: RunContext): Boolean {
    val opts = context.options
    val parallel = (opts.parallel ?: 1) > 1
    // A session reads every declaration with the meaning of the format.
    val reinterpreted = opts.semanticOverrides != SemanticOverrides() || opts.sourceOptions != SourceOptions()
    val disallowed = reinterpreted ||
        opts.numerical ||
        opts.presolve != null ||
        opts.tuningOverrides.isNotEmpty() ||
        (parallel && (context.resolvedEngine() == FiniteEngine.FIXED || context.reproducible))
    return !disallowed && opts.engineParams.all { entry ->
        val key = entry.substringBefore('=')
        val value = entry.substringAfter('=', "")
        when (key) {
            ExecutionOption.nodeLimit.id -> value.toLongOrNull()?.let { it >= 0L } == true
            ExecutionOption.portfolioProgress.id, ExecutionOption.sourceArm.id -> value == "true" || value == "false"
            else -> false
        }
    }
}

// A script without a prescan may still ask anything, so its session persists.
@InternalKlauseApi
fun usesPersistentSession(context: RunContext, prescan: SmtScriptPrescan?): Boolean =
    canUseIncrementalSession(context) && (prescan == null || prescan.persistent)

// Stdin cannot be pre-scanned without blocking interactive or piped multi-query sessions.
internal fun shouldPrescanSession(path: String, context: RunContext): Boolean =
    path != "-" && canUseIncrementalSession(context)

private val INCREMENTAL_COMMANDS = setOf("push", "pop", "reset", "reset-assertions")
private val START_MODE_ENDING_COMMANDS = setOf(
    "check-sat", "check-sat-assuming", "set-logic", "declare-sort", "declare-sort-parameter", "define-sort",
    "declare-const", "define-const", "declare-fun", "define-fun",
    "define-fun-rec", "define-funs-rec", "declare-datatype", "declare-datatypes",
    "assert", "minimize", "maximize",
)

@InternalKlauseApi
fun prescanSession(
    reader: SExprReader,
    cancellation: ExecutionControl = ExecutionControl.Never,
): SmtScriptPrescan {
    val buffered = ArrayList<SExpr>()
    var started = false
    var checked = false
    var unsatCores = false
    var unsatAssumptions = false
    var resourceLimit = 0L
    while (true) {
        if (cancellation.stoppedAfter()) throw CancellationException("SMT session interrupted")
        val expr = try {
            reader.readCommandOrNull()
        } catch (_: UnsupportedSmtException) {
            return SmtScriptPrescan(persistent = true, buffered, parseError = true)
        } ?: return SmtScriptPrescan(persistent = false, buffered)
        buffered.add(expr)
        val items = (expr as? SExpr.SList)?.items ?: continue
        val head = (items.firstOrNull() as? SExpr.Atom)?.text ?: continue
        when {
            head in INCREMENTAL_COMMANDS -> return SmtScriptPrescan(persistent = true, buffered)
            head == "exit" && items.size == 1 -> return SmtScriptPrescan(persistent = false, buffered)
            head == "set-option" && items.size == 3 -> {
                val key = (items[1] as? SExpr.Atom)?.text
                val value = (items[2] as? SExpr.Atom)?.text
                when (key) {
                    ":produce-unsat-cores", ":produce-unsat-assumptions" -> when {
                        value == "true" && started -> return SmtScriptPrescan(persistent = true, buffered)
                        value == "true" || (value == "false" && !started) -> {
                            if (key == ":produce-unsat-cores") unsatCores = value == "true"
                            else unsatAssumptions = value == "true"
                        }
                    }
                    ":reproducible-resource-limit" -> parseNonNegativeSmtLong(value)?.let { resourceLimit = it }
                }
            }
            head in START_MODE_ENDING_COMMANDS -> {
                started = true
                if (unsatCores || unsatAssumptions) return SmtScriptPrescan(persistent = true, buffered)
                if (head == "check-sat" || head == "check-sat-assuming") {
                    if (checked || resourceLimit > 0L) return SmtScriptPrescan(persistent = true, buffered)
                    checked = true
                }
            }
        }
    }
}

private fun parseNonNegativeSmtLong(text: String?): Long? = text?.takeIf {
    it.isNotEmpty() && (it.length == 1 || it[0] != '0') && it.all { ch -> ch in '0'..'9' }
}?.toLongOrNull()

package com.eignex.klause.cli.mode

import com.eignex.klause.backtrack.NodeBudget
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
import com.eignex.klause.cli.output.sourceQualified
import com.eignex.klause.cli.stats.nodeBudgetStatPairs
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.smtlib.SExpr
import com.eignex.klause.formats.smtlib.SExprReader
import com.eignex.klause.formats.smtlib.SmtCheckObserver
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.formats.smtlib.SmtLibProblem
import com.eignex.klause.formats.smtlib.SmtLibSession
import com.eignex.klause.formats.smtlib.SmtSessionModel
import com.eignex.klause.formats.smtlib.SmtSessionResult
import com.eignex.klause.formats.smtlib.SmtSessionSnapshot
import com.eignex.klause.formats.smtlib.UnsupportedSmtException
import com.eignex.klause.formats.smtlib.reconstructSessionModel
import com.eignex.klause.formats.smtlib.smtLibSemantics
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.theory.smt.SmtIncrementalQueryControls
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

internal object SmtLibMode : CliMode {
    override val names = listOf("smtlib", "smt", "smt2")
    override val extensions = listOf("smt2", "smt")
    override val commentPrefix: String = ";"
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        private var latestSourceObjective: BigFraction? = null
        private var latestInterpretation: SmtSessionModel? = null

        // Set for a script of commands; a source loaded on its own has no checks.
        private var checkTimes: SmtCheckTimes? = null

        override fun runCommands(path: String, context: RunContext): Boolean {
            val checks = SmtCheckTimes(context.clock, comments = context.statistics).also { checkTimes = it }
            var source: CharSource? = openInputText(path)
            val stop = context.invocationStop.withBoundedPolling()
            lateinit var session: SmtLibSession
            var initialized = false
            try {
                val reader = SExprReader(checkNotNull(source))
                val prescan = if (shouldPrescanSession(path, context)) {
                    prescanSession(reader, stop)
                } else {
                    null
                }
                val useIncremental = if (prescan != null) {
                    prescan.kind == SmtScriptSessionKind.INCREMENTAL
                } else {
                    canUseIncrementalSession(context)
                }
                session = createSession(path, context, useIncremental, stop, checks) { session }
                initialized = true
                context.withDiagnostic(session::diagnose) {
                    executeWithPrescan(session, reader, prescan) {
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
                if (initialized) {
                    session.interrupt(reason)
                } else {
                    SmtLibSession.forSnapshots(
                        solve = { error("interrupted before execution") },
                        respond = ::respondLine,
                        cancellation = stop,
                        diagnostic = context.diagnostic,
                        openAppend = ::openSmtSessionAppend,
                        version = BuildInfo.VERSION,
                        checks = checks,
                    ).use { it.interrupt(reason) }
                }
            } finally {
                if (initialized) session.close()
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
            return captured.result().copy(observations = observations)
        }

        private fun createSession(
            path: String,
            context: RunContext,
            useIncremental: Boolean,
            stop: ExecutionControl,
            checks: SmtCheckTimes,
            sessionRef: () -> SmtLibSession,
        ): SmtLibSession {
            val snapshotSolver: (SmtSessionSnapshot) -> SmtSessionResult = { snapshot ->
                solveSnapshot(path, context, sessionRef(), snapshot)
            }
            return if (useIncremental) {
                var lastWasIncremental = false
                var lastIncrementalBudget: NodeBudget? = null
                val incrementalChecks = object : SmtCheckObserver {
                    override fun started() {
                        lastWasIncremental = false
                        lastIncrementalBudget = null
                        checks.started()
                    }

                    override fun answered(result: SmtSessionResult): SmtSessionResult {
                        val decorated = if (lastWasIncremental) {
                            lastWasIncremental = false
                            val budgetPairs = nodeBudgetStatPairs(lastIncrementalBudget)
                            val allStats = result.statistics + budgetPairs
                            val observations = if (context.statistics) {
                                buildList {
                                    addAll(result.observations)
                                    if (result.status == "unknown") result.reasonUnknown?.let(::add)
                                    for ((key, value) in allStats) add("$key=$value")
                                }
                            } else {
                                result.observations
                            }
                            result.copy(statistics = allStats, observations = observations)
                        } else {
                            result
                        }
                        lastIncrementalBudget = null
                        return checks.answered(decorated)
                    }
                }
                SmtLibSession.forIncremental(
                    fallbackSolve = snapshotSolver,
                    respond = ::respondLine,
                    cancellation = stop,
                    diagnostic = context.diagnostic,
                    openAppend = ::openSmtSessionAppend,
                    version = BuildInfo.VERSION,
                    checks = incrementalChecks,
                    queryControls = {
                        checks.lowered()
                        val current = sessionRef()
                        val queryContext = sessionQueryContext(context, current)
                        lastIncrementalBudget = queryContext.nodeBudget
                        // The query inherits the invocation deadline. Share its identity so the session polls
                        // it once, unless a script resource limit changes how the query schedules work.
                        val queryStop = if (queryContext.reproducible == context.reproducible) {
                            stop
                        } else {
                            queryContext.invocationStop
                        }
                        SmtIncrementalQueryControls(
                            cancellation = queryStop.withBoundedPolling(),
                            nodeBudget = queryContext.nodeBudget,
                            workLimit = current.reproducibleResourceLimit,
                        )
                    },
                    onIncrementalResult = { incrementalResult ->
                        lastWasIncremental = true
                        val current = sessionRef()
                        val verbose = current.verbosity?.let { it > 0L } ?: context.options.verbose
                        cliLogger(verbose, current::diagnose, context.commentPrefix).v {
                            "parsed ${fileName(path)}: incremental ${incrementalResult.status}"
                        }
                    },
                )
            } else {
                SmtLibSession.forSnapshots(
                    solve = snapshotSolver,
                    respond = ::respondLine,
                    cancellation = stop,
                    diagnostic = context.diagnostic,
                    openAppend = ::openSmtSessionAppend,
                    version = BuildInfo.VERSION,
                    checks = checks,
                )
            }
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
                    var open = true
                    for (command in prescan.buffered) {
                        if (!session.execute(command)) {
                            open = false
                            break
                        }
                    }
                    if (open && !prescan.reachedEnd) {
                        session.execute(reader)
                    }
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
            val nodeBudget = if (limit > 0L) null else base.nodeBudget.let { snapshot?.nodeBudget(it) ?: it }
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

internal enum class SmtScriptSessionKind {
    INCREMENTAL,
    SINGLE_QUERY_SNAPSHOT,
}

internal data class SmtScriptPrescan(
    val kind: SmtScriptSessionKind,
    val buffered: List<SExpr>,
    val reachedEnd: Boolean,
    val parseError: Boolean = false,
)

internal fun canUseIncrementalSession(context: RunContext): Boolean {
    val opts = context.options
    val parallel = (opts.parallel ?: 1) > 1
    val disallowed = opts.presolve != null ||
        opts.allSolutions ||
        opts.tuningOverrides.isNotEmpty() ||
        (parallel && (context.resolvedEngine() == FiniteEngine.FIXED || context.reproducible))
    return !disallowed && opts.engineParams.all { entry ->
        val key = entry.substringBefore('=')
        val value = entry.substringAfter('=', "")
        when (key) {
            ExecutionOption.nodeLimit.id -> value.toLongOrNull()?.let { it >= 0L } == true
            ExecutionOption.reproducible.id, ExecutionOption.portfolioProgress.id -> value == "true" || value == "false"
            else -> false
        }
    }
}

// Stdin cannot be pre-scanned without blocking interactive or piped multi-query sessions.
internal fun shouldPrescanSession(path: String, context: RunContext): Boolean =
    path != "-" && canUseIncrementalSession(context)

internal fun prescanSession(
    reader: SExprReader,
    cancellation: ExecutionControl = ExecutionControl.Never,
): SmtScriptPrescan {
    val buffered = ArrayList<SExpr>()
    val state = SmtPrescanState()
    var result: SmtScriptPrescan? = null
    while (result == null) {
        cancellation.charge(1)
        if (cancellation()) throw CancellationException("SMT session interrupted")
        val expr = try {
            reader.readCommandOrNull()
        } catch (_: UnsupportedSmtException) {
            result = SmtScriptPrescan(
                kind = SmtScriptSessionKind.INCREMENTAL,
                buffered = buffered,
                reachedEnd = false,
                parseError = true,
            )
            break
        }
        if (expr == null) {
            result = SmtScriptPrescan(
                kind = SmtScriptSessionKind.SINGLE_QUERY_SNAPSHOT,
                buffered = buffered,
                reachedEnd = true,
            )
        } else {
            buffered.add(expr)
            val decision = state.observe(expr)
            if (decision != null) {
                result = SmtScriptPrescan(
                    kind = decision,
                    buffered = buffered,
                    reachedEnd = decision == SmtScriptSessionKind.SINGLE_QUERY_SNAPSHOT,
                )
            }
        }
    }
    return checkNotNull(result)
}

private class SmtPrescanState {
    private var started = false
    private var checkCount = 0
    private var produceUnsatCores = false
    private var produceUnsatAssumptions = false
    private var reproducibleResourceLimit = 0L
    private var declaredLogic: String? = null

    fun observe(expr: SExpr): SmtScriptSessionKind? {
        val command = expr as? SExpr.SList ?: return null
        val head = (command.items.firstOrNull() as? SExpr.Atom)?.text ?: return null
        return when {
            head in INCREMENTAL_COMMANDS -> SmtScriptSessionKind.INCREMENTAL
            head == "check-sat" || head == "check-sat-assuming" -> observeCheck()
            head == "set-option" -> observeSetOption(command)
            head == "set-logic" -> observeSetLogic(command)
            head in START_MODE_ENDING_COMMANDS -> observeStartCommand(head, command)
            head == "exit" && command.items.size == 1 -> SmtScriptSessionKind.SINGLE_QUERY_SNAPSHOT
            else -> null
        }
    }

    private fun observeSetLogic(command: SExpr.SList): SmtScriptSessionKind? {
        started = true
        if (produceUnsatCores || produceUnsatAssumptions) return SmtScriptSessionKind.INCREMENTAL
        val raw = (command.items.getOrNull(1) as? SExpr.Atom)?.text ?: return null
        val logic = if (raw.startsWith('|') && raw.endsWith('|')) raw.drop(1).dropLast(1) else raw
        declaredLogic = logic
        return if (logic in LAZY_THEORY_LOGICS) SmtScriptSessionKind.INCREMENTAL else null
    }

    private fun observeCheck(): SmtScriptSessionKind? {
        started = true
        checkCount++
        val stayIncremental = checkCount > 1 ||
            produceUnsatCores ||
            produceUnsatAssumptions ||
            reproducibleResourceLimit > 0L
        return if (stayIncremental) SmtScriptSessionKind.INCREMENTAL else null
    }

    private fun observeStartCommand(head: String, command: SExpr.SList): SmtScriptSessionKind? {
        started = true
        if (produceUnsatCores || produceUnsatAssumptions) return SmtScriptSessionKind.INCREMENTAL
        if (declaredLogic == null || declaredLogic in INCREMENTAL_SUPPORTED_LOGICS) {
            if (needsLazyTheory(head, command)) return SmtScriptSessionKind.INCREMENTAL
        }
        return null
    }

    private fun needsLazyTheory(head: String, command: SExpr.SList): Boolean = when (head) {
        "declare-sort", "declare-datatype", "declare-datatypes" -> true
        "define-sort" -> mentionsArraySort(command.items.getOrNull(3))
        "declare-fun" -> {
            val params = (command.items.getOrNull(2) as? SExpr.SList)?.items
            (params != null && params.isNotEmpty()) || mentionsArraySort(command.items.getOrNull(3))
        }
        "declare-const" -> mentionsArraySort(command.items.getOrNull(2))
        else -> false
    }

    private fun mentionsArraySort(sort: SExpr?): Boolean {
        if (sort == null) return false
        val stack = ArrayDeque<SExpr>()
        stack.addLast(sort)
        while (stack.isNotEmpty()) {
            val cur = stack.removeLast() as? SExpr.SList ?: continue
            val first = (cur.items.firstOrNull() as? SExpr.Atom)?.text
            if (first == "Array") return true
            for (item in cur.items) stack.addLast(item)
        }
        return false
    }

    private fun observeSetOption(command: SExpr.SList): SmtScriptSessionKind? {
        if (command.items.size != 3) return null
        val key = (command.items[1] as? SExpr.Atom)?.text
        val value = (command.items[2] as? SExpr.Atom)?.text
        return when (key) {
            ":produce-unsat-cores" -> updateStartBooleanOption(value) { produceUnsatCores = it }
            ":produce-unsat-assumptions" -> updateStartBooleanOption(value) { produceUnsatAssumptions = it }
            ":reproducible-resource-limit" -> {
                parseNonNegativeSmtLong(value)?.let { reproducibleResourceLimit = it }
                null
            }
            else -> null
        }
    }

    private fun updateStartBooleanOption(value: String?, assign: (Boolean) -> Unit): SmtScriptSessionKind? = when {
        value == "true" && started -> SmtScriptSessionKind.INCREMENTAL
        value == "true" -> {
            assign(true)
            null
        }
        value == "false" && !started -> {
            assign(false)
            null
        }
        else -> null
    }

    private companion object {
        private val INCREMENTAL_COMMANDS = setOf("push", "pop", "reset", "reset-assertions")
        private val PURE_LINEAR_LOGICS = setOf(
            "ALL", "QF_LRA", "QF_LIA", "QF_LIRA", "QF_IDL", "QF_RDL",
            "QF_NIA", "QF_NIRA",
            "QF_BV", "QF_BVLIA", "QF_BVLRA", "QF_BVLIRA", "QF_BVIDL", "QF_BVRDL",
            "QF_BVNIA", "QF_BVNIRA",
        )
        private val LAZY_THEORY_LOGICS = setOf(
            "QF_UF", "QF_DT", "QF_UFDT", "QF_DTLIA", "QF_DTLRA", "QF_DTLIRA", "QF_DTIDL", "QF_DTRDL",
            "QF_UFDTLIA", "QF_UFDTLRA", "QF_UFDTLIRA", "QF_UFDTIDL", "QF_UFDTRDL",
            "QF_AX", "QF_ADT", "QF_AUFDT", "QF_ALIA", "QF_ALRA", "QF_ALIRA",
            "QF_AUFLIA", "QF_AUFLRA", "QF_AUFLIRA", "QF_AUFDTLIA", "QF_AUFDTLRA", "QF_AUFDTLIRA",
            "QF_UFLIA", "QF_UFLRA", "QF_UFLIRA", "QF_UFIDL", "QF_UFRDL",
            "QF_ANIA", "QF_ANRA", "QF_ANIRA",
            "QF_DTNIA", "QF_DTNRA", "QF_DTNIRA",
            "QF_ADTNIA", "QF_ADTNRA", "QF_ADTNIRA",
            "QF_UFNIA", "QF_UFNRA", "QF_UFNIRA",
            "QF_AUFNIA", "QF_AUFNRA", "QF_AUFNIRA",
            "QF_UFDTNIA", "QF_UFDTNRA", "QF_UFDTNIRA",
            "QF_AUFDTNIA", "QF_AUFDTNRA", "QF_AUFDTNIRA",
            "QF_UFBV", "QF_AUFBV",
            "QF_BVDT", "QF_DTBV", "QF_ABVDT", "QF_ADTBV",
            "QF_UFBVDT", "QF_UFDTBV", "QF_AUFBVDT", "QF_AUFDTBV",
            "QF_ABVLIA", "QF_ABVLRA", "QF_ABVLIRA",
            "QF_UFBVLIA", "QF_UFBVLRA", "QF_UFBVLIRA",
            "QF_AUFBVLIA", "QF_AUFBVLRA", "QF_AUFBVLIRA",
            "QF_BVDTLIA", "QF_BVDTLRA", "QF_BVDTLIRA",
            "QF_DTBVLIA", "QF_DTBVLRA", "QF_DTBVLIRA",
            "QF_UFBVDTLIA", "QF_UFBVDTLRA", "QF_UFBVDTLIRA",
            "QF_UFDTBVLIA", "QF_UFDTBVLRA", "QF_UFDTBVLIRA",
            "QF_AUFBVDTLIA", "QF_AUFBVDTLRA", "QF_AUFBVDTLIRA",
            "QF_AUFDTBVLIA", "QF_AUFDTBVLRA", "QF_AUFDTBVLIRA",
            "QF_ABVNIA", "QF_ABVNIRA",
            "QF_UFBVNIA", "QF_UFBVNIRA",
            "QF_AUFBVNIA", "QF_AUFBVNIRA",
            "QF_BVDTNIA", "QF_DTBVNIA", "QF_BVDTNIRA", "QF_DTBVNIRA",
            "QF_UFBVDTNIA", "QF_UFDTBVNIA", "QF_UFBVDTNIRA", "QF_UFDTBVNIRA",
            "QF_AUFBVDTNIA", "QF_AUFDTBVNIA", "QF_AUFBVDTNIRA", "QF_AUFDTBVNIRA",
        )
        private val INCREMENTAL_SUPPORTED_LOGICS = PURE_LINEAR_LOGICS + LAZY_THEORY_LOGICS
        private val START_MODE_ENDING_COMMANDS = setOf(
            "set-logic", "declare-sort", "declare-sort-parameter", "define-sort",
            "declare-const", "define-const", "declare-fun", "define-fun",
            "define-fun-rec", "define-funs-rec", "declare-datatype", "declare-datatypes",
            "assert", "minimize", "maximize",
        )
    }
}

private fun parseNonNegativeSmtLong(text: String?): Long? = text?.takeIf {
    it.isNotEmpty() && (it.length == 1 || it[0] != '0') && it.all { ch -> ch in '0'..'9' }
}?.toLongOrNull()

internal class SmtLibOutput(private val sourceObjective: () -> BigFraction? = { null }) : BufferedArithmeticOutput() {
    override fun formatObjective(objective: Long): String =
        sourceObjective()?.toString() ?: super.formatObjective(objective)

    override fun formatExactObjective(objective: BigFraction): String =
        sourceObjective()?.toString() ?: super.formatExactObjective(objective)

    override fun formatContinuousObjective(objective: Double): String =
        sourceObjective()?.toString() ?: super.formatContinuousObjective(objective)

    private var optimize = false
    private val optimization = SmtOptimizationOutput { println("; $it") }

    override val commentPrefix: String = ";"
    override val streamObjective: Boolean = true
    override val streamFiniteWitness: Boolean = true
    override val objectivePrefix: String = "; objective="

    override fun begin(optimize: Boolean, maximize: Boolean) {
        this.optimize = optimize
        optimization.reset()
    }

    override fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
        if (rendered != null) best = rendered
        optimization.quadratic(result, witnessed = rendered != null)
    }

    override fun onLinearResult(result: LinearOptimizationResult) = optimization.linear(result)

    override fun arithmeticWitnessPreamble(): List<String> = listOf("sat")

    override fun formatArithmeticObjective(objective: SourceValue): String = smtObjective(objective)

    override fun completionMetadata(verdict: Verdict): List<String> =
        if (optimize) listOf(optimization.completion(verdict)) else emptyList()

    override fun statusLine(verdict: Verdict): String = smtStatus(verdict)

    // SMT-LIB comments carry only headline search and exact-theory counters.
    override fun keepStat(key: String): Boolean =
        key in SMT_SEARCH_KEYS || key.startsWith("open") || key.startsWith("smt")

    private companion object {
        private val SMT_SEARCH_KEYS = setOf(
            "lsMoves", "lsCompletions", "lsCompletionsRefuted", "lsCompletionsUndecided",
            "lsCompletionsPrecheckRefuted", "lsCompletionsProviderRefuted", "lsCompletionsPostcheckRefuted",
            "nodes", "failures", "propagations", "learned", "learnedMeanSize", "learnedMeanLbd", "relearned",
            "nraDyadicAttempts", "nraDyadicBases", "nraCoupledWorkDeclines", "nraDyadicPreExtractionDeclines",
        )
    }
}

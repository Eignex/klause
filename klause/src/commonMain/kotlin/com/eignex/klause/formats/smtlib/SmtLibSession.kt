package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.theory.smt.SmtIncrementalQueryControls
import com.eignex.klause.theory.smt.SmtProbeLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cleanupOnFailure
import kotlin.coroutines.cancellation.CancellationException

/** A checked interpretation retained until the assertion context changes. */
interface SmtSessionModel {
    /** Render the model response. */
    fun render(): String

    /** Evaluate a well-sorted source term in this same interpretation. */
    fun evaluate(term: SExpr): String

    /** Abstract domain elements available to later queries on this interpretation. */
    fun abstractValues(): Map<String, SmtSort> = emptyMap()

    /** Reuse this fixed interpretation with a universally certified recursive source definition. */
    fun withRecursiveDefinitions(source: List<SExpr>): SmtSessionModel? = null
}

/** The result of one independent assertion snapshot. */
data class SmtSessionResult(
    /** One SMT check-sat status. */
    val status: String,
    /** A retained interpretation when one is available. */
    val model: SmtSessionModel? = null,
    /** A solver-defined reason for an inconclusive query. */
    val reasonUnknown: String? = null,
    /** Solver observations emitted after the status response. */
    val observations: List<String> = emptyList(),
    /** Solver statistics reported by `(get-info :all-statistics)`. */
    val statistics: List<Pair<String, String>> = emptyList(),
    /** Formatted value of the active objective for `(get-objectives)`, when available. */
    val objectiveValue: String? = null,
) {
    init {
        require(status in setOf("sat", "unsat", "unknown"))
    }
}

private val defaultSessionDiagnostic: (String) -> Unit = {}
private val defaultSessionOpenAppend: (String) -> SmtSessionSink = {
    throw UnsupportedSmtException("no append destination is configured")
}
private val defaultSessionValidate: (List<SExpr>, ExecutionControl) -> Unit = ::validateSmtSessionSource

/** Stateful SMT-LIB command processing over an injected, mode-neutral snapshot solver. */
class SmtLibSession private constructor(
    respond: (String) -> Unit,
    private val cancellation: ExecutionControl,
    diagnostic: (String) -> Unit,
    openAppend: (String) -> SmtSessionSink,
    private val version: String,
    private val authors: String,
    private val validate: (List<SExpr>, ExecutionControl) -> Unit,
    private val incremental: SmtLibIncrementalBackend?,
    private val incrementalQueryControls: (() -> SmtIncrementalQueryControls)?,
    private val onIncrementalResult: ((SmtSessionResult) -> Unit)?,
    private val checks: SmtCheckObserver,
    private val enumerates: Boolean,
    private val solve: (SmtLibSession, List<SExpr.SList>) -> SmtSessionResult,
) : AutoCloseable {
    /** Supply each active assertion snapshot to a text-based solver. */
    constructor(
        solve: (String) -> SmtSessionResult,
        respond: (String) -> Unit,
        cancellation: ExecutionControl = ExecutionControl.Never,
        diagnostic: (String) -> Unit = defaultSessionDiagnostic,
        openAppend: (String) -> SmtSessionSink = defaultSessionOpenAppend,
        version: String = "unknown",
        authors: String = "Eignex",
        validate: (List<SExpr>, ExecutionControl) -> Unit = defaultSessionValidate,
    ) : this(
        respond, cancellation, diagnostic, openAppend, version, authors, validate, null, null, null,
        SmtCheckObserver.None, enumerates = false,
        { _, commands -> solve(commands.joinToString("\n") { it.smtText() }) },
    )

    private data class Entry(
        val command: SExpr.SList, val global: Boolean,
        val assertionSource: SExpr? = null, val named: Boolean = false,
        val assertionName: String? = null,
    )
    private data class Scope(
        val entries: MutableList<Entry> = ArrayList(),
        val scopeMark: SmtLibScope.ScopeMark? = null,
    )
    private val scopes = arrayListOf(Scope())
    private val options = LinkedHashMap<String, SExpr>()
    private val information = LinkedHashMap<String, SExpr>()
    private val channels = SmtSessionChannels(respond, diagnostic, openAppend)
    private var logic: SExpr.SList? = null
    private var result: SmtSessionResult? = null
    private var exited = false
    private var expired = false
    private var started = false
    private var objectiveScopeLevel = -1
    private var objectiveSource: SExpr? = null
    private var objectiveTerm: SExpr? = null
    private var lastCheckAssumptions: List<Pair<SExpr, SExpr>>? = null
    private var cachedUnsatCoreIndices: List<Int>? = null
    private var cachedUnsatAssumptionIndices: List<Int>? = null
    private var sessionScope = newSessionScope()
    private val queryDefinitions = ArrayList<SExpr.SList>()

    // The query definitions over abstract values, which mean something in the current model only.
    private val modelDefinitions = LinkedHashMap<String, SExpr.SList>()
    private var modelScopeModel: SmtSessionModel? = null
    private var syncedAbstractCount = 0

    // Whether a check now asks for every solution. With an objective it asks for the improving ones.
    private val enumeratesModels: Boolean get() = enumerates && objectiveSource == null

    /** Configured random seed, or null when `:random-seed` has not been set in this session. */
    val randomSeed: Long? get() = options[":random-seed"]?.let { (it as SExpr.Atom).text.toLong() }

    /** Configured per-query deterministic resource limit, or `0` when disabled. */
    val reproducibleResourceLimit: Long
        get() = options[":reproducible-resource-limit"]?.let { (it as SExpr.Atom).text.toLong() } ?: 0L

    /** Configured diagnostic verbosity, or null when `:verbosity` has not been set in this session. */
    val verbosity: Long? get() = options[":verbosity"]?.let { (it as SExpr.Atom).text.toLong() }

    /** Execute commands in order; errors preserve state and leave the session usable. */
    fun execute(reader: SExprReader) {
        while (!exited) {
            if (!expired) checkpoint()
            val command = try {
                reader.readCommandOrNull() ?: break
            } catch (error: UnsupportedSmtException) {
                channels.regular(smtSessionError(error.message.orEmpty()))
                break
            }
            execute(command)
        }
    }

    /** Execute one command, returning whether the session remains open. */
    fun execute(expression: SExpr): Boolean {
        val commandName = expression.headText
        if (expired && commandName != "get-model") exited = true
        if (exited) return false
        if (!expired) checkpoint()
        try {
            val command = expression as? SExpr.SList ?: fail("expected a command")
            when (val head = command.atom(0)) {
                "set-logic" -> {
                    command.size(2)
                    if (started) fail("set-logic must precede declarations and assertions")
                    command.atom(1)
                    command.polynomialName(1)
                    if (!sessionScope.command(command)) fail("invalid set-logic")
                    logic = command
                    incremental?.onSetLogic(command.atom(1))
                    started = true
                    success()
                }
                "set-option" -> setOption(command)
                "get-option" -> {
                    command.size(2)
                    val key = command.optionKey()
                    val value = when (key) {
                        ":regular-output-channel" -> SExpr.Atom(smtSessionString(channels.name(false)))
                        ":diagnostic-output-channel" -> SExpr.Atom(smtSessionString(channels.name(true)))
                        else -> options[key] ?: defaultOption(key)
                    }
                    channels.regular(value?.smtText() ?: "unsupported")
                }
                "set-info" -> {
                    if (command.items.size !in 2..3) {
                        fail("expected an information attribute")
                    }
                    information[command.keyword(1)] = command.items.getOrNull(2) ?: SExpr.Atom("")
                    success()
                }
                "get-info" -> getInfo(command)
                "declare-sort", "declare-sort-parameter", "define-sort", "declare-const", "define-const", "declare-fun",
                "define-fun", "define-fun-rec", "define-funs-rec", "declare-datatype", "declare-datatypes",
                "assert", "minimize", "maximize" -> {
                    if (head in TERM_COMMANDS) command.size(2)
                    addCommand(command)
                    started = true
                    invalidate()
                    success()
                }
                "push" -> {
                    command.size(2)
                    val count = command.numeral(1)
                    if (count > 1_000_000 - scopes.size) fail("assertion stack resource limit")
                    val previousSize = scopes.size
                    val mark = sessionScope.mark()
                    cleanupOnFailure({ while (scopes.size > previousSize) scopes.removeAt(scopes.lastIndex) }) {
                        repeat(count) {
                            checkpoint()
                            scopes += Scope(scopeMark = mark)
                        }
                    }
                    if (count > 0) {
                        incremental?.onPush(count)
                        invalidate()
                    }
                    started = true
                    success()
                }
                "pop" -> {
                    command.size(2)
                    val count = command.numeral(1)
                    if (count >= scopes.size) fail("pop exceeds the assertion stack")
                    if (count > 0) {
                        val remaining = scopes.size - count
                        if (!isDefaultValidator()) validate(commands(remaining), cancellation)
                        val poppedFirst = scopes[remaining]
                        repeat(count) { scopes.removeAt(scopes.lastIndex) }
                        val globalDeclarations = enabled(":global-declarations")
                        if (!globalDeclarations) sessionScope.rollback(requireNotNull(poppedFirst.scopeMark))
                        if (objectiveScopeLevel >= scopes.size) {
                            clearObjective()
                            if (globalDeclarations) sessionScope.clearObjectiveSeen()
                        }
                        incremental?.onPop(count)
                        invalidate()
                    }
                    success()
                }
                "reset-assertions" -> {
                    command.size(1)
                    val globalDeclarations = enabled(":global-declarations")
                    val retained = if (globalDeclarations) {
                        scopes.flatMap { scope -> scope.entries.filter { it.global } }
                    } else emptyList()
                    scopes.clear()
                    scopes += Scope(retained.toMutableList())
                    clearObjective()
                    if (globalDeclarations) sessionScope.clearObjectiveSeen() else sessionScope = newSessionScope()
                    invalidate()
                    incremental?.onResetAssertions()
                    for (entry in retained) incremental?.onCommand(entry.command, global = true, assertionName = null)
                    success()
                }
                "reset" -> {
                    command.size(1)
                    scopes.clear()
                    scopes += Scope()
                    options.clear()
                    information.clear()
                    logic = null
                    started = false
                    clearObjective()
                    sessionScope = newSessionScope()
                    incremental?.onReset()
                    invalidate()
                    channels.reset()
                    success()
                }
                "check-sat", "check-sat-assuming" -> check(command, head)
                "get-model" -> {
                    command.size(1)
                    channels.regular(model().render())
                }
                "get-value" -> getValue(command)
                "get-assertions" -> {
                    command.size(1)
                    if (!enabled(":produce-assertions")) fail("assertion production is disabled")
                    channels.regular(assertions().joinToString(" ", "(", ")") { it.smtText() })
                }
                "get-assignment" -> getAssignment(command)
                "get-objectives" -> getObjectives(command)
                "get-unsat-core" -> getUnsatCore(command)
                "get-unsat-assumptions" -> getUnsatAssumptions(command)
                "get-proof" -> {
                    command.size(1)
                    if (!enabled(":produce-proofs")) fail(":produce-proofs is disabled")
                    if (result?.status != "unsat") fail("the last result was not unsat")
                    channels.regular("unsupported")
                }
                "echo" -> {
                    command.size(2)
                    channels.regular(smtSessionString(smtSessionStringValue(command.items[1])))
                }
                "exit" -> {
                    command.size(1)
                    success()
                    exited = true
                }
                else -> channels.regular("unsupported")
            }
        } catch (error: UnsupportedSmtException) {
            channels.regular(smtSessionError(error.message.orEmpty()))
        } catch (error: IllegalArgumentException) {
            channels.regular(smtSessionError(error.message ?: "invalid command"))
        } catch (error: PolynomialSourceRepresentationDeclined) {
            if (commandName in setOf("check-sat", "check-sat-assuming")) {
                answer(SmtSessionResult("unknown", reasonUnknown = error.message ?: "representation declined"))
            } else {
                channels.regular(smtSessionError(error.message ?: "representation declined"))
            }
        } catch (error: PolynomialSourceInterrupted) {
            val cancellationError = CancellationException("SMT command processing interrupted")
            cancellationError.addSuppressed(error)
            interrupted(commandName, cancellationError)
        } catch (error: CancellationException) {
            interrupted(commandName, error)
        }
        return !exited
    }

    private fun interrupted(commandName: String?, error: CancellationException) {
        if (commandName in setOf("check-sat", "check-sat-assuming")) {
            answer(SmtSessionResult("unknown", reasonUnknown = "interrupted"))
            exited = true
        } else throw error
    }

    private fun answer(checked: SmtSessionResult, note: String? = null) {
        val answered = checks.answered(checked)
        result = answered
        channels.regular(answered.status)
        note?.let(::comment)
        answered.observations.forEach(::comment)
    }

    private fun commands(limit: Int = scopes.size, declarationsOnly: Boolean = false): List<SExpr.SList> = buildList {
        logic?.let(::add)
        for (index in 0 until limit) {
            for (entry in scopes[index].entries) {
                if (!declarationsOnly || entry.command.headText !in TERM_COMMANDS) add(entry.command)
            }
        }
    }

    private fun assertedTerms(): List<SExpr> = scopes.flatMap { scope ->
        scope.entries.mapNotNull { if (it.command.headText == "assert") it.command.items[1] else null }
    }

    private fun assertions(): List<SExpr> = scopes.flatMap { scope -> scope.entries.mapNotNull { it.assertionSource } }

    private fun addCommand(command: SExpr.SList) {
        val head = command.atom(0)
        val prepared = sessionScope.scoped(commitOnSuccess = true) {
            prepareSmtSessionCommand(sessionScope, command, cancellation)
        }
        prepared.forEachIndexed { index, normalized ->
            val named = index != prepared.lastIndex
            val assertion = command.items.getOrNull(1)?.takeIf { head == "assert" && !named }
            val assertionName = assertion?.let(::topLevelAssertionName)
            val global = enabled(":global-declarations") && (named || head !in TERM_COMMANDS)
            declarationScope(global).entries += Entry(normalized, global, assertion, named, assertionName)
            incremental?.onCommand(normalized, global, assertionName)
        }
        if (head == "minimize" || head == "maximize") {
            objectiveScopeLevel = scopes.lastIndex
            objectiveSource = command.items[1]
            objectiveTerm = prepared.last().items[1]
        }
    }
    private fun declarationScope(global: Boolean): Scope = if (global) scopes.first() else scopes.last()
    private fun isDefaultValidator(): Boolean = validate === defaultSessionValidate
    private fun newSessionScope(): SmtLibScope =
        SmtLibScope(cancellation, retainTerms = false, trackUndo = true).also { scope ->
            logic?.let(scope::command)
        }

    private fun SExpr.SList.optionKey(): String = when (val key = keyword(1)) {
        ":interactive-mode" -> ":produce-assertions"
        else -> key
    }

    private fun setOption(command: SExpr.SList) {
        command.size(3)
        val key = command.optionKey()
        if (key in START_OPTIONS && started) fail("$key may be set only in start mode")
        when (key) {
            in BOOLEAN_OPTIONS -> if (command.atom(2) !in setOf("true", "false")) fail("$key expects a Boolean")
            in NUMERIC_OPTIONS -> command.nonNegativeLong(2)
            ":regular-output-channel", ":diagnostic-output-channel" -> {
                channels.select(smtSessionStringValue(command.items[2]), key == ":diagnostic-output-channel")
                return success()
            }
            else -> return channels.regular("unsupported")
        }
        options[key] = command.items[2]
        success()
    }

    private fun getInfo(command: SExpr.SList) {
        command.size(2)
        val key = command.keyword(1)
        if (key == ":all-statistics") {
            val current = checkedResult()
            channels.regular(formatSmtStatistics(current.statistics))
            return
        }
        val value = when (key) {
            ":name" -> smtSessionString("klause")
            ":version" -> smtSessionString(version)
            ":authors" -> smtSessionString(authors)
            ":error-behavior" -> "continued-execution"
            ":assertion-stack-levels" -> scopes.lastIndex.toString()
            ":reason-unknown" -> {
                val current = checkedResult()
                if (current.status != "unknown") fail("the last result was not unknown")
                current.reasonUnknown?.let(::smtSessionString) ?: "incomplete"
            }
            else -> null
        }
        channels.regular(value?.let { "($key $it)" } ?: "unsupported")
    }

    private fun check(command: SExpr.SList, head: String) {
        checks.started()
        command.size(if (head == "check-sat") 1 else 2)
        val assumptions = if (head == "check-sat") null else
            (command.items[1] as? SExpr.SList)?.items ?: fail("expected assumption formulas")
        val mark = sessionScope.mark()
        val global = enabled(":global-declarations")
        val target = declarationScope(global)
        val previousEntries = target.entries.size
        var committed = false
        val checkAssumptions: List<Pair<SExpr, SExpr>>?
        val solved = try {
            val prepared = prepareSmtSessionQueries(sessionScope, assumptions.orEmpty(), cancellation)
            for (term in prepared.terms) {
                if (sessionScope.termSort(term) != SmtSort.Bool) {
                    fail("source symbol or expression sort is invalid in its lexical scope")
                }
            }
            checkAssumptions = assumptions?.zip(prepared.terms)
            target.recordDefinitions(prepared.definitions, global)
            val incrementalOutcome = if (incremental != null && incremental.isActive() && isDefaultValidator() &&
                !enumeratesModels
            ) {
                incremental.checkSat(
                    assumptions = prepared.terms,
                    extraDefinitions = prepared.definitions,
                    globalDefinitions = global,
                    assertions = ::assertedTerms,
                    modelCommands = { commands(declarationsOnly = true) },
                    reproducibleResourceLimit = reproducibleResourceLimit,
                    minimizeCore = enabled(":produce-unsat-cores") || enabled(":produce-unsat-assumptions"),
                    controls = queryControls(),
                )
            } else {
                null
            }
            if (incrementalOutcome != null && !incrementalOutcome.provisional) {
                committed = true
                onIncrementalResult?.invoke(incrementalOutcome.result)
                incrementalOutcome
            } else {
                val source = if (prepared.terms.isEmpty()) {
                    commands()
                } else {
                    commands() + prepared.terms.map { assertion(it) }
                }
                if (!isDefaultValidator()) validate(source, cancellation)
                val settled = settle(incrementalOutcome) { solve(this, source + smtForm("check-sat")) }
                committed = true
                registerDefinitions(prepared.definitions, global)
                settled
            }
        } finally {
            if (!committed) {
                while (target.entries.size > previousEntries) target.entries.removeAt(target.entries.lastIndex)
                sessionScope.rollback(mark)
            }
        }
        lastCheckAssumptions = checkAssumptions
        cachedUnsatCoreIndices = solved.unsatCoreNames?.let { names ->
            val activeEntries = scopes.flatMap { it.entries }
            val wanted = names.toHashSet()
            activeEntries.indices.filter { activeEntries[it].assertionName in wanted }
        }
        cachedUnsatAssumptionIndices = solved.unsatAssumptionIndices
        forgetQueries()
        started = true
        answer(solved.result)
        if (cancellation()) {
            // Printing a model the check already holds needs no solving time.
            expired = true
            exited = solved.result.model == null
        }
    }

    private fun queryControls(): SmtIncrementalQueryControls =
        incrementalQueryControls?.invoke() ?: SmtIncrementalQueryControls()

    // The answer of the session, or of [fallback] when the session declined. For an objective the session gave up on,
    // the fallback answers if it can.
    private fun settle(native: IncrementalCheckOutcome?, fallback: () -> SmtSessionResult): IncrementalCheckOutcome {
        if (native == null) return IncrementalCheckOutcome(fallback())
        if (native.provisional) answerOf(fallback)?.let { return IncrementalCheckOutcome(it) }
        onIncrementalResult?.invoke(native.result)
        return native
    }

    private fun answerOf(fallback: () -> SmtSessionResult): SmtSessionResult? =
        attempt({ true }, fallback)?.takeIf { it.status != "unknown" }

    // Runs [solve], whose interruption or refusal of the source is null when [spared] and passes on otherwise.
    private inline fun attempt(spared: () -> Boolean, solve: () -> SmtSessionResult): SmtSessionResult? = try {
        solve()
    } catch (failure: UnsupportedSmtException) {
        if (spared()) null else throw failure
    } catch (failure: PolynomialSourceRepresentationDeclined) {
        if (spared()) null else throw failure
    } catch (failure: PolynomialSourceInterrupted) {
        if (spared()) null else throw failure
    } catch (failure: CancellationException) {
        if (spared()) null else throw failure
    }

    // Gives a session of its own the opening turn on the script. Unless that settles the query, [solve] goes on with
    // the paused session, which may still settle it there or hold a better model than [solve] answers with.
    // When [solve] cannot hold the script, the session goes on alone.
    private fun solveOpened(
        snapshot: SmtSessionSnapshot,
        solve: (SmtSessionSnapshot) -> SmtSessionResult,
    ): SmtSessionResult {
        val controls = queryControls()
        val script = smtSessionScript(snapshot.commands)
        return SmtLiveSession(script, controls.nodeBudget, idle = cancellation).use { live ->
            live.takeOpeningTurn(controls)
            val lowered = if (live.isSettled || controls.cancellation()) null
            else attempt({ live.finishAlone(controls) }) {
                solve(SmtSessionSnapshot(snapshot.commands, session = live))
            }
            val tookOver = lowered?.status == "unknown" && !controls.cancellation() && live.runAlone(controls)
            if (lowered != null && !tookOver && !live.outdoes(lowered)) return lowered
            live.result().also { onIncrementalResult?.invoke(it) }
        }
    }

    // Decides one snapshot in a session of its own, or answers null when that session declines it.
    private fun solveInSession(
        snapshot: SmtSessionSnapshot,
        handoffLimits: SmtProbeLimits,
    ): IncrementalCheckOutcome? {
        val controls = queryControls()
        return SmtLibIncrementalBackend.solveSnapshot(
            commands = snapshot.commands,
            cancellation = cancellation,
            handoffLimits = handoffLimits,
            reproducibleResourceLimit = reproducibleResourceLimit,
            controls = controls.copy(nodeBudget = snapshot.nodeBudget(controls.nodeBudget)),
        )
    }

    private fun getValue(command: SExpr.SList) {
        command.size(2)
        val terms = command.items[1] as? SExpr.SList ?: fail("get-value expects a term list")
        if (terms.items.isEmpty()) fail("get-value expects at least one term")
        val current = model()
        syncModelValues(current)
        val ofModel = LinkedHashMap<String, SExpr.SList>()
        val lasting = ArrayList<SExpr.SList>()
        val queries: SmtSessionQueries
        val pairs = sessionScope.scoped(commitOnSuccess = true) {
            queries = sessionScope.withActiveModelValues {
                prepareSmtSessionQueries(sessionScope, terms.items, cancellation)
            }
            val definitions = queryDefinitions + queries.definitions
            val values = queries.terms.mapIndexed { index, term ->
                "(${terms.items[index].smtText()} ${current.evaluate(smtWithDefinitions(term, definitions))})"
            }
            sessionScope.withActiveModelValues {
                for (definition in queries.definitions) {
                    val free = freeSmtSymbols(definition.items[4], sessionScope, cancellation)
                    if (free.any { sessionScope.hasModelValue(it) || it in modelDefinitions || it in ofModel }) {
                        ofModel[smtSymbol(definition.atom(1))] = definition
                    } else lasting += definition
                }
            }
            values
        }
        modelDefinitions.putAll(ofModel)
        val global = enabled(":global-declarations")
        declarationScope(global).recordDefinitions(lasting, global)
        registerDefinitions(lasting, global)
        queryDefinitions += queries.definitions
        channels.regular(pairs.joinToString(" ", "(", ")"))
    }

    private fun syncModelValues(current: SmtSessionModel) {
        if (modelScopeModel !== current) {
            sessionScope.clearModelValues()
            modelScopeModel = current
            syncedAbstractCount = 0
        }
        if (current is IncrementalAbstractModel) {
            syncedAbstractCount = current.syncAbstractValues(syncedAbstractCount, sessionScope::modelValue)
        } else {
            sessionScope.clearModelValues()
            current.abstractValues().forEach { (name, sort) -> sessionScope.modelValue(name, sort) }
        }
    }

    private fun forgetQueries() {
        queryDefinitions.clear()
        for (name in modelDefinitions.keys) sessionScope.forget(name)
        modelDefinitions.clear()
        sessionScope.clearModelValues()
        modelScopeModel = null
        syncedAbstractCount = 0
    }

    private fun Scope.recordDefinitions(definitions: List<SExpr.SList>, global: Boolean) {
        for (definition in definitions) entries += Entry(definition, global, named = true)
    }

    private fun registerDefinitions(definitions: List<SExpr.SList>, global: Boolean) {
        for (definition in definitions) incremental?.onCommand(definition, global, assertionName = null)
    }

    private fun getAssignment(command: SExpr.SList) {
        command.size(1)
        if (!enabled(":produce-assignments")) fail("assignment production is disabled")
        val current = model(requireProduction = false)
        val lasting = scopes.flatMap { scope -> scope.entries.filter { it.named }.map { it.command } }
        val pairs = (lasting + modelDefinitions.values).mapNotNull { definition ->
            val name = definition.items[1]
            if (definition.items[3] == SExpr.Atom("Bool")) {
                "(${name.smtText()} ${current.evaluate(smtWithDefinitions(name, queryDefinitions))})"
            } else null
        }
        channels.regular(pairs.joinToString(" ", "(", ")"))
    }

    private fun getObjectives(command: SExpr.SList) {
        command.size(1)
        val current = modelResult()
        val objective = objectiveSource
        if (objective == null) {
            channels.regular("(objectives)")
            return
        }
        val value = current.objectiveValue ?: current.model?.let { model ->
            val term = objectiveTerm ?: objective
            model.evaluate(smtWithDefinitions(term, queryDefinitions))
        } ?: fail("the last result has no available objective value")
        channels.regular("(objectives (${objective.smtText()} $value))")
    }

    private fun checkedResult(): SmtSessionResult = result ?: fail("no check-sat result is available")

    private fun modelResult(): SmtSessionResult = checkedResult().also {
        if (it.status == "unsat") fail("the last result was unsat")
    }

    private fun SExpr.SList.requireUnsat(option: String) {
        size(1)
        if (!enabled(option)) fail("$option is disabled")
        if (checkedResult().status != "unsat") fail("the last result was not unsat")
    }

    private fun getUnsatCore(command: SExpr.SList) {
        command.requireUnsat(":produce-unsat-cores")
        val entries = scopes.flatMap { it.entries }
        val selected = cachedUnsatCoreIndices ?: computeUnsatCoreIndices(entries).also {
            cachedUnsatCoreIndices = it
        }
        channels.regular(selected.joinToString(" ", "(", ")") { requireNotNull(entries[it].assertionName) })
    }

    private fun getUnsatAssumptions(command: SExpr.SList) {
        command.requireUnsat(":produce-unsat-assumptions")
        val assumptions = lastCheckAssumptions ?: fail("the last check was not check-sat-assuming")
        val selected = cachedUnsatAssumptionIndices ?: computeUnsatAssumptionIndices(assumptions).also {
            cachedUnsatAssumptionIndices = it
        }
        channels.regular(selected.joinToString(" ", "(", ")") { assumptions[it].first.smtText() })
    }

    private fun assertion(term: SExpr) = smtForm("assert", term)

    // An objective matters to satisfiability only through the domain of its partial functions.
    private fun constrains(entry: Entry): Boolean {
        val head = entry.command.headText
        return head !in setOf("minimize", "maximize") || containsPartialLog(entry.command.items[1])
    }

    // The logic and every constraining entry, leaving out named assertions outside [core].
    private fun constraints(entries: List<Entry>, core: Set<Int>?): List<SExpr.SList> = buildList {
        logic?.let(::add)
        entries.forEachIndexed { index, entry ->
            if (core != null && entry.assertionName != null && index !in core) return@forEachIndexed
            if (constrains(entry)) add(entry.command)
        }
    }

    private fun computeUnsatCoreIndices(entries: List<Entry>): List<Int> {
        val candidates = entries.indices.filter { entries[it].assertionName != null }
        val activeAssumptions = lastCheckAssumptions?.let { all ->
            val indices = cachedUnsatAssumptionIndices ?: all.indices.toList()
            indices.map { assertion(all[it].second) }
        }.orEmpty()
        return minimizeCore(candidates) { subset -> constraints(entries, subset.toHashSet()) + activeAssumptions }
    }

    private fun computeUnsatAssumptionIndices(assumptions: List<Pair<SExpr, SExpr>>): List<Int> {
        val base = constraints(scopes.flatMap { it.entries }, cachedUnsatCoreIndices?.toHashSet())
        return minimizeCore(assumptions.indices.toList()) { subset ->
            base + subset.map { assertion(assumptions[it].second) }
        }
    }

    private fun minimizeCore(candidates: List<Int>, script: (List<Int>) -> List<SExpr.SList>): List<Int> =
        quickXplainUnsatCore(candidates, { subset ->
            solve(this, script(subset) + smtForm("check-sat")).status == "unsat"
        }, ::checkpoint)

    private fun model(requireProduction: Boolean = true): SmtSessionModel {
        if (requireProduction && !enabled(":produce-models")) fail("model production is disabled")
        val current = modelResult()
        return current.model ?: fail("the last result has no available model")
    }

    private fun enabled(key: String): Boolean = (options[key] as? SExpr.Atom)?.text == "true"
    private fun defaultOption(key: String): SExpr? = when (key) {
        in BOOLEAN_OPTIONS, ":produce-proofs" -> SExpr.Atom("false")
        in NUMERIC_OPTIONS -> SExpr.Atom("0")
        else -> null
    }
    private fun success() {
        if (enabled(":print-success")) channels.regular("success")
    }
    private fun invalidate() {
        result = null
        lastCheckAssumptions = null
        cachedUnsatCoreIndices = null
        cachedUnsatAssumptionIndices = null
        forgetQueries()
    }
    private fun clearObjective() {
        objectiveScopeLevel = -1
        objectiveSource = null
        objectiveTerm = null
    }
    private fun checkpoint() {
        if (cancellation.stoppedAfter()) throw CancellationException("SMT session interrupted")
    }
    override fun close() {
        incremental?.close()
        channels.close()
    }

    /** End an interrupted invocation while preserving any status already returned for the current context. */
    fun interrupt(reason: String) {
        if (result == null) {
            answer(SmtSessionResult("unknown", reasonUnknown = reason), note = reason)
        } else {
            comment(reason)
        }
        exited = true
    }

    /** Emit a solver observation on the current regular channel without adding a protocol response. */
    fun comment(text: String) {
        text.lineSequence().forEach { channels.regular(if (it.startsWith(';')) it else "; $it") }
    }

    /** Emit an invocation diagnostic on the currently selected diagnostic channel. */
    fun diagnose(text: String) = channels.diagnostic(text)
    private fun fail(message: String): Nothing = throw UnsupportedSmtException(message)
    private fun SExpr.SList.size(expected: Int) {
        if (items.size != expected) fail("${items.firstOrNull()?.smtText()} expects ${expected - 1} arguments")
    }
    private fun SExpr.SList.atom(index: Int): String =
        (items.getOrNull(index) as? SExpr.Atom)?.text ?: fail("expected a symbol")
    private fun SExpr.SList.keyword(index: Int): String = atom(index).takeIf { it.length > 1 && it.startsWith(':') }
        ?: fail("expected a keyword")
    private fun SExpr.SList.digits(index: Int): String {
        val text = atom(index)
        if (!isSmtNumeral(text)) fail("expected a nonnegative numeral")
        return text
    }
    private fun SExpr.SList.numeral(index: Int): Int =
        digits(index).toIntOrNull() ?: fail("stack count exceeds available resources")
    private fun SExpr.SList.nonNegativeLong(index: Int): Long =
        digits(index).toLongOrNull() ?: fail("numeral exceeds available range")

    /** Session entry points for solvers that consume the parsed source directly. */
    companion object {
        /** Declared logics whose theories [forIncremental] decides without its fallback solver. */
        val incrementalLogics: Set<String> get() = SmtLibIncrementalBackend.SUPPORTED_LOGICS

        /** Pass parsed snapshots to [solve], including the independent checks of recursive definitions. */
        fun forSnapshots(
            solve: (SmtSessionSnapshot) -> SmtSessionResult,
            respond: (String) -> Unit,
            cancellation: ExecutionControl = ExecutionControl.Never,
            diagnostic: (String) -> Unit = defaultSessionDiagnostic,
            openAppend: (String) -> SmtSessionSink = defaultSessionOpenAppend,
            version: String = "unknown",
            authors: String = "Eignex",
            checks: SmtCheckObserver = SmtCheckObserver.None,
        ): SmtLibSession = SmtLibSession(
            respond, cancellation, diagnostic, openAppend, version, authors, defaultSessionValidate, null, null, null,
            checks, enumerates = false,
        ) { _, commands ->
            solveSmtRecursiveCommands(commands, solve, cancellation)
        }

        /**
         * Run commands incrementally on a persistent [com.eignex.klause.theory.smt.SmtTermSession]
         * via the solver pipeline for supported ground EUF, linear arithmetic, and extensional array
         * scripts, objectives included, falling back to [fallbackSolve] for transcendental functions and products
         * the session cannot settle.
         *
         * With [enumerates] a check without an objective asks for all solutions, which only [fallbackSolve] goes
         * through.
         */
        fun forIncremental(
            fallbackSolve: (SmtSessionSnapshot) -> SmtSessionResult,
            respond: (String) -> Unit,
            cancellation: ExecutionControl = ExecutionControl.Never,
            diagnostic: (String) -> Unit = defaultSessionDiagnostic,
            openAppend: (String) -> SmtSessionSink = defaultSessionOpenAppend,
            version: String = "unknown",
            authors: String = "Eignex",
            queryControls: (() -> SmtIncrementalQueryControls)? = null,
            onIncrementalResult: ((SmtSessionResult) -> Unit)? = null,
            checks: SmtCheckObserver = SmtCheckObserver.None,
            enumerates: Boolean = false,
        ): SmtLibSession = forIncremental(
            SmtProbeLimits.Handoff, fallbackSolve, respond, cancellation, diagnostic, openAppend, version, authors,
            queryControls, onIncrementalResult, checks, enumerates,
        )

        internal fun forIncremental(
            handoffLimits: SmtProbeLimits,
            fallbackSolve: (SmtSessionSnapshot) -> SmtSessionResult,
            respond: (String) -> Unit,
            cancellation: ExecutionControl = ExecutionControl.Never,
            diagnostic: (String) -> Unit = defaultSessionDiagnostic,
            openAppend: (String) -> SmtSessionSink = defaultSessionOpenAppend,
            version: String = "unknown",
            authors: String = "Eignex",
            queryControls: (() -> SmtIncrementalQueryControls)? = null,
            onIncrementalResult: ((SmtSessionResult) -> Unit)? = null,
            checks: SmtCheckObserver = SmtCheckObserver.None,
            enumerates: Boolean = false,
        ): SmtLibSession = SmtLibSession(
            respond,
            cancellation,
            diagnostic,
            openAppend,
            version,
            authors,
            defaultSessionValidate,
            SmtLibIncrementalBackend(cancellation, handoffLimits),
            queryControls,
            onIncrementalResult,
            checks,
            enumerates,
        ) { session, commands ->
            // The session declined these very commands. The queries about a recursive definition are new to it.
            solveSmtRecursiveCommands(commands, { snapshot ->
                val native = if (snapshot.commands === commands || session.enumeratesModels) null
                else session.solveInSession(snapshot, handoffLimits)
                session.settle(native) { fallbackSolve(snapshot) }.result
            }, cancellation)
        }

        /**
         * Run a script that asks one question. A session takes a first turn on the commands, within a share of what
         * [queryControls] allow, and answers what it settles there. [solve] gets every other query, with the paused
         * session in its snapshot, whose document seats it as a portfolio worker. An answer of the session that goes
         * further than the one from [solve] replaces it.
         *
         * With [enumerates] a check without an objective asks for all solutions, and [solve] takes it alone.
         */
        fun forSingleQuery(
            solve: (SmtSessionSnapshot) -> SmtSessionResult,
            respond: (String) -> Unit,
            cancellation: ExecutionControl = ExecutionControl.Never,
            diagnostic: (String) -> Unit = defaultSessionDiagnostic,
            openAppend: (String) -> SmtSessionSink = defaultSessionOpenAppend,
            version: String = "unknown",
            authors: String = "Eignex",
            queryControls: (() -> SmtIncrementalQueryControls)? = null,
            onIncrementalResult: ((SmtSessionResult) -> Unit)? = null,
            checks: SmtCheckObserver = SmtCheckObserver.None,
            enumerates: Boolean = false,
        ): SmtLibSession = SmtLibSession(
            respond, cancellation, diagnostic, openAppend, version, authors, defaultSessionValidate, null,
            queryControls, onIncrementalResult, checks, enumerates,
        ) { session, commands ->
            // A script limit on work holds for one solve, and each query about a recursive definition is a new script.
            val whole = session.enumeratesModels || session.reproducibleResourceLimit > 0L
            solveSmtRecursiveCommands(commands, { snapshot ->
                if (whole || snapshot.commands !== commands) solve(snapshot) else session.solveOpened(snapshot, solve)
            }, cancellation)
        }

        private val TERM_COMMANDS = setOf("assert", "minimize", "maximize")
        private val BOOLEAN_OPTIONS = setOf(":print-success", ":produce-models", ":produce-assertions",
            ":produce-assignments", ":global-declarations", ":produce-unsat-cores", ":produce-unsat-assumptions")
        private val NUMERIC_OPTIONS = setOf(":random-seed", ":reproducible-resource-limit", ":verbosity")
        private val START_OPTIONS = BOOLEAN_OPTIONS - ":print-success" + setOf(":produce-proofs", ":random-seed")
    }
}

internal fun smtSessionError(message: String): String = "(error ${smtSessionString(message)})"

/** Render an S-expression without changing quoted symbols or string contents. */
fun SExpr.smtText(): String = renderSmtText(shareDagIfNeeded(this))

private fun renderSmtText(root: SExpr): String = buildString {
    val work = ArrayDeque<Any>()
    work.addLast(root)
    while (work.isNotEmpty()) {
        when (val item = work.removeLast()) {
            is String -> append(item)
            is SExpr.Atom -> append(item.text)
            is SExpr.SList -> {
                append('(')
                work.addLast(")")
                for (index in item.items.indices.reversed()) {
                    work.addLast(item.items[index])
                    if (index > 0) work.addLast(" ")
                }
            }
        }
    }
}

private val smtNonTermHeads = setOf(
    "declare-const", "declare-fun", "declare-sort", "declare-sort-parameter", "define-sort",
    "declare-datatype", "declare-datatypes", "set-logic", "set-info", "set-option",
    "check-sat", "get-model", "get-objectives", "get-assertions", "get-assignment",
    "get-unsat-core", "get-unsat-assumptions", "get-proof", "get-info", "get-option",
    "push", "pop", "reset", "reset-assertions", "exit", "echo",
    "model", "objectives",
)

private fun shareDagIfNeeded(root: SExpr): SExpr {
    val list = root as? SExpr.SList ?: return root
    val head = list.headText
    if (head != null && head in smtNonTermHeads) return root
    // Terms sit in the last operand, and a term list shares each element on its own.
    val size = when (head) {
        "assert", "minimize", "maximize", "check-sat-assuming", "get-value" -> 2
        "define-funs-rec" -> 3
        "define-const" -> 4
        "define-fun", "define-fun-rec" -> 5
        else -> return shareTermDag(root)
    }
    if (list.items.size != size) return root
    val terms = list.items.last()
    val shared = when (head) {
        "define-funs-rec", "check-sat-assuming", "get-value" -> shareEachTerm(terms as? SExpr.SList ?: return root)
        else -> shareTermDag(terms)
    }
    return if (shared === terms) root else SExpr.SList(list.items.dropLast(1) + shared)
}

private fun shareEachTerm(terms: SExpr.SList): SExpr.SList {
    var changed = false
    val updated = terms.items.map { term -> shareTermDag(term).also { if (it !== term) changed = true } }
    return if (changed) SExpr.SList(updated) else terms
}

private fun isShareableTermList(node: SExpr.SList): Boolean {
    if (node.items.isEmpty()) return false
    val first = node.items[0]
    if (first is SExpr.Atom && first.text in setOf("_", "as", "!", "let", "match", "forall", "exists")) {
        return false
    }
    return true
}

private fun hasNamedAttribute(annotation: SExpr.SList): Boolean {
    annotation.forEachAttribute { key, _ -> if (key == ":named") return true }
    return false
}

// Preserves DAG sharing of repeated SExpr.SList references in binder-free term positions using bottom-up `let`
// bindings so serialization stays linear in unique nodes instead of expanding shared subtrees exponentially.
private fun shareTermDag(root: SExpr): SExpr {
    if (root !is SExpr.SList) return root
    val counts = HashMap<SmtExpressionIdentity, Int>()
    val usedSymbols = HashSet<String>()
    var hasShared = false
    var hasNamedAnnotation = false

    // Count unique term-position occurrences; do not descend into shared subgraphs more than once.
    val seenOpaque = HashSet<SmtExpressionIdentity>()
    fun collectOpaqueSymbols(opaqueRoot: SExpr) {
        val opaque = ArrayDeque<SExpr>()
        opaque.addLast(opaqueRoot)
        while (opaque.isNotEmpty()) {
            when (val cur = opaque.removeLast()) {
                is SExpr.Atom -> usedSymbols.add(smtSymbol(cur.text))
                is SExpr.SList -> if (seenOpaque.add(SmtExpressionIdentity(cur))) {
                    for (item in cur.items) opaque.addLast(item)
                }
            }
        }
    }

    val stack = ArrayDeque<SExpr>()
    stack.addLast(root)
    while (stack.isNotEmpty()) {
        when (val node = stack.removeLast()) {
            is SExpr.Atom -> usedSymbols.add(smtSymbol(node.text))
            is SExpr.SList -> {
                val id = SmtExpressionIdentity(node)
                val prev = counts[id] ?: 0
                counts[id] = prev + 1
                if (prev >= 1) {
                    if (isShareableTermList(node)) hasShared = true
                    continue
                }
                val head = node.headText
                when {
                    head in setOf("let", "match", "forall", "exists", "_", "as") ||
                        (head == "!" && hasNamedAttribute(node)) -> {
                        if (head == "!") hasNamedAnnotation = true
                        // Collect symbols inside opaque forms to avoid fresh binder collisions,
                        // without lifting shared subterms across local binders or `:named` closedness boundaries.
                        collectOpaqueSymbols(node)
                    }
                    head == "!" -> if (node.items.size >= 2) {
                        stack.addLast(node.items[1])
                    }
                    else -> {
                        for (index in node.items.lastIndex downTo 1) {
                            stack.addLast(node.items[index])
                        }
                        if (node.items.isNotEmpty()) {
                            collectOpaqueSymbols(node.items[0])
                        }
                    }
                }
            }
        }
    }
    if (!hasShared && !hasNamedAnnotation) return root

    // Collect shared nodes in bottom-up topological order.
    val bindings = ArrayList<Pair<String, SExpr>>()
    val assigned = HashMap<SmtExpressionIdentity, SExpr.Atom>()
    val memo = HashMap<SmtExpressionIdentity, SExpr>()
    var nextId = 0
    fun freshName(): String {
        while (true) {
            val candidate = "klause_let_${nextId++}"
            if (usedSymbols.add(candidate)) return candidate
        }
    }

    val rewriteStack = ArrayDeque<Pair<SExpr, Boolean>>()
    val rewriteValues = ArrayDeque<SExpr>()
    rewriteStack.addLast(root to false)
    while (rewriteStack.isNotEmpty()) {
        val (node, combine) = rewriteStack.removeLast()
        if (node !is SExpr.SList) {
            rewriteValues.addLast(node)
            continue
        }
        val id = SmtExpressionIdentity(node)
        if (!combine) {
            assigned[id]?.let {
                rewriteValues.addLast(it)
                continue
            }
            memo[id]?.let {
                rewriteValues.addLast(it)
                continue
            }
            val head = node.headText
            if (head in setOf("let", "match", "forall", "exists", "_", "as")) {
                rewriteValues.addLast(node)
                continue
            }
            if (head == "!" && node.items.size >= 2) {
                if (hasNamedAttribute(node)) {
                    // Share any DAG strictly inside the `:named` body so the named term remains closed.
                    val inner = shareTermDag(node.items[1])
                    val rebuilt = if (inner === node.items[1]) node else SExpr.SList(
                        listOf(node.items[0], inner) + node.items.drop(2),
                    )
                    memo[id] = rebuilt
                    rewriteValues.addLast(rebuilt)
                } else {
                    rewriteStack.addLast(node to true)
                    rewriteStack.addLast(node.items[1] to false)
                }
                continue
            }
            rewriteStack.addLast(node to true)
            for (index in node.items.lastIndex downTo 1) {
                rewriteStack.addLast(node.items[index] to false)
            }
        } else {
            val head = node.headText
            val rebuilt = if (head == "!" && node.items.size >= 2) {
                val body = rewriteValues.removeLast()
                if (body === node.items[1]) node else SExpr.SList(
                    listOf(node.items[0], body) + node.items.drop(2),
                )
            } else {
                val childCount = node.items.size - 1
                val children = ArrayList<SExpr>(node.items.size)
                children.add(node.items[0])
                val popped = ArrayList<SExpr>(childCount)
                repeat(childCount) { popped.add(rewriteValues.removeLast()) }
                var changed = false
                for (index in childCount - 1 downTo 0) {
                    val child = popped[index]
                    if (child !== node.items[childCount - index]) changed = true
                    children.add(child)
                }
                if (changed) SExpr.SList(children) else node
            }
            val shouldShare = node !== root &&
                (counts[id] ?: 0) >= 2 &&
                isShareableTermList(node)
            if (shouldShare) {
                val name = freshName()
                val atom = SExpr.Atom(name)
                bindings.add(name to rebuilt)
                assigned[id] = atom
                rewriteValues.addLast(atom)
            } else {
                memo[id] = rebuilt
                rewriteValues.addLast(rebuilt)
            }
        }
    }
    var result = rewriteValues.single()
    for (index in bindings.lastIndex downTo 0) {
        val (name, expr) = bindings[index]
        result = SExpr.SList(
            listOf(
                SExpr.Atom("let"),
                SExpr.SList(listOf(SExpr.SList(listOf(SExpr.Atom(name), expr)))),
                result,
            ),
        )
    }
    return result
}

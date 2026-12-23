package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.solver.pipeline.SmtIncrementalQueryControls
import com.eignex.klause.util.ExecutionControl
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
    private val solve: (List<SExpr.SList>) -> SmtSessionResult,
) : AutoCloseable {
    /** Supply each active assertion snapshot to a text-based solver. */
    constructor(
        solve: (String) -> SmtSessionResult,
        respond: (String) -> Unit,
        cancellation: ExecutionControl = ExecutionControl.Never,
        diagnostic: (String) -> Unit = {},
        openAppend: (String) -> SmtSessionSink = {
            throw UnsupportedSmtException("no append destination is configured")
        },
        version: String = "unknown",
        authors: String = "Eignex",
        validate: (List<SExpr>, ExecutionControl) -> Unit = defaultSessionValidate,
    ) : this(respond, cancellation, diagnostic, openAppend, version, authors, validate, null, null, null, { commands ->
        solve(commands.joinToString("\n") { it.smtText() })
    })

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
        val commandName = (((expression as? SExpr.SList)?.items?.firstOrNull()) as? SExpr.Atom)?.text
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
                    logic = command
                    incremental?.onSetLogic(command.atom(1))
                    started = true
                    success()
                }
                "set-option" -> setOption(command)
                "get-option" -> {
                    command.size(2)
                    val key = command.keyword(1)
                    val value = when (key) {
                        ":regular-output-channel" -> SExpr.Atom(smtSessionString(channels.name(false)))
                        ":diagnostic-output-channel" -> SExpr.Atom(smtSessionString(channels.name(true)))
                        ":interactive-mode" -> options[":produce-assertions"] ?: defaultOption(":produce-assertions")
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
                "define-fun", "define-fun-rec", "define-funs-rec", "declare-datatype", "declare-datatypes" -> {
                    addCommand(command)
                    started = true
                    invalidate()
                    success()
                }
                "assert", "minimize", "maximize" -> {
                    command.size(2)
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
                    var committed = false
                    try {
                        repeat(count) {
                            checkpoint()
                            scopes += Scope(scopeMark = mark)
                        }
                        committed = true
                    } finally {
                        if (!committed) while (scopes.size > previousSize) scopes.removeAt(scopes.lastIndex)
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
                        if (!enabled(":global-declarations")) {
                            sessionScope.rollback(requireNotNull(poppedFirst.scopeMark))
                            if (objectiveScopeLevel >= scopes.size) {
                                objectiveScopeLevel = -1
                                objectiveSource = null
                                objectiveTerm = null
                            }
                        } else if (objectiveScopeLevel >= scopes.size) {
                            objectiveScopeLevel = -1
                            objectiveSource = null
                            objectiveTerm = null
                            sessionScope.clearObjectiveSeen()
                        }
                        incremental?.onPop(count, enabled(":global-declarations"))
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
                    objectiveScopeLevel = -1
                    objectiveSource = null
                    objectiveTerm = null
                    if (globalDeclarations) sessionScope.clearObjectiveSeen() else sessionScope = newSessionScope()
                    incremental?.onResetAssertions(globalDeclarations)
                    invalidate()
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
                    objectiveScopeLevel = -1
                    objectiveSource = null
                    objectiveTerm = null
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
                result = SmtSessionResult("unknown", reasonUnknown = error.message ?: "representation declined")
                channels.regular("unknown")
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
            result = SmtSessionResult("unknown", reasonUnknown = "interrupted")
            channels.regular("unknown")
            exited = true
        } else throw error
    }

    private fun commands(limit: Int = scopes.size): List<SExpr.SList> = buildList {
        logic?.let(::add)
        for (index in 0 until limit) scopes[index].entries.forEach { add(it.command) }
    }
    private fun assertions(): List<SExpr> = scopes.flatMap { scope ->
        scope.entries.mapNotNull { it.assertionSource }
    }
    private fun addCommand(command: SExpr.SList) {
        val head = command.atom(0)
        val mark = sessionScope.mark()
        var committed = false
        val prepared = try {
            prepareSmtSessionCommand(sessionScope, command, cancellation).also { committed = true }
        } finally {
            if (!committed) sessionScope.rollback(mark)
        }
        prepared.forEachIndexed { index, normalized ->
            val named = index != prepared.lastIndex
            val assertion = command.items.getOrNull(1)?.takeIf { head == "assert" && !named }
            val assertionName = assertion?.let(::topLevelAssertionName)
            val global = enabled(":global-declarations") && (named || head !in setOf("assert", "minimize", "maximize"))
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
    private fun newSessionScope(): SmtLibScope = SmtLibScope(cancellation, retainTerms = false)

    private fun setOption(command: SExpr.SList) {
        command.size(3)
        val original = command.keyword(1)
        val key = if (original == ":interactive-mode") ":produce-assertions" else original
        if (key in START_OPTIONS && started) fail("$key may be set only in start mode")
        when (key) {
            ":print-success", ":produce-models", ":produce-assertions",
            ":produce-assignments", ":global-declarations",
            ":produce-unsat-cores", ":produce-unsat-assumptions" -> {
                if (command.atom(2) !in setOf("true", "false")) fail("$key expects a Boolean")
                options[key] = command.items[2]
                success()
            }
            ":random-seed", ":reproducible-resource-limit", ":verbosity" -> {
                command.nonNegativeLong(2)
                options[key] = command.items[2]
                success()
            }
            ":regular-output-channel", ":diagnostic-output-channel" -> {
                val destination = smtSessionStringValue(command.items[2])
                channels.select(destination, key == ":diagnostic-output-channel")
                success()
            }
            else -> channels.regular("unsupported")
        }
    }

    private fun getInfo(command: SExpr.SList) {
        command.size(2)
        val key = command.keyword(1)
        if (key == ":all-statistics") {
            val current = result ?: fail("no check-sat result is available")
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
                val current = result ?: fail("no check-sat result is available")
                if (current.status != "unknown") fail("the last result was not unknown")
                current.reasonUnknown?.let(::smtSessionString) ?: "incomplete"
            }
            else -> null
        }
        channels.regular(value?.let { "($key $it)" } ?: "unsupported")
    }

    private fun check(command: SExpr.SList, head: String) {
        command.size(if (head == "check-sat") 1 else 2)
        val assumptions = if (head == "check-sat") emptyList() else
            (command.items[1] as? SExpr.SList)?.items ?: fail("expected assumption formulas")
        val mark = sessionScope.mark()
        val global = enabled(":global-declarations")
        val target = declarationScope(global)
        val previousEntries = target.entries.size
        var committed = false
        var checkAssumptions: List<Pair<SExpr, SExpr>>? = null
        val solved = try {
            val prepared = if (head == "check-sat") {
                null
            } else {
                prepareSmtSessionQueries(sessionScope, assumptions, cancellation).also { queries ->
                    for (term in queries.terms) {
                        if (sessionScope.termSort(term) != SmtSort.Bool) {
                            fail("source symbol or expression sort is invalid in its lexical scope")
                        }
                    }
                }
            }
            if (head == "check-sat-assuming") {
                checkAssumptions = assumptions.zip(prepared!!.terms)
            }
            if (prepared != null && prepared.definitions.isNotEmpty()) {
                target.entries += prepared.definitions.map { Entry(it, global, named = true) }
            }
            val incrementalOutcome = if (incremental != null && objectiveSource == null && isDefaultValidator()) {
                val controls = incrementalQueryControls?.invoke() ?: SmtIncrementalQueryControls()
                incremental.checkSat(
                    assumptions = prepared?.terms.orEmpty(),
                    extraDefinitions = prepared?.definitions.orEmpty(),
                    globalDefinitions = global,
                    sourceCommands = commands(),
                    reproducibleResourceLimit = reproducibleResourceLimit,
                    minimizeCore = enabled(":produce-unsat-cores") || enabled(":produce-unsat-assumptions"),
                    controls = controls,
                )
            } else {
                null
            }
            if (incrementalOutcome != null) {
                committed = true
                onIncrementalResult?.invoke(incrementalOutcome.result)
                incrementalOutcome
            } else {
                val source = if (prepared == null || prepared.terms.isEmpty()) {
                    commands()
                } else {
                    commands() + prepared.terms.map { SExpr.SList(listOf(SExpr.Atom("assert"), it)) }
                }
                if (!isDefaultValidator()) validate(source, cancellation)
                val fallback = solve(source + SExpr.SList(listOf(SExpr.Atom("check-sat"))))
                    .also { committed = true }
                if (prepared != null && prepared.definitions.isNotEmpty()) {
                    for (definition in prepared.definitions) {
                        incremental?.onCommand(definition, global, assertionName = null)
                    }
                }
                IncrementalCheckOutcome(fallback, unsatCoreNames = null, unsatAssumptionIndices = null)
            }
        } finally {
            if (!committed) {
                while (target.entries.size > previousEntries) target.entries.removeAt(target.entries.lastIndex)
                sessionScope.rollback(mark)
            }
        }
        result = solved.result
        lastCheckAssumptions = checkAssumptions
        cachedUnsatCoreIndices = solved.unsatCoreNames?.let { names ->
            val activeEntries = scopes.flatMap { it.entries }
            val wanted = names.toHashSet()
            activeEntries.indices.filter { activeEntries[it].assertionName in wanted }
        }
        cachedUnsatAssumptionIndices = solved.unsatAssumptionIndices
        queryDefinitions.clear()
        started = true
        channels.regular(solved.result.status)
        solved.result.observations.forEach(::comment)
        if (cancellation()) {
            // Printing a model the check already holds needs no solving time.
            expired = true
            exited = solved.result.model == null
        }
    }

    private fun getValue(command: SExpr.SList) {
        command.size(2)
        val terms = command.items[1] as? SExpr.SList ?: fail("get-value expects a term list")
        if (terms.items.isEmpty()) fail("get-value expects at least one term")
        val current = model()
        val abstracts = current.abstractValues()
        val mark = sessionScope.mark()
        var committed = false
        val prepared: SmtSessionQueries
        val pairs: List<String>
        try {
            prepared = sessionScope.withModelValues(abstracts) {
                prepareSmtSessionQueries(sessionScope, terms.items, cancellation)
            }
            val definitions = queryDefinitions + prepared.definitions
            pairs = prepared.terms.mapIndexed { index, term ->
                "(${terms.items[index].smtText()} ${current.evaluate(withQueryDefinitions(term, definitions))})"
            }
            committed = true
        } finally {
            if (!committed) sessionScope.rollback(mark)
        }
        addQueryDefinitions(prepared.definitions)
        queryDefinitions += prepared.definitions
        channels.regular(pairs.joinToString(" ", "(", ")"))
    }

    private fun addQueryDefinitions(definitions: List<SExpr.SList>) {
        val global = enabled(":global-declarations")
        declarationScope(global).entries += definitions.map { Entry(it, global, named = true) }
    }

    private fun getAssignment(command: SExpr.SList) {
        command.size(1)
        if (!enabled(":produce-assignments")) fail("assignment production is disabled")
        val current = model(requireProduction = false)
        val labels = scopes.flatMap { scope -> scope.entries.filter { it.named }.map { it.command } }
        val pairs = labels.mapNotNull { definition ->
            val name = definition.items[1]
            if (definition.items[3] == SExpr.Atom("Bool")) {
                "(${name.smtText()} ${current.evaluate(withQueryDefinitions(name, queryDefinitions))})"
            } else null
        }
        channels.regular(pairs.joinToString(" ", "(", ")"))
    }

    private fun getObjectives(command: SExpr.SList) {
        command.size(1)
        val current = result ?: fail("no check-sat result is available")
        if (current.status == "unsat") fail("the last result was unsat")
        val objective = objectiveSource
        if (objective == null) {
            channels.regular("(objectives)")
            return
        }
        val value = current.objectiveValue ?: current.model?.let { model ->
            val term = objectiveTerm ?: objective
            model.evaluate(withQueryDefinitions(term, queryDefinitions))
        } ?: fail("the last result has no available objective value")
        channels.regular("(objectives (${objective.smtText()} $value))")
    }

    private fun getUnsatCore(command: SExpr.SList) {
        command.size(1)
        if (!enabled(":produce-unsat-cores")) fail(":produce-unsat-cores is disabled")
        val current = result ?: fail("no check-sat result is available")
        if (current.status != "unsat") fail("the last result was not unsat")
        val entries = scopes.flatMap { it.entries }
        val selected = cachedUnsatCoreIndices ?: computeUnsatCoreIndices(entries).also {
            cachedUnsatCoreIndices = it
        }
        channels.regular(selected.joinToString(" ", "(", ")") { requireNotNull(entries[it].assertionName) })
    }

    private fun getUnsatAssumptions(command: SExpr.SList) {
        command.size(1)
        if (!enabled(":produce-unsat-assumptions")) fail(":produce-unsat-assumptions is disabled")
        val current = result ?: fail("no check-sat result is available")
        if (current.status != "unsat") fail("the last result was not unsat")
        val assumptions = lastCheckAssumptions ?: fail("the last check was not check-sat-assuming")
        val selected = cachedUnsatAssumptionIndices ?: computeUnsatAssumptionIndices(assumptions).also {
            cachedUnsatAssumptionIndices = it
        }
        channels.regular(selected.joinToString(" ", "(", ")") { assumptions[it].first.smtText() })
    }

    private fun computeUnsatCoreIndices(entries: List<Entry>): List<Int> {
        val candidates = entries.indices.filter { entries[it].assertionName != null }
        val activeAssumptions = lastCheckAssumptions?.let { all ->
            val indices = cachedUnsatAssumptionIndices ?: all.indices.toList()
            indices.map { SExpr.SList(listOf(SExpr.Atom("assert"), all[it].second)) }
        }.orEmpty()
        return quickXplainUnsatCore(
            candidates = candidates,
            isUnsat = { subset ->
                val active = subset.toHashSet()
                val snapshot = buildList {
                    logic?.let(::add)
                    entries.forEachIndexed { index, entry ->
                        if (entry.assertionName != null && index !in active) return@forEachIndexed
                        val head = (entry.command.items.firstOrNull() as? SExpr.Atom)?.text
                        if (head in setOf("minimize", "maximize") && !containsPartialLog(entry.command.items[1])) {
                            return@forEachIndexed
                        }
                        add(entry.command)
                    }
                    addAll(activeAssumptions)
                    add(SExpr.SList(listOf(SExpr.Atom("check-sat"))))
                }
                solve(snapshot).status == "unsat"
            },
            checkpoint = ::checkpoint,
        )
    }

    private fun computeUnsatAssumptionIndices(assumptions: List<Pair<SExpr, SExpr>>): List<Int> {
        val entries = scopes.flatMap { it.entries }
        val activeCore = cachedUnsatCoreIndices?.toHashSet()
        val base = buildList {
            logic?.let(::add)
            entries.forEachIndexed { index, entry ->
                if (activeCore != null && entry.assertionName != null && index !in activeCore) return@forEachIndexed
                val head = (entry.command.items.firstOrNull() as? SExpr.Atom)?.text
                if (head in setOf("minimize", "maximize") && !containsPartialLog(entry.command.items[1])) {
                    return@forEachIndexed
                }
                add(entry.command)
            }
        }
        return quickXplainUnsatCore(
            candidates = assumptions.indices.toList(),
            isUnsat = { subset ->
                val snapshot = buildList {
                    addAll(base)
                    for (index in subset) add(SExpr.SList(listOf(SExpr.Atom("assert"), assumptions[index].second)))
                    add(SExpr.SList(listOf(SExpr.Atom("check-sat"))))
                }
                solve(snapshot).status == "unsat"
            },
            checkpoint = ::checkpoint,
        )
    }

    private fun model(requireProduction: Boolean = true): SmtSessionModel {
        if (requireProduction && !enabled(":produce-models")) fail("model production is disabled")
        val current = result ?: fail("no check-sat result is available")
        if (current.status == "unsat") fail("the last result was unsat")
        return current.model ?: fail("the last result has no available model")
    }

    private fun enabled(key: String): Boolean = (options[key] ?: defaultOption(key)) == SExpr.Atom("true")
    private fun defaultOption(key: String): SExpr? = when (key) {
        ":print-success", ":produce-models", ":produce-assertions", ":global-declarations", ":produce-proofs",
        ":produce-unsat-cores", ":produce-unsat-assumptions",
        ":produce-assignments", ":interactive-mode" -> SExpr.Atom("false")
        ":random-seed", ":reproducible-resource-limit", ":verbosity" -> SExpr.Atom("0")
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
        queryDefinitions.clear()
    }
    private fun withQueryDefinitions(term: SExpr, definitions: List<SExpr.SList>): SExpr {
        var wrapped = term
        for (definition in definitions.asReversed()) {
            val binding = SExpr.SList(listOf(definition.items[1], definition.items[4]))
            wrapped = SExpr.SList(listOf(SExpr.Atom("let"), SExpr.SList(listOf(binding)), wrapped))
        }
        return wrapped
    }
    private fun checkpoint() {
        cancellation.charge(1)
        if (cancellation()) throw CancellationException("SMT session interrupted")
    }
    override fun close() {
        incremental?.close()
        channels.close()
    }

    /** End an interrupted invocation while preserving any status already returned for the current context. */
    fun interrupt(reason: String) {
        if (result == null) {
            result = SmtSessionResult("unknown", reasonUnknown = reason)
            channels.regular("unknown")
        }
        comment(reason)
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
    private fun SExpr.SList.numeral(index: Int): Int {
        val text = atom(index)
        if (text.isEmpty() || text.any { it !in '0'..'9' } || (text.length > 1 && text[0] == '0')) {
            fail("expected a nonnegative numeral")
        }
        return text.toIntOrNull() ?: fail("stack count exceeds available resources")
    }
    private fun SExpr.SList.nonNegativeLong(index: Int): Long {
        val text = atom(index)
        if (text.isEmpty() || text.any { it !in '0'..'9' } || (text.length > 1 && text[0] == '0')) {
            fail("expected a nonnegative numeral")
        }
        return text.toLongOrNull() ?: fail("numeral exceeds available range")
    }

    /** Session entry points for solvers that consume the parsed source directly. */
    companion object {
        /** Pass parsed snapshots to [solve], including the independent checks of recursive definitions. */
        fun forSnapshots(
            solve: (SmtSessionSnapshot) -> SmtSessionResult,
            respond: (String) -> Unit,
            cancellation: ExecutionControl = ExecutionControl.Never,
            diagnostic: (String) -> Unit = {},
            openAppend: (String) -> SmtSessionSink = {
                throw UnsupportedSmtException("no append destination is configured")
            },
            version: String = "unknown",
            authors: String = "Eignex",
        ): SmtLibSession = SmtLibSession(
            respond, cancellation, diagnostic, openAppend, version, authors, defaultSessionValidate, null, null, null,
        ) { commands ->
            solveSmtRecursiveCommands(commands, solve, cancellation)
        }

        /**
         * Run commands incrementally on a persistent [com.eignex.klause.solver.pipeline.SmtTermSession]
         * via the solver pipeline for supported ground EUF, linear arithmetic, and extensional array
         * scripts, falling back to [fallbackSolve] for unsupported logics, optimization, nonlinear,
         * or recursive scripts.
         */
        fun forIncremental(
            fallbackSolve: (SmtSessionSnapshot) -> SmtSessionResult,
            respond: (String) -> Unit,
            cancellation: ExecutionControl = ExecutionControl.Never,
            diagnostic: (String) -> Unit = {},
            openAppend: (String) -> SmtSessionSink = {
                throw UnsupportedSmtException("no append destination is configured")
            },
            version: String = "unknown",
            authors: String = "Eignex",
            queryControls: (() -> SmtIncrementalQueryControls)? = null,
            onIncrementalResult: ((SmtSessionResult) -> Unit)? = null,
        ): SmtLibSession = SmtLibSession(
            respond,
            cancellation,
            diagnostic,
            openAppend,
            version,
            authors,
            defaultSessionValidate,
            SmtLibIncrementalBackend(cancellation),
            queryControls,
            onIncrementalResult,
        ) { commands ->
            solveSmtRecursiveCommands(commands, fallbackSolve, cancellation)
        }

        private val START_OPTIONS = setOf(":produce-models", ":produce-assertions", ":produce-assignments",
            ":global-declarations", ":random-seed",
            ":produce-proofs", ":produce-unsat-cores", ":produce-unsat-assumptions")
    }
}

internal fun smtSessionSymbol(text: String): String =
    if (text.startsWith('|') && text.endsWith('|')) text.drop(1).dropLast(1) else text
internal fun smtSessionError(message: String): String = "(error ${smtSessionString(message)})"

/** Render an S-expression without changing quoted symbols or string contents. */
fun SExpr.smtText(): String = buildString {
    val work = ArrayDeque<Any>()
    work.addLast(this@smtText)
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

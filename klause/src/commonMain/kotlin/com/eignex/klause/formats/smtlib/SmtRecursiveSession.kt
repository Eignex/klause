package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.saturatedMul

/**
 * Solve recursive equations by necessary instances and independently checked total interpretations.
 * [candidateLimit] caps the tried interpretations; null tries every one until [cancellation] fires.
 */
fun solveSmtRecursiveSession(
    text: String,
    solve: (String) -> SmtSessionResult,
    cancellation: ExecutionControl = ExecutionControl.Never,
    candidateLimit: Int? = null,
): SmtSessionResult {
    val commands = SExprReader(text).readAll().map {
        it as? SExpr.SList
            ?: throw UnsupportedSmtException("expected a command")
    }
    return solveSmtRecursiveCommands(commands, { snapshot ->
        solve(if (snapshot.commands === commands) text
        else snapshot.commands.joinToString("\n", postfix = "\n") { it.smtText() })
    }, cancellation, candidateLimit)
}

internal fun solveSmtRecursiveCommands(
    commands: List<SExpr.SList>,
    solve: (SmtSessionSnapshot) -> SmtSessionResult,
    cancellation: ExecutionControl,
    candidateLimit: Int? = null,
): SmtSessionResult {
    if (commands.none {
            cancellation.polynomialSourceCheckpoint(1)
            it.recHead() in setOf("define-fun-rec", "define-funs-rec")
        }
    ) return solve(SmtSessionSnapshot(commands))
    val definitions = ArrayList<RecursiveDefinition>()
    val ordinary = ArrayList<SExpr.SList>()
    for (command in commands) {
        cancellation.polynomialSourceCheckpoint(1)
        when (command.recHead()) {
            "define-fun-rec" -> definitions += RecursiveDefinition(command.items.drop(1))
            "define-funs-rec" -> {
                val signatures = command.items[1] as SExpr.SList
                val bodies = command.items[2] as SExpr.SList
                for ((index, signature) in signatures.items.withIndex()) {
                    definitions += RecursiveDefinition((signature as SExpr.SList).items + bodies.items[index])
                }
            }
            "check-sat", "get-model", "get-value" -> Unit
            else -> ordinary += command
        }
    }
    if (definitions.isEmpty()) return solve(SmtSessionSnapshot(commands))
    val objective = ordinary.firstOrNull { it.recHead() in setOf("minimize", "maximize") }?.items?.get(1)
    fun witnessed(result: SmtSessionResult): SmtSessionResult {
        if (objective == null) return result
        val observations = result.observations.filterNot {
            it.startsWith("objective=") || it.startsWith("objectiveBound") || it.startsWith("optimizationStatus=")
        }.toMutableList()
        val value = try {
            result.model?.evaluate(objective)
        } catch (_: UnsupportedSmtException) {
            null
        }
        if (value != null) observations += "objective=${smtRationalValue(value, cancellation)?.rational ?: value}"
        observations += "optimizationStatus=best-found"
        return result.copy(observations = observations, objectiveValue = value ?: result.objectiveValue)
    }
    val names = definitions.map { it.name }.toSet()
    val used = HashSet<String>()
    for (command in commands) forEachSymbol(command, cancellation) { used += it }
    var freshIndex = 0
    fun fresh(): SExpr.Atom {
        while (true) {
            val name = "klause-recursive-${freshIndex++}"
            if (used.add(name)) return SExpr.Atom(name)
        }
    }
    fun script(forms: List<SExpr>): List<SExpr> = forms + recList("check-sat")
    fun replaceDefinitions(replacements: List<SExpr>): List<SExpr> {
        val forms = ArrayList<SExpr>()
        val byName = definitions.mapIndexed { index, definition -> definition.name to replacements[index] }.toMap()
        for (command in commands) {
            when (command.recHead()) {
                "define-fun-rec" -> forms += byName.getValue(smtSessionSymbol((command.items[1] as SExpr.Atom).text))
                "define-funs-rec" -> {
                    for (signature in (command.items[1] as SExpr.SList).items) {
                        val name = ((signature as SExpr.SList).items[0] as SExpr.Atom).text
                        forms += byName.getValue(smtSessionSymbol(name))
                    }
                }
                "check-sat", "get-model", "get-value" -> Unit
                else -> forms += command
            }
        }
        return forms
    }
    val declarations = definitions.map { definition ->
        recList("declare-fun", definition.rawName,
            SExpr.SList(definition.parameters.map { it.second }), definition.sort)
    }
    val sourceScope = smtSessionScope(replaceDefinitions(declarations), cancellation)
    val constructors = sourceScope.datatypes.operatorNames
    fun substitute(
        term: SExpr,
        replacements: Map<String, SExpr>,
        localSorts: Map<String, SmtSort> = emptyMap(),
    ): SExpr = substituteRecTerm(term, replacements, constructors, sourceScope, localSorts, cancellation)
    val necessary = ArrayList<SExpr>()
    necessary += replaceDefinitions(declarations)
    val applications = ArrayList<Pair<RecursiveDefinition, List<SExpr>>>()
    val byName = definitions.associateBy { it.name }
    for (assertion in ordinary.filter { it.recHead() == "assert" }) {
        val body = substitute(assertion.items[1], emptyMap())
        for (call in recursiveCalls(body, names, sourceScope, cancellation) { t, r, s -> substitute(t, r, s) }) {
            applications += byName.getValue(call.name) to call.arguments
        }
    }
    for (definition in definitions) {
        val arguments = definition.parameters.map { (_, sort) ->
            val literal = when (val type = sourceScope.sourceSort(sort)) {
                SmtSort.Bool -> SExpr.Atom("false")
                SmtSort.Int -> SExpr.Atom("0")
                SmtSort.Real -> SExpr.Atom("0.0")
                is SmtSort.BitVector -> recList("_", SExpr.Atom("bv0"), SExpr.Atom(type.width.toString()))
                is SmtSort.FloatingPoint -> recList(
                    "_",
                    SExpr.Atom("+zero"),
                    SExpr.Atom(type.exponentBits.toString()),
                    SExpr.Atom(type.significandBits.toString()),
                )
                SmtSort.RoundingMode -> SExpr.Atom("RNE")
                else -> sourceScope.datatypes.instance(type)?.constructors?.firstOrNull { it.fields.isEmpty() }
                    ?.let { recList("as", SExpr.Atom(it.name), sort) }
                    ?.takeIf { sourceScope.termSort(it) == type }
            }
            literal ?: fresh().also {
                val declaration = recList("declare-const", it, sort)
                necessary += declaration
                sourceScope.command(declaration)
            }
        }
        applications += definition to arguments
        val paramSorts = definition.parameters.associate { (name, sort) -> name to sourceScope.sourceSort(sort) }
        val paramBindings = definition.parameters.map { it.first }.zip(arguments).toMap()
        val body = substitute(definition.body, paramBindings, paramSorts)
        for (call in recursiveCalls(body, names, sourceScope, cancellation) { t, r, s -> substitute(t, r, s) }) {
            applications += byName.getValue(call.name) to call.arguments
        }
    }
    for ((definition, arguments) in applications.distinct()) {
        if (arguments.size != definition.parameters.size) {
            throw UnsupportedSmtException("wrong recursive function arity")
        }
        val application = if (arguments.isEmpty()) definition.rawName
        else SExpr.SList(listOf(definition.rawName) + arguments)
        if (sourceScope.termSort(application) == null) continue
        val paramSorts = definition.parameters.associate { (name, sort) -> name to sourceScope.sourceSort(sort) }
        necessary += recList("assert", recList("=", application,
            substitute(definition.body, definition.parameters.map { it.first }.zip(arguments).toMap(), paramSorts)))
    }
    val shares = SmtNodeShares(solve)

    // The certified total interpretation of a relaxation whose recursion is shown to terminate.
    fun terminating(relaxation: SmtSessionResult): SmtSessionResult? {
        if (relaxation.status == "sat" && relaxation.model != null) {
            val prelude = replaceDefinitions(declarations).filter { command ->
                (command as SExpr.SList).recHead() !in setOf("assert", "minimize", "maximize")
            }
            val ranking = definitions.associate { definition ->
                definition.name to
                    definition.parameters.indexOfFirst { it.second == SExpr.Atom("Int") }
            }
            if (ranking.values.all { it >= 0 }) {
                val proof = ArrayList<SExpr>()
                proof += prelude
                val badCalls = ArrayList<SExpr>()
                var suitable = true
                for (definition in definitions) {
                    val bindings = definition.parameters.associate { (name, sort) ->
                        name to fresh().also {
                            val declaration = recList("declare-const", it, sort)
                            proof += declaration
                            sourceScope.command(declaration)
                        }
                    }
                    val paramSorts = definition.parameters.associate { (name, sort) ->
                        name to sourceScope.sourceSort(sort)
                    }
                    val body = substitute(definition.body, bindings, paramSorts)
                    val calls = recursiveCalls(body, names, sourceScope, cancellation) { t, r, s ->
                        substitute(t, r, s)
                    }
                    val caller = bindings.getValue(definition.parameters[ranking.getValue(definition.name)].first)
                    for ((name, arguments, guards) in calls) {
                        val callee = arguments.getOrNull(ranking.getValue(name))
                        if (callee == null || (listOf(callee) + guards).any { containsRecName(it, names) }) {
                            suitable = false
                            break
                        }
                        val decreases = recList("and", recList(">=", caller, SExpr.Atom("0")),
                            recList(">=", callee, SExpr.Atom("0")), recList("<", callee, caller))
                        badCalls += SExpr.SList(listOf(SExpr.Atom("and")) + guards + recList("not", decreases))
                    }
                }
                proof += recList("assert", SExpr.SList(listOf(SExpr.Atom("or")) + badCalls))
                val wellSorted = try {
                    validateSmtSessionSource(proof, cancellation)
                    true
                } catch (_: UnsupportedSmtException) {
                    false
                }
                if (suitable && wellSorted && shares.solve(script(proof)).status == "unsat") {
                    val checked = relaxation.model.withRecursiveDefinitions(commands)
                    val assertions = ordinary.filter { it.recHead() == "assert" }.map { it.items[1] }
                    val accepted = checked != null && try {
                        assertions.all { checked.evaluate(it) == "true" }
                    } catch (_: UnsupportedSmtException) {
                        false
                    }
                    if (accepted) {
                        return witnessed(SmtSessionResult("sat", checked, observations = relaxation.observations,
                            statistics = relaxation.statistics, objectiveValue = relaxation.objectiveValue))
                    }
                }
            }
        }
        return null
    }

    fun candidateTerms(relaxation: SmtSessionResult): List<List<SExpr>> {
        val relaxedDefinitions = relaxation.model?.let {
            (SExprReader(it.render()).readAll().single() as SExpr.SList).items.map { it as SExpr.SList }
        }.orEmpty().associateBy { smtSessionSymbol((it.items[1] as SExpr.Atom).text) }
        return definitions.map { definition ->
            val relaxed = relaxedDefinitions[definition.name]
            val proposed = if (relaxed != null) {
                val formalPairs = (relaxed.items[2] as SExpr.SList).items.map { it as SExpr.SList }
                val formals = formalPairs.map { smtSessionSymbol((it.items[0] as SExpr.Atom).text) }
                val formalSorts = formalPairs.associate {
                    smtSessionSymbol((it.items[0] as SExpr.Atom).text) to sourceScope.sourceSort(it.items[1])
                }
                substitute(
                    relaxed.items[4],
                    formals.zip(definition.parameters.map { definition.parameterTerm(it.first) }).toMap(),
                    formalSorts,
                )
            } else null
            (definition.candidates(names) + listOfNotNull(proposed)).distinct()
        }
    }

    fun interpreted(terms: List<SExpr>): SmtSessionResult? {
        val interpretations = definitions.zip(terms) { definition, term -> definition.define(term) }
        val candidateCommands = replaceDefinitions(interpretations)
        val candidateSource = script(candidateCommands)
        val wellSorted = try {
            validateSmtSessionSource(candidateCommands, cancellation)
            true
        } catch (_: UnsupportedSmtException) {
            false
        }
        val candidate = if (wellSorted) shares.solve(candidateSource) else SmtSessionResult("unknown")
        if (candidate.status == "sat" && candidate.model != null) {
            val validation = ArrayList<SExpr>()
            validation += candidateCommands.filter {
                (it as SExpr.SList).recHead() !in setOf("minimize", "maximize")
            }
            val equalities = ArrayList<SExpr>()
            for (definition in definitions) {
                val arguments = definition.parameters.map { (_, sort) ->
                    fresh().also { validation += recList("declare-const", it, sort) }
                }
                val application = if (arguments.isEmpty()) definition.rawName
                else SExpr.SList(listOf(definition.rawName) + arguments)
                equalities += recList("=", application,
                    substitute(definition.body, definition.parameters.map { it.first }.zip(arguments).toMap()))
            }
            validation += recList("assert", recList("not", SExpr.SList(listOf(SExpr.Atom("and")) + equalities)))
            if (shares.solve(script(validation)).status == "unsat") {
                val chosen = interpretingDefinitions(candidateCommands, names, cancellation)
                return witnessed(candidate.copy(model = InterpretedRecursionModel(candidate.model, chosen)))
            }
        }
        return null
    }

    // One undecidable interpretation must not keep the others from being tried, so each solve gets a node share that
    // grows between rounds over the interpretations it left open.
    var relaxation: SmtSessionResult? = null
    var candidates = emptyList<List<SExpr>>()
    var open = emptyList<List<SExpr>>()
    var attempted = 0
    do {
        shares.grow()
        var untried = open.asSequence()
        if (relaxation == null) {
            val relaxed = shares.solve(script(necessary))
            if (relaxed.status == "unsat") return relaxed
            terminating(relaxed)?.let { return it }
            if (!shares.truncated) relaxation = relaxed
            val terms = candidateTerms(relaxed)
            if (terms != candidates) {
                candidates = terms
                untried = interpretationTuples(terms)
            }
        }
        val undecided = ArrayList<List<SExpr>>()
        for (terms in untried) {
            if (candidateLimit != null && attempted++ >= candidateLimit) break
            if (cancellation()) return SmtSessionResult("unknown", reasonUnknown = "cancelled")
            val before = shares.truncations
            interpreted(terms)?.let { return it }
            if (shares.truncations > before) undecided += terms
        }
        open = undecided
    } while (shares.truncated && !cancellation())
    return SmtSessionResult("unknown", reasonUnknown = "recursive-interpretation-incomplete")
}

private class SmtNodeShares(private val solver: (SmtSessionSnapshot) -> SmtSessionResult) {
    private var share = 0L
    var truncations = 0
        private set
    val truncated: Boolean get() = truncations > 0

    fun grow() {
        share = if (share == 0L) RECURSION_INITIAL_NODES else saturatedMul(share, RECURSION_NODE_GROWTH)
        truncations = 0
    }

    fun solve(commands: List<SExpr>): SmtSessionResult {
        val snapshot = SmtSessionSnapshot(commands, share)
        return solver(snapshot).also { if (it.status == "unknown" && snapshot.truncated) truncations++ }
    }
}

// One term per definition, with the last definition varying fastest.
private fun interpretationTuples(candidates: List<List<SExpr>>): Sequence<List<SExpr>> =
    candidates.fold(sequenceOf(emptyList())) { prefixes, terms ->
        prefixes.flatMap { prefix -> terms.asSequence().map { prefix + it } }
    }

private inline fun forEachSymbol(root: SExpr, cancellation: ExecutionControl, action: (String) -> Unit) {
    val pending = ArrayDeque<SExpr>()
    pending += root
    while (pending.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        when (val node = pending.removeLast()) {
            is SExpr.Atom -> action(smtSessionSymbol(node.text))
            is SExpr.SList -> pending.addAll(node.items)
        }
    }
}

// Without proven termination the source equations do not determine these functions, so the response states the
// interpretation that was checked.
private class InterpretedRecursionModel(
    private val checked: SmtSessionModel,
    private val interpretations: List<SExpr>,
) : SmtSessionModel by checked {
    override fun render(): String {
        val response = SExprReader(checked.render()).readAll().single() as SExpr.SList
        return SExpr.SList(response.items + interpretations).smtText()
    }
}

// A model term can only name symbols the model defines earlier, so helpers used by an interpretation precede it.
// Model definitions are monomorphic, which leaves out ranks over sort parameters.
private fun interpretingDefinitions(
    commands: List<SExpr>,
    names: Set<String>,
    cancellation: ExecutionControl,
): List<SExpr> {
    val source = normalizeSmtSourceCommands(commands, SmtLibScope(cancellation), cancellation).map { it as SExpr.SList }
    val sortParameters = source.filter { it.recHead() == "declare-sort-parameter" }
        .map { smtSessionSymbol((it.items[1] as SExpr.Atom).text) }.toSet()
    val needed = names.toMutableSet()
    val definitions = ArrayDeque<SExpr>()
    for (command in source.asReversed()) {
        cancellation.polynomialSourceCheckpoint(1)
        val definition = when (command.recHead()) {
            "define-fun" -> command
            "define-const" -> SExpr.SList(listOf(SExpr.Atom("define-fun"), command.items[1],
                SExpr.SList(emptyList()), command.items[2], command.items[3]))
            else -> continue
        }
        if (smtSessionSymbol((definition.items[1] as SExpr.Atom).text) !in needed) continue
        var polymorphic = false
        for (part in definition.items.subList(2, 4)) {
            forEachSymbol(part, cancellation) { if (it in sortParameters) polymorphic = true }
        }
        if (polymorphic) continue
        forEachSymbol(definition.items[4], cancellation) { needed += it }
        definitions.addFirst(definition)
    }
    return definitions
}

private data class RecursiveCall(val name: String, val arguments: List<SExpr>, val guards: List<SExpr>)

private fun recursiveCalls(
    body: SExpr,
    names: Set<String>,
    scope: SmtLibScope,
    cancellation: ExecutionControl,
    substitute: (SExpr, Map<String, SExpr>, Map<String, SmtSort>) -> SExpr,
): List<RecursiveCall> {
    val calls = ArrayList<RecursiveCall>()
    val work = ArrayDeque<Pair<SExpr, List<SExpr>>>()
    work += body to emptyList()
    while (work.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        val (term, guards) = work.removeLast()
        when (term) {
            is SExpr.Atom -> if (smtSessionSymbol(term.text) in names) {
                calls += RecursiveCall(smtSessionSymbol(term.text), emptyList(), guards)
            }
            is SExpr.SList -> {
                val head = term.recHead()
                when (head) {
                    "let" -> work += substitute(term, emptyMap(), emptyMap()) to guards
                    "!" -> work += term.items[1] to guards
                    "ite" -> {
                        work += term.items[1] to guards
                        work += term.items[2] to (guards + term.items[1])
                        work += term.items[3] to (guards + recList("not", term.items[1]))
                    }
                    "match" -> {
                        val scrutinee = term.items[1]
                        work += scrutinee to guards
                        val sort = scope.termSort(scrutinee)
                            ?: throw UnsupportedSmtException("invalid recursive match scrutinee")
                        val instance = scope.datatypes.instance(sort)
                            ?: throw UnsupportedSmtException("recursive match requires a datatype")
                        var remaining = guards
                        for (case in scope.datatypes.cases(sort, term.items[2])) {
                            val constructor = case.constructor?.let { instance.constructors[it] }
                            val bindings = case.variables.mapIndexed { index, name ->
                                name to if (constructor == null) scrutinee else
                                    recList(constructor.fields[index].name, scrutinee)
                            }.toMap()
                            val caseSorts = case.variables.mapIndexed { index, name ->
                                name to (constructor?.fields?.get(index)?.sort ?: sort)
                            }.toMap()
                            val condition = constructor?.let {
                                SExpr.SList(listOf(recList("_", SExpr.Atom("is"), SExpr.Atom(it.name)), scrutinee))
                            }
                            work += substitute(case.body, bindings, caseSorts) to
                                if (condition == null) remaining else remaining + condition
                            if (condition != null) remaining = remaining + recList("not", condition)
                        }
                    }
                    else -> {
                        val identifier = term.items.firstOrNull()
                        val qualified = identifier as? SExpr.SList
                        val rawName = if (head == "as") (term.items[1] as? SExpr.Atom)?.text
                        else if (qualified?.recHead() == "as") (qualified.items[1] as? SExpr.Atom)?.text else head
                        val name = rawName?.let(::smtSessionSymbol)
                        if (name != null && name in names) {
                            val arguments = if (head == "as") emptyList() else term.items.drop(1)
                            calls += RecursiveCall(name, arguments, guards)
                        }
                        if (head != "as" && head != "_") term.items.drop(1).forEach { work += it to guards }
                    }
                }
            }
        }
    }
    return calls
}

private fun containsRecName(term: SExpr, names: Set<String>): Boolean {
    val work = ArrayDeque<SExpr>()
    work += term
    while (work.isNotEmpty()) {
        when (val node = work.removeLast()) {
            is SExpr.Atom -> if (smtSessionSymbol(node.text) in names) return true
            is SExpr.SList -> work.addAll(node.items)
        }
    }
    return false
}

private data class RecursiveDefinition(val fields: List<SExpr>) {
    val rawName: SExpr.Atom get() = fields[0] as SExpr.Atom
    val name: String get() = smtSessionSymbol(rawName.text)
    val parameters: List<Pair<String, SExpr>> get() = (fields[1] as SExpr.SList).items.map {
        val pair = it as SExpr.SList
        smtSessionSymbol((pair.items[0] as SExpr.Atom).text) to pair.items[1]
    }
    val sort: SExpr get() = fields[2]
    val body: SExpr get() = fields[3]
    fun parameterTerm(name: String): SExpr.Atom = (fields[1] as SExpr.SList).items.first {
        smtSessionSymbol(((it as SExpr.SList).items[0] as SExpr.Atom).text) == name
    }.let { (it as SExpr.SList).items[0] as SExpr.Atom }
    fun define(candidate: SExpr): SExpr.SList =
        SExpr.SList(listOf(SExpr.Atom("define-fun")) + fields.take(3) + candidate)
    fun candidates(recursiveNames: Set<String>): List<SExpr> {
        val values = ArrayList<SExpr>()
        val scalar = (sort as? SExpr.Atom)?.text?.let(::smtSessionSymbol)
        when (scalar) {
            "Bool" -> values += listOf(SExpr.Atom("false"), SExpr.Atom("true"))
            "Int", "Real" -> values += listOf(SExpr.Atom("0"), SExpr.Atom("1"), recList("-", SExpr.Atom("1")))
            else -> {
                val word = sort as? SExpr.SList
                if (word?.recHead() == "_" && (word.items[1] as? SExpr.Atom)?.text == "BitVec") {
                    values += recList("_", SExpr.Atom("bv0"), word.items[2])
                    values += recList("_", SExpr.Atom("bv1"), word.items[2])
                }
            }
        }
        parameters.filter { it.second == sort }.forEach { values += parameterTerm(it.first) }
        val work = ArrayDeque<SExpr>()
        work += body
        while (work.isNotEmpty()) {
            val term = work.removeLast()
            if (term is SExpr.SList) {
                if (smtSessionSymbol(term.recHead()) == "ite") {
                    values += term.items[2]
                    values += term.items[3]
                }
                work.addAll(term.items.drop(1))
            }
        }
        fun containsRecursive(term: SExpr): Boolean {
            val pending = ArrayDeque<SExpr>()
            pending += term
            while (pending.isNotEmpty()) {
                when (val node = pending.removeLast()) {
                    is SExpr.Atom -> if (smtSessionSymbol(node.text) in recursiveNames) return true
                    is SExpr.SList -> pending.addAll(node.items)
                }
            }
            return false
        }
        val safe = values.filterNot(::containsRecursive).distinct().toMutableList()
        if (!containsRecursive(body)) safe += body
        return safe.distinct()
    }
}

private fun substituteRecTerm(
    root: SExpr,
    replacements: Map<String, SExpr>,
    constructors: Set<String>,
    sourceScope: SmtLibScope,
    localSorts: Map<String, SmtSort>,
    cancellation: ExecutionControl,
): SExpr {
    val exprSorts = HashMap<SmtExpressionIdentity, SmtSort>()
    sourceScope.termSort(root, localSorts, exprSorts)
    val work = ArrayDeque<RecursiveSubstitutionFrame>()
    val values = ArrayDeque<SExpr>()
    val symbols = HashSet<String>(constructors)
    val pending = ArrayDeque<SExpr>()
    pending += root
    pending.addAll(replacements.values)
    while (pending.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        when (val expression = pending.removeLast()) {
            is SExpr.Atom -> symbols += smtSessionSymbol(expression.text)
            is SExpr.SList -> pending.addAll(expression.items)
        }
    }
    var nextName = 0
    fun fresh(): SExpr.Atom {
        while (true) {
            val name = "klause-recursive-bound-${nextName++}"
            if (symbols.add(name)) return SExpr.Atom(name)
        }
    }
    work += RecursiveSubstitutionFrame.Evaluate(root, replacements)
    while (work.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        when (val frame = work.removeLast()) {
            is RecursiveSubstitutionFrame.Evaluate -> when (val term = frame.term) {
                is SExpr.Atom -> values += frame.environment[smtSessionSymbol(term.text)] ?: term
                is SExpr.SList -> if (term.recHead() == "let") {
                    val bindings = (term.items[1] as SExpr.SList).items.map { it as SExpr.SList }
                    val names = bindings.map { smtSessionSymbol((it.items[0] as SExpr.Atom).text) }
                    work += RecursiveSubstitutionFrame.Let(names, term.items[2], frame.environment)
                    for (binding in bindings.asReversed()) {
                        work += RecursiveSubstitutionFrame.Evaluate(binding.items[1], frame.environment)
                    }
                } else if (term.recHead() == "match") {
                    val cases = (term.items[2] as SExpr.SList).items.map { it as SExpr.SList }
                    val scrutineeConstructors = exprSorts[SmtExpressionIdentity(term.items[1])]
                        ?.let { sourceScope.datatypes.instance(it) }
                        ?.constructors?.map { smtSessionSymbol(it.name) }?.toSet() ?: constructors
                    work += RecursiveSubstitutionFrame.Combine(3)
                    work += RecursiveSubstitutionFrame.Combine(cases.size)
                    for (case in cases.asReversed()) {
                        val pattern = case.items[0]
                        val renamed = smtPatternVariables(pattern, scrutineeConstructors).associateWith { fresh() }
                        val newPattern = when (pattern) {
                            is SExpr.Atom -> renamed[smtSessionSymbol(pattern.text)] ?: pattern
                            is SExpr.SList -> SExpr.SList(listOf(pattern.items[0]) + pattern.items.drop(1).map {
                                renamed.getValue(smtSessionSymbol((it as SExpr.Atom).text))
                            })
                        }
                        work += RecursiveSubstitutionFrame.Combine(2)
                        work += RecursiveSubstitutionFrame.Evaluate(case.items[1], frame.environment + renamed)
                        work += RecursiveSubstitutionFrame.Literal(newPattern)
                    }
                    work += RecursiveSubstitutionFrame.Evaluate(term.items[1], frame.environment)
                    work += RecursiveSubstitutionFrame.Literal(term.items[0])
                } else {
                    work += RecursiveSubstitutionFrame.Combine(term.items.size)
                    for (child in term.items.asReversed()) {
                        work += RecursiveSubstitutionFrame.Evaluate(child, frame.environment)
                    }
                }
            }
            is RecursiveSubstitutionFrame.Combine ->
                values += SExpr.SList(List(frame.count) { values.removeLast() }.reversed())
            is RecursiveSubstitutionFrame.Literal -> values += frame.term
            is RecursiveSubstitutionFrame.Let -> {
                val arguments = List(frame.names.size) { values.removeLast() }.reversed()
                work += RecursiveSubstitutionFrame.Evaluate(frame.body,
                    frame.environment + frame.names.zip(arguments))
            }
        }
    }
    return values.single()
}

private sealed interface RecursiveSubstitutionFrame {
    data class Literal(val term: SExpr) : RecursiveSubstitutionFrame
    data class Evaluate(val term: SExpr, val environment: Map<String, SExpr>) : RecursiveSubstitutionFrame
    data class Combine(val count: Int) : RecursiveSubstitutionFrame
    data class Let(val names: List<String>, val body: SExpr, val environment: Map<String, SExpr>) :
        RecursiveSubstitutionFrame
}

private fun SExpr.SList.recHead(): String =
    (items.firstOrNull() as? SExpr.Atom)?.text.orEmpty()
private fun recList(head: String, vararg args: SExpr): SExpr.SList = SExpr.SList(listOf(SExpr.Atom(head)) + args)

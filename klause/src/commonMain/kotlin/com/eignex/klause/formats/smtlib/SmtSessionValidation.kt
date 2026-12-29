package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.ExecutionControl

internal fun validateSmtSessionSource(commands: List<SExpr>, control: ExecutionControl) {
    smtSessionScope(commands, control, retainTerms = false)
}

internal fun prepareSmtSessionCommand(
    scope: SmtLibScope,
    command: SExpr.SList,
    control: ExecutionControl,
): List<SExpr.SList> {
    if (command.headText in setOf("define-fun-rec", "define-funs-rec")) {
        return prepareRecursiveCommand(scope, command, control)
    }
    return normalizeSmtSourceCommands(listOf(command), scope, control).map { it as SExpr.SList }
}

private fun prepareRecursiveCommand(
    scope: SmtLibScope,
    command: SExpr.SList,
    control: ExecutionControl,
): List<SExpr.SList> {
    val fields = smtRecursiveFields(command)
    val used = sessionSymbols(listOf(command))
    var next = 0
    fun fresh() = SExpr.Atom(generateSequence { "klause-session-recursive-${next++}" }
        .first { !scope.hasGlobal(it) && used.add(it) })
    val labels = ArrayList<SExpr.SList>()
    val mark = scope.mark()
    val bodies = try {
        for (definition in fields) {
            normalizeSmtSourceCommands(listOf(recursiveDeclaration(definition)), scope, control)
        }
        fields.map { definition ->
            val wrapper = smtForm("define-fun", listOf(fresh()) + definition.drop(1))
            val normalized = normalizeSmtSourceCommands(listOf(wrapper), scope, control)
            labels += normalized.dropLast(1).map { it as SExpr.SList }
            (normalized.last() as SExpr.SList).items[4]
        }
    } finally {
        scope.rollback(mark)
    }
    val normalized = if ((command.items[0] as SExpr.Atom).text == "define-fun-rec") {
        SExpr.SList(command.items.take(4) + bodies.single())
    } else SExpr.SList(command.items.take(2) + SExpr.SList(bodies))
    val result = labels + normalized
    for (label in labels) {
        normalizeSmtSourceCommands(listOf(label), scope, control)
    }
    val normalizedFields = smtRecursiveFields(normalized)
    for (definition in normalizedFields) {
        normalizeSmtSourceCommands(listOf(recursiveDeclaration(definition)), scope, control)
    }
    val bodyMark = scope.mark()
    try {
        for (definition in normalizedFields) {
            val check = smtForm("define-fun", listOf(fresh()) + definition.drop(1))
            normalizeSmtSourceCommands(listOf(check), scope, control)
        }
    } finally {
        scope.rollback(bodyMark)
    }
    return result
}

// The name, parameters, sort and body of each recursive definition in a command.
internal fun smtRecursiveFields(command: SExpr.SList): List<List<SExpr>> = when (command.headText) {
    "define-fun-rec" -> {
        if (command.items.size != 5) throw UnsupportedSmtException("invalid recursive definition")
        listOf(command.items.drop(1))
    }
    "define-funs-rec" -> {
        if (command.items.size != 3) throw UnsupportedSmtException("invalid recursive definitions")
        val signatures = command.items[1] as? SExpr.SList
            ?: throw UnsupportedSmtException("expected recursive signatures")
        val bodies = command.items[2] as? SExpr.SList ?: throw UnsupportedSmtException("expected recursive bodies")
        if (signatures.items.isEmpty() || signatures.items.size != bodies.items.size) {
            throw UnsupportedSmtException("recursive signature/body count mismatch")
        }
        signatures.items.mapIndexed { index, signature ->
            val fields = (signature as? SExpr.SList)?.items
                ?: throw UnsupportedSmtException("invalid recursive signature")
            if (fields.size != 3) throw UnsupportedSmtException("invalid recursive signature")
            fields + bodies.items[index]
        }
    }
    else -> emptyList()
}

internal fun smtSessionScope(
    commands: List<SExpr>,
    control: ExecutionControl,
    retainTerms: Boolean = false,
    allowSolverSymbols: Boolean = false,
): SmtLibScope {
    val scope = SmtLibScope(control, allowSolverSymbols, retainTerms = retainTerms, retainDeclarations = true)
    var used: MutableSet<String>? = null
    var next = 0
    fun fresh(): SExpr.Atom {
        val names = used ?: sessionSymbols(commands).also { used = it }
        return SExpr.Atom(generateSequence { "klause-session-check-${next++}" }
            .first { !scope.hasGlobal(it) && names.add(it) })
    }
    for (expression in commands) {
        control.charge(1)
        val command = expression as? SExpr.SList ?: throw UnsupportedSmtException("expected a command")
        val head = command.headText
        if (head in setOf("check-sat", "check-sat-assuming", "get-model", "get-objectives", "exit")) continue
        val definitions = smtRecursiveFields(command)
        if (definitions.isEmpty()) {
            normalizeSmtSourceCommands(listOf(command), scope, control)
        } else {
            for (definition in definitions) {
                normalizeSmtSourceCommands(listOf(recursiveDeclaration(definition)), scope, control)
            }
            for (definition in definitions) {
                val check = smtForm("define-fun", listOf(fresh()) + definition.drop(1))
                normalizeSmtSourceCommands(listOf(check), scope, control)
            }
        }
    }
    return scope
}

private fun recursiveDeclaration(definition: List<SExpr>): SExpr.SList {
    val parameters = definition[1] as? SExpr.SList ?: smtUnsupported("expected recursive parameters")
    val sorts = parameters.items.map {
        val pair = it as? SExpr.SList ?: smtUnsupported("invalid recursive parameter")
        if (pair.items.size != 2) smtUnsupported("invalid recursive parameter")
        pair.items[1]
    }
    return smtForm("declare-fun", definition[0], SExpr.SList(sorts), definition[2])
}

internal data class SmtSessionQueries(val terms: List<SExpr>, val definitions: List<SExpr.SList>,
    val scope: SmtLibScope)

internal fun prepareSmtSessionQueries(
    commands: List<SExpr>,
    queries: List<SExpr>,
    control: ExecutionControl,
    abstractValues: Map<String, SmtSort> = emptyMap(),
): SmtSessionQueries {
    val scope = smtSessionScope(commands, control)
    abstractValues.forEach { (name, sort) -> scope.modelValue(name, sort) }
    return prepareSmtSessionQueries(scope, queries, control)
}

internal fun prepareSmtSessionQueries(
    scope: SmtLibScope,
    queries: List<SExpr>,
    control: ExecutionControl,
): SmtSessionQueries {
    val used = sessionSymbols(queries)
    val terms = ArrayList<SExpr>()
    val definitions = ArrayList<SExpr.SList>()
    var next = 0
    for (query in queries) {
        val name = generateSequence { "klause-session-query-${next++}" }
            .first { !scope.hasGlobal(it) && used.add(it) }
        val binding = SExpr.SList(listOf(SExpr.Atom(name), query))
        val wrapper = SExpr.SList(listOf(SExpr.Atom("assert"), SExpr.SList(listOf(SExpr.Atom("let"),
            SExpr.SList(listOf(binding)), SExpr.Atom("true")))))
        val normalized = normalizeSmtSourceCommands(listOf(wrapper), scope, control)
        definitions += normalized.dropLast(1).map { it as SExpr.SList }
        val assertion = normalized.last() as SExpr.SList
        val let = assertion.items[1] as SExpr.SList
        val bindings = let.items[1] as SExpr.SList
        terms += (bindings.items[0] as SExpr.SList).items[1]
    }
    return SmtSessionQueries(terms, definitions, scope)
}

internal fun smtWithDefinitions(term: SExpr, definitions: List<SExpr.SList>): SExpr =
    definitions.foldRight(term) { definition, wrapped ->
        val binding = SExpr.SList(listOf(definition.items[1], definition.items[4]))
        smtForm("let", SExpr.SList(listOf(binding)), wrapped)
    }

private fun sessionSymbols(expressions: List<SExpr>): MutableSet<String> {
    val names = HashSet<String>()
    expressions.forEachAtom({}) { names += smtSymbol(it.text) }
    return names
}

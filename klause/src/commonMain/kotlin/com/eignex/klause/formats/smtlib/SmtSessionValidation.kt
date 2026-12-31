package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.ExecutionControl
import kotlin.contracts.ExperimentalContracts
import kotlin.contracts.InvocationKind
import kotlin.contracts.contract

internal fun validateSmtSessionSource(commands: List<SExpr>, control: ExecutionControl) {
    smtSessionScope(commands, control)
}

internal fun SExpr.isRecursiveDefinition(): Boolean {
    val head = headText
    return head == "define-fun-rec" || head == "define-funs-rec"
}

internal fun prepareSmtSessionCommand(
    scope: SmtLibScope,
    command: SExpr.SList,
    control: ExecutionControl,
): List<SExpr.SList> {
    val fields = smtRecursiveFields(command)
    if (fields.isEmpty()) return normalizeSmtSourceCommands(listOf(command), scope, control)
    val fresh = scope.sessionNames("recursive", listOf(command))
    val labels = ArrayList<SExpr.SList>()
    val bodies = scope.scoped {
        scope.declareRecursive(fields, control)
        fields.map { definition ->
            val normalized = scope.checkBody(definition, fresh(), control)
            labels += normalized.dropLast(1)
            normalized.last().items[4]
        }
    }
    val normalized = if (command.headText == "define-fun-rec") {
        SExpr.SList(command.items.take(4) + bodies.single())
    } else SExpr.SList(command.items.take(2) + SExpr.SList(bodies))
    for (label in labels) normalizeSmtSourceCommands(listOf(label), scope, control)
    val definitions = smtRecursiveFields(normalized)
    scope.declareRecursive(definitions, control)
    scope.scoped { for (definition in definitions) scope.checkBody(definition, fresh(), control) }
    return labels + normalized
}

@OptIn(ExperimentalContracts::class)
internal inline fun <T> SmtLibScope.scoped(commitOnSuccess: Boolean = false, action: () -> T): T {
    contract { callsInPlace(action, InvocationKind.EXACTLY_ONCE) }
    val mark = mark()
    var committed = false
    try {
        return action().also { committed = commitOnSuccess }
    } finally {
        if (!committed) rollback(mark)
    }
}

private fun SmtLibScope.declareRecursive(definitions: List<List<SExpr>>, control: ExecutionControl) {
    for (definition in definitions) {
        normalizeSmtSourceCommands(listOf(recursiveDeclaration(definition)), this, control)
    }
}

private fun SmtLibScope.checkBody(fields: List<SExpr>, name: SExpr.Atom, control: ExecutionControl): List<SExpr.SList> =
    normalizeSmtSourceCommands(listOf(smtForm("define-fun", listOf(name) + fields.drop(1))), this, control)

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
    allowSolverSymbols: Boolean = false,
    trackUndo: Boolean = false,
): SmtLibScope {
    val scope = SmtLibScope(
        control,
        allowSolverSymbols,
        retainDeclarations = true,
        trackUndo = trackUndo,
    )
    val fresh = scope.sessionNames("check", commands)
    for (expression in commands) {
        control.charge(1)
        val command = expression as? SExpr.SList ?: throw UnsupportedSmtException("expected a command")
        val head = command.headText
        if (head in setOf("check-sat", "check-sat-assuming", "get-model", "get-objectives", "exit")) continue
        val definitions = smtRecursiveFields(command)
        if (definitions.isEmpty()) {
            normalizeSmtSourceCommands(listOf(command), scope, control)
        } else {
            scope.declareRecursive(definitions, control)
            for (definition in definitions) scope.checkBody(definition, fresh(), control)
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

internal class SmtSessionQueries(val terms: List<SExpr>, val definitions: List<SExpr.SList>) {
    companion object {
        val Empty = SmtSessionQueries(emptyList(), emptyList())
    }
}

internal fun prepareSmtSessionQueries(
    scope: SmtLibScope,
    queries: List<SExpr>,
    control: ExecutionControl,
): SmtSessionQueries {
    if (queries.isEmpty()) return SmtSessionQueries.Empty
    val fresh = scope.sessionNames("query", queries)
    val definitions = ArrayList<SExpr.SList>()
    val terms = queries.map { query ->
        val wrapper = smtForm("assert", smtLet(fresh(), query, SExpr.Atom("true")))
        val normalized = normalizeSmtSourceCommands(listOf(wrapper), scope, control)
        definitions += normalized.dropLast(1)
        val assertion = normalized.last()
        val let = assertion.items[1] as SExpr.SList
        val bindings = let.items[1] as SExpr.SList
        (bindings.items[0] as SExpr.SList).items[1]
    }
    return SmtSessionQueries(terms, definitions)
}

internal fun smtWithDefinitions(term: SExpr, definitions: List<SExpr.SList>): SExpr =
    definitions.foldRight(term) { definition, wrapped ->
        smtLet(definition.items[1], definition.items[4], wrapped)
    }

private fun smtLet(name: SExpr, value: SExpr, body: SExpr): SExpr.SList =
    smtForm("let", SExpr.SList(listOf(SExpr.SList(listOf(name, value)))), body)

private fun SmtLibScope.sessionNames(kind: String, expressions: List<SExpr>): () -> SExpr.Atom {
    var used: MutableSet<String>? = null
    var next = 0
    return {
        val names = used ?: HashSet<String>().also { set ->
            expressions.forEachAtom({}) { set += smtSymbol(it.text) }
            used = set
        }
        var name: String
        do {
            name = "klause-session-$kind-${next++}"
        } while (hasGlobal(name) || !names.add(name))
        SExpr.Atom(name)
    }
}

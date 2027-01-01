package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

internal inline fun SExpr.SList.forEachAttribute(visit: (String?, SExpr?) -> Unit) {
    var index = 2
    while (index < items.size) {
        val key = (items[index++] as? SExpr.Atom)?.text
        val value = items.getOrNull(index)?.takeUnless { it is SExpr.Atom && it.text.startsWith(':') }
        if (value != null) index++
        visit(key, value)
    }
}

// Explicit traversal frames and counted live names keep deeply nested binders and
// closedness checking within storage proportional to the active lexical scope.
internal fun normalizeSmtSourceCommands(
    commands: List<SExpr>,
    scope: SmtLibScope,
    cancellation: ExecutionControl,
): List<SExpr.SList> {
    val normalized = ArrayList<SExpr.SList>(commands.size)
    fun accept(command: SExpr) {
        if (!scope.command(command)) smtUnsupported("source symbol or expression sort is invalid in its lexical scope")
        normalized += command as SExpr.SList
    }
    for (command in commands) {
        val commandHead = command.headText
        if (commandHead == "set-info" || commandHead == "set-option") {
            accept(command)
            continue
        }
        val commandList = command as? SExpr.SList
        var commandExprSorts: Map<SmtExpressionIdentity, SmtSort>? = null
        val values = ArrayDeque<SExpr>()
        val bound = AnnotationWalk(cancellation)
        bound.walk(command, { values += it }) { node, frame ->
            val work = bound.work
            if (frame.combine) {
                var changed: MutableList<SExpr>? = null
                for (index in node.items.indices.reversed()) {
                    val child = values.removeLast()
                    if (child !== node.items[index]) {
                        if (changed == null) changed = node.items.toMutableList()
                        changed[index] = child
                    }
                }
                val combined = if (changed == null) node else SExpr.SList(changed)
                val items = combined.items
                if (combined.headText == "!") {
                    if (items.size < 3) smtUnsupported("annotated term requires at least one attribute")
                    val body = items[1]
                    combined.forEachAttribute { keyword, value ->
                        if (keyword?.startsWith(':') != true) smtUnsupported("expected an annotation keyword")
                        if (keyword == ":named") {
                            val label = value as? SExpr.Atom ?: smtUnsupported(":named requires a symbol")
                            if (!bound.isEmpty && freeSmtSymbols(body, scope, cancellation)
                                    .any { it in bound }) {
                                smtUnsupported(":named requires a closed term")
                            }
                            val sort = scope.defineClosedConstant(label, body)
                                ?: smtUnsupported(":named requires a fresh symbol and a closed well-sorted term")
                            normalized += smtConstant(label, smtSortSyntax(sort), body)
                        }
                    }
                    values += body
                } else values += combined
            } else {
                frame.combine = true
                work += frame
                val head = node.headText
                val bindingExpression = when (head) {
                    "let" -> node.items.getOrNull(1)
                    "define-fun", "define-fun-rec" -> node.items.getOrNull(2)
                    else -> null
                }
                val singleName = if (frame.pattern == null) annotationSingleBindingName(bindingExpression) else null
                val localNames = frame.pattern?.let {
                    smtPatternVariables(it, frame.matchConstructors ?: scope.datatypes.operatorNames)
                } ?: if (singleName != null || bindingExpression == null) emptySet() else {
                    annotationBindingNames(bindingExpression)
                }
                val childMatchConstructors = if (head == "match") {
                    val exprSorts = commandExprSorts ?: if (commandList != null &&
                        scope.datatypes.operatorNames.isNotEmpty()
                    ) {
                        annotationCommandExprSorts(commandList, scope).also { commandExprSorts = it }
                    } else {
                        emptyMap<SmtExpressionIdentity, SmtSort>().also { commandExprSorts = it }
                    }
                    node.items.getOrNull(1)?.let { exprSorts[SmtExpressionIdentity(it)] }
                        ?.let(scope.datatypes::constructorNames) ?: scope.datatypes.operatorNames
                } else {
                    null
                }
                for (index in node.items.indices.reversed()) {
                    val bodyIndex = when {
                        frame.pattern != null -> 1
                        head == "let" -> 2
                        else -> 4
                    }
                    val child = node.items[index]
                    val pattern = if (frame.matchCases) (child as? SExpr.SList)?.items?.firstOrNull() else null
                    val bindings = if (index == bodyIndex) localNames else emptySet()
                    val singleBinding = if (index == bodyIndex) singleName else null
                    work += if (child is SExpr.Atom && bindings.isEmpty() && singleBinding == null) child else {
                        AnnotationFrame(child, false, bindings,
                            matchCases = head == "match" && index == 2, pattern = pattern,
                            matchConstructors = if (head == "match" && index == 2) {
                                childMatchConstructors
                            } else if (frame.matchCases) {
                                frame.matchConstructors
                            } else {
                                null
                            },
                            singleBinding = singleBinding)
                    }
                }
            }
        }
        val stripped = values.single()
        val list = stripped as? SExpr.SList
        if (list?.headText == "define-const") {
            if (list.items.size != 4) smtUnsupported("define-const expects 3 arguments")
            accept(smtConstant(list.items[1], list.items[2], list.items[3]))
        } else accept(stripped)
    }
    return normalized
}

private class AnnotationFrame(
    val node: SExpr, var combine: Boolean, val bindings: Set<String> = emptySet(),
    val matchCases: Boolean = false, val pattern: SExpr? = null,
    val matchConstructors: Set<String>? = null,
    val singleBinding: String? = null,
)

private fun annotationCommandExprSorts(
    command: SExpr.SList,
    scope: SmtLibScope,
): Map<SmtExpressionIdentity, SmtSort> {
    val head = command.headText ?: return emptyMap()
    val exprSorts = HashMap<SmtExpressionIdentity, SmtSort>()
    when (head) {
        "assert", "minimize", "maximize" -> command.items.getOrNull(1)?.let {
            safeAnnotationTermSort(scope, it, emptyMap(), exprSorts)
        }
        "define-const" -> command.items.getOrNull(3)?.let {
            safeAnnotationTermSort(scope, it, emptyMap(), exprSorts)
        }
        "define-fun", "define-fun-rec" -> {
            val formals = (command.items.getOrNull(2) as? SExpr.SList)?.items.orEmpty()
            val localSorts = HashMap<String, SmtSort>()
            for (formal in formals) {
                val pair = formal as? SExpr.SList ?: continue
                val name = (pair.items.getOrNull(0) as? SExpr.Atom)?.text ?: continue
                val sort = pair.items.getOrNull(1)?.let {
                    try {
                        scope.sourceSort(it)
                    } catch (_: UnsupportedSmtException) {
                        null
                    }
                } ?: continue
                localSorts[smtSymbol(name)] = sort
            }
            command.items.getOrNull(4)?.let { safeAnnotationTermSort(scope, it, localSorts, exprSorts) }
        }
        "get-value" -> {
            val terms = (command.items.getOrNull(1) as? SExpr.SList)?.items.orEmpty()
            for (term in terms) safeAnnotationTermSort(scope, term, emptyMap(), exprSorts)
        }
    }
    return exprSorts
}

private fun safeAnnotationTermSort(
    scope: SmtLibScope,
    term: SExpr,
    localSorts: Map<String, SmtSort>,
    exprSorts: MutableMap<SmtExpressionIdentity, SmtSort>,
) {
    try {
        scope.termSort(term, localSorts, exprSorts)
    } catch (_: UnsupportedSmtException) {
        // Malformed terms are rejected with their normal diagnostic in the main pass.
    }
}

private class AnnotationExit(val bindings: Set<String>)

private class AnnotationWalk(private val cancellation: ExecutionControl) {
    val work = ArrayDeque<Any>()
    private val counts = HashMap<String, Int>()
    val isEmpty: Boolean get() = counts.isEmpty()
    operator fun contains(name: String): Boolean = name in counts

    inline fun walk(root: SExpr, atom: (SExpr.Atom) -> Unit, list: (SExpr.SList, AnnotationFrame) -> Unit) {
        work += AnnotationFrame(root, false)
        while (work.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1)
            when (val next = work.removeLast()) {
                is SExpr.Atom -> atom(next)
                is String -> leave(next)
                is AnnotationExit -> for (name in next.bindings) leave(name)
                is AnnotationFrame -> {
                    if (!next.combine) {
                        if (next.singleBinding != null) {
                            enter(next.singleBinding)
                            work += next.singleBinding
                        } else if (next.bindings.isNotEmpty()) {
                            for (name in next.bindings) enter(name)
                            work += AnnotationExit(next.bindings)
                        }
                    }
                    when (val node = next.node) {
                        is SExpr.Atom -> atom(node)
                        is SExpr.SList -> list(node, next)
                    }
                }
            }
        }
    }

    private fun enter(name: String) {
        cancellation.polynomialSourceCheckpoint(1)
        counts[name] = (counts[name] ?: 0) + 1
    }

    private fun leave(name: String) {
        cancellation.polynomialSourceCheckpoint(1)
        val count = counts.getValue(name)
        if (count == 1) counts.remove(name) else counts[name] = count - 1
    }
}

private fun annotationSingleBindingName(expression: SExpr?): String? =
    (expression as? SExpr.SList)?.items?.singleOrNull()?.headText?.let(::smtSymbol)

private fun annotationBindingNames(expression: SExpr?): Set<String> =
    (expression as? SExpr.SList)?.items.orEmpty().mapNotNull { it.headText?.let(::smtSymbol) }.toSet()

internal fun freeSmtSymbols(
    root: SExpr,
    scope: SmtLibScope,
    cancellation: ExecutionControl,
): Set<String> {
    val symbols = HashSet<String>()
    val constructors = scope.datatypes.operatorNames
    var exprSorts: Map<SmtExpressionIdentity, SmtSort>? = null
    val bound = AnnotationWalk(cancellation)
    bound.walk(root, { node ->
        if (scope.literalSort(node.text) == null) smtSymbol(node.text).takeUnless { it in bound }?.let(symbols::add)
    }) { node, _ ->
        val work = bound.work
        val head = node.headText
        if (head == "let" && node.items.size == 3) {
            val bindings = (node.items[1] as? SExpr.SList)?.items.orEmpty()
            work += AnnotationFrame(node.items[2], false, annotationBindingNames(node.items[1]))
            for (binding in bindings.asReversed()) {
                if (binding is SExpr.SList) binding.items.getOrNull(1)?.let { work += annotationVisit(it) }
            }
        } else if (head == "match" && node.items.size == 3) {
            val resolvedSorts = exprSorts ?: HashMap<SmtExpressionIdentity, SmtSort>().also { map ->
                if (constructors.isNotEmpty()) safeAnnotationTermSort(scope, root, emptyMap(), map)
                exprSorts = map
            }
            val matchConstructors = resolvedSorts[SmtExpressionIdentity(node.items[1])]
                ?.let(scope.datatypes::constructorNames) ?: constructors
            for (case in (node.items[2] as? SExpr.SList)?.items.orEmpty().asReversed()) {
                val pair = case as? SExpr.SList ?: continue
                if (pair.items.size == 2) {
                    work += AnnotationFrame(pair.items[1], false,
                        smtPatternVariables(pair.items[0], matchConstructors))
                }
            }
            work += annotationVisit(node.items[1])
        } else if (head == "!" || head == "as") {
            node.items.getOrNull(1)?.let { work += annotationVisit(it) }
        } else if (head != "_") node.items.asReversed().forEach { work += annotationVisit(it) }
    }
    return symbols
}

private fun annotationVisit(node: SExpr): Any = if (node is SExpr.Atom) node else AnnotationFrame(node, false)

internal fun smtPatternVariables(pattern: SExpr, constructors: Set<String>): Set<String> = when (pattern) {
    is SExpr.Atom -> smtSymbol(pattern.text).let { if (it in constructors) emptySet() else setOf(it) }
    is SExpr.SList -> pattern.items.drop(1).mapNotNull {
        (it as? SExpr.Atom)?.text?.let(::smtSymbol)
    }.toSet()
}

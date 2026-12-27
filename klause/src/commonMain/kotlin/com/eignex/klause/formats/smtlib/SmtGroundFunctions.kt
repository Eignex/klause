package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.foldTree

internal fun reduceSmtGroundFunctions(input: SmtReduction, cancellation: ExecutionControl): SmtReduction {
    input.commands.forEachNode({ cancellation.polynomialSourceCheckpoint(1) }) { expression ->
        if (expression !is SExpr.SList) return@forEachNode
        val head = (expression.items.firstOrNull() as? SExpr.Atom)?.text
        if (head in setOf("declare-sort", "define-sort", "as") ||
            (head == "define-fun" && expression.polynomialName(1) in setOf("let", "as", "_", "!")) ||
            (head == "declare-fun" && (expression.items.getOrNull(2) as? SExpr.SList)?.items?.isNotEmpty() == true)
        ) return SmtGroundFunctionReducer(input, cancellation, encodeUninterpreted = true).reduce()
    }
    return input
}

internal fun exposeSmtGroundFunctions(input: SmtReduction, cancellation: ExecutionControl): SmtReduction =
    SmtGroundFunctionReducer(input, cancellation, encodeUninterpreted = false).reduce()

internal fun needsSmtGroundExposure(input: SmtReduction, cancellation: ExecutionControl): Boolean {
    if (input.datatypes != null) return true
    if (input.original?.hasPartialLog == true || input.original?.hasArraySortTerm == true) return true
    val sorts = ArrayDeque<SmtSort>()
    for (declaration in input.declarations) {
        cancellation.polynomialSourceCheckpoint(1)
        sorts.addLast(declaration.result)
        for (parameter in declaration.parameters) sorts.addLast(parameter)
    }
    while (sorts.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        when (val sort = sorts.removeLast()) {
            is SmtSort.Array -> return true
            is SmtSort.Uninterpreted -> for (argument in sort.arguments) sorts.addLast(argument)
            else -> Unit
        }
    }
    return false
}

private class SmtGroundFunctionReducer(private val input: SmtReduction, private val cancellation: ExecutionControl,
    private val encodeUninterpreted: Boolean) {
    private data class Term(val id: Int, val expression: SExpr, val sort: SmtSort? = null,
        val partial: Boolean = false)
    private data class NodeKey(val head: SExpr, val arguments: List<Int>)
    private data class ApplicationKey(val function: Int, val arguments: List<Int>)
    private data class Application(val function: Function, val arguments: List<String>, val result: String,
        val index: Int, val afterDeclaration: Int)
    private data class Binding(val version: Int, val term: Term? = null, val function: Function? = null,
        val macro: Macro? = null, val passthrough: SmtSourceDeclaration? = null)
    private class Function(val id: Int, val declaration: SmtSourceDeclaration, val declarationIndex: Int) {
        val applications = ArrayList<Application>()
        val activeApplications = ArrayList<Application>()
        val canonicalApplications = HashMap<List<String>, Application>()
        val literalBuckets = Array(declaration.parameters.size) { HashMap<String, MutableList<Application>>() }
        val symbolicByPos = Array(declaration.parameters.size) { ArrayList<Application>() }
    }
    private class Macro(val parameters: List<String>, val sorts: List<SmtSort>, val result: SmtSort,
        val body: SExpr, val visibleVersion: Int, val usage: SmtBindingUsage)
    private sealed interface Frame {
        class Evaluate(val expression: SExpr, val usage: SmtBindingUsage) : Frame
        class Combine(val head: SExpr, val count: Int, val function: Function?,
            val passthrough: SmtSourceDeclaration? = null) : Frame
        class Let(val names: List<String>, val body: SExpr, val usage: SmtBindingUsage,
            val shared: BooleanArray?) : Frame
        class PopLocals(val names: List<String>) : Frame
        class RestoreScope(val version: Int, val locals: HashMap<String, ArrayDeque<Term>>) : Frame
        class Call(val macro: Macro) : Frame
        class Coerce(val sort: SmtSort) : Frame
        class CacheNullary(val macro: Macro) : Frame
        class DefinedArguments(val arguments: List<Term>) : Frame
    }

    private val sortScope = SmtLibScope(cancellation, allowSolverSymbols = true)
    private val hasArrays = if (encodeUninterpreted) false else hasSmtArraySort(input, cancellation)
    private val datatypeNames = input.datatypes?.registry?.names.orEmpty()
    private val hasScopes = input.commands.any {
        poll()
        (it as? SExpr.SList)?.polynomialHead() in setOf("push", "pop")
    }
    private val bindings = HashMap<String, Binding>()
    private val functions = LinkedHashMap<String, Function>()
    private val sourceBindings = input.bindings.associateByTo(LinkedHashMap()) { polynomialSymbol(it.key) }
    private val privateBindings = input.privateBindings.toMutableMap()
    private val output = ArrayList<SExpr>()
    private val atoms = HashMap<String, Term>()
    private val nodes = HashMap<NodeKey, Term>()
    private val coordinateSorts = HashMap<Int, SmtSort>()
    private val capturedTerms = HashMap<Pair<Int, SmtSort>, Term>()
    private val nullaryMacroCache = HashMap<Macro, Term>()
    private val ufParent = HashMap<String, String>()
    private val ufLiteral = HashMap<String, String>()
    private val distinctGroups = HashMap<String, MutableList<Int>>()
    private val distinctFromLiteral = HashMap<String, MutableSet<String>>()
    private var nextDistinctGroup = 0
    private val applications = HashMap<ApplicationKey, Term>()
    private val applicationOrder = ArrayList<Application>()
    private val identities = LinkedHashMap<SmtSort.Uninterpreted, MutableList<String>>()
    private val usedNames = HashSet<String>()
    private var hasLet = false
    private var nextTerm = 0
    private var nextName = 0

    fun reduce(): SmtReduction {
        collectNames()
        for (expression in input.commands) {
            step()
            val command = expression as? SExpr.SList ?: smtUnsupported("expected SMT command")
            when (command.polynomialHead()) {
                "declare-sort", "define-sort" -> {
                    sortScope.command(command)
                    if (!encodeUninterpreted) output += expression
                }
                "declare-const", "declare-fun" -> declare(command)
                "define-fun" -> define(command)
                "assert", "minimize", "maximize" -> {
                    val value = evaluate(command.items[1], bindings.size)
                    if (command.polynomialHead() == "assert" && !hasScopes && functions.isNotEmpty()) {
                        recordTopLevelFacts(value.expression)
                    }
                    output += SExpr.SList(listOf(command.items[0], value.expression))
                }
                "check-sat-assuming" -> {
                    val assumptions = command.items[1] as SExpr.SList
                    val version = bindings.size
                    val values = assumptions.items.map { evaluate(it, version).expression }
                    output += SExpr.SList(listOf(command.items[0], SExpr.SList(values)))
                }
                "get-value" -> {
                    val terms = command.items[1] as SExpr.SList
                    val version = bindings.size
                    output += SExpr.SList(listOf(command.items[0],
                        SExpr.SList(terms.items.map { evaluate(it, version).expression })))
                }
                else -> output += expression
            }
        }
        val deferredDeclarations = HashMap<Int, MutableList<SExpr>>()
        val defaults = functions.values.associateWith { function ->
            step()
            // Congruence fixes observed tuples; every other tuple may share any result at this rank.
            function.applications.firstOrNull()?.result ?: (freshValue(function.declaration.result,
                deferredDeclarations.getOrPut(function.declarationIndex) { ArrayList() }).expression as SExpr.Atom).text
        }
        val lookups = completeCongruence(deferredDeclarations)
        val bounds = ArrayList<SExpr>()
        for ((_, names) in identities) {
            val upper = atom((names.size - 1).toString()).expression
            for (name in names) {
                step()
                bounds += freeSortBound(SExpr.Atom(name), upper)
            }
        }
        val query = output.indexOfFirst {
            poll()
            it is SExpr.SList &&
                it.polynomialHead() in setOf("check-sat", "check-sat-assuming", "get-model", "exit")
        }
        val firstQuery = if (query < 0) output.size else query
        output.addAll(firstQuery, bounds)
        output.addAll(firstQuery + bounds.size, lookups)
        for ((name, function) in functions) {
            poll()
            val declaration = function.declaration
            val entries = function.applications.map {
                poll()
                it.arguments.toList() to it.result
            }
            val original = sourceBindings[name]
            val recipe = GroundFunctionReconstruction((original?.declaration ?: declaration).parameters.toList(),
                entries, defaults.getValue(function))
            if (original == null) privateBindings[declaration.name] = recipe
            else sourceBindings[name] = original.copy(reconstruction = recipe)
        }
        return input.copy(commands = output.toList(), bindings = sourceBindings.values.toList(),
            privateBindings = privateBindings.toMap(), checks = input.checks + functions.values.map { function ->
                poll()
                GroundFunctionCheck(function.applications.map {
                    poll()
                    it.arguments.toList() to it.result
                })
            })
    }

    private fun collectNames() = input.commands.forEachAtom(::step) {
        if (it.text == "let") hasLet = true
        usedNames += polynomialSymbol(it.text)
    }

    private fun declare(command: SExpr.SList) {
        val name = command.polynomialName(1)
        val parameters = if (command.polynomialHead() == "declare-fun") {
            (command.items[2] as SExpr.SList).items.map(sortScope::sourceSort)
        } else emptyList()
        val declaration = SmtSourceDeclaration((command.items[1] as SExpr.Atom).text, parameters,
            sortScope.sourceSort(command.items.last()))
        if (declaration.parameters.isNotEmpty()) {
            if (!encodeUninterpreted && !hasArrays) {
                val exposesDatatype = (declaration.parameters + declaration.result).any { sort ->
                    smtSortContainsAnyNamed(sort, datatypeNames, ::step)
                }
                if (!exposesDatatype) {
                    output += groundCommand(
                        "declare-fun",
                        SExpr.Atom(declaration.name),
                        SExpr.SList(declaration.parameters.map(::sortExpression)),
                        sortExpression(declaration.result),
                    )
                    bindings[name] = Binding(bindings.size, passthrough = declaration)
                    return
                }
            }
            val function = Function(functions.size, declaration, output.size)
            functions[name] = function
            bindings[name] = Binding(bindings.size, function = function)
            return
        }
        val term = if (encodeUninterpreted && declaration.result is SmtSort.Uninterpreted) {
            val sort = declaration.result
            output += groundCommand("declare-const", SExpr.Atom(declaration.name), SExpr.Atom("Int"))
            sort.checkpointStructure(cancellation)
            identities.getOrPut(sort) { ArrayList() } += declaration.name
            val recipe = FreeSortReconstruction(sort, declaration.name)
            privateBindings[declaration.name] = recipe
            sourceBindings[name]?.let { sourceBindings[name] = it.copy(reconstruction = recipe) }
            atom(declaration.name, SmtSort.Int)
        } else {
            output += groundCommand("declare-const", SExpr.Atom(declaration.name), sortExpression(declaration.result))
            atom(declaration.name, declaration.result)
        }
        coordinateSorts[term.id] = declaration.result
        bindings[name] = Binding(bindings.size, term = term)
    }

    private fun define(command: SExpr.SList) {
        val parameters = command.items[2] as SExpr.SList
        val names = parameters.items.map {
            poll()
            (it as SExpr.SList).polynomialName(0)
        }
        val sorts = parameters.items.map { sortScope.sourceSort((it as SExpr.SList).items[1]) }
        val usage = if (hasLet || names.isNotEmpty()) {
            analyzeSmtBindingUsage(command.items[4], names, ::step)
        } else SmtBindingUsage.EMPTY
        val macro = Macro(names, sorts, sortScope.sourceSort(command.items[3]), command.items[4],
            bindings.size, usage)
        bindings[command.polynomialName(1)] = Binding(bindings.size, macro = macro)
    }

    private fun evaluate(root: SExpr, visibleVersion: Int): Term {
        val work = ArrayDeque<Frame>()
        val values = ArrayDeque<Term>()
        var currentVersion = visibleVersion
        var currentLocals = HashMap<String, ArrayDeque<Term>>()
        fun pushLocals(names: List<String>, terms: List<Term>) {
            for (index in names.indices) {
                poll()
                currentLocals.getOrPut(names[index]) { ArrayDeque() }.addLast(terms[index])
            }
        }
        fun popLocals(names: List<String>) {
            for (index in names.lastIndex downTo 0) {
                poll()
                val name = names[index]
                val stack = currentLocals[name] ?: continue
                stack.removeLast()
                if (stack.isEmpty()) currentLocals.remove(name)
            }
        }
        val rootUsage = if (hasLet) analyzeSmtBindingUsage(root, step = ::step) else SmtBindingUsage.EMPTY
        work.addLast(Frame.Evaluate(root, rootUsage))
        fun pop(count: Int): List<Term> = List(count) { values.removeLast() }.reversed()
        while (work.isNotEmpty()) {
            step()
            when (val frame = work.removeLast()) {
                is Frame.Evaluate -> when (val node = frame.expression) {
                    is SExpr.Atom -> {
                        val name = polynomialSymbol(node.text)
                        val local = currentLocals[name]?.lastOrNull()
                        val binding = binding(name, currentVersion)
                        when {
                            lexicalLiteral(node.text) -> values.addLast(atom(node.text))
                            local != null -> values.addLast(local)
                            binding?.term != null -> values.addLast(binding.term)
                            binding?.macro != null -> {
                                val cached = if (binding.macro.parameters.isEmpty()) {
                                    nullaryMacroCache[binding.macro]
                                } else null
                                if (cached != null) values.addLast(cached) else {
                                    if (binding.macro.parameters.isEmpty()) {
                                        work.addLast(Frame.CacheNullary(binding.macro))
                                    }
                                    work.addLast(Frame.Coerce(binding.macro.result))
                                    work.addLast(Frame.RestoreScope(currentVersion, currentLocals))
                                    currentVersion = binding.macro.visibleVersion
                                    currentLocals = HashMap()
                                    work.addLast(Frame.Evaluate(binding.macro.body, binding.macro.usage))
                                }
                            }
                            else -> values.addLast(atom(node.text))
                        }
                    }
                    is SExpr.SList -> {
                        val head = node.items.first()
                        val name = identifierName(head)
                        val syntax = (head as? SExpr.Atom)?.text
                        if (syntax == "let") {
                            val pairs = (node.items[1] as SExpr.SList).items.map { it as SExpr.SList }
                            work.addLast(Frame.Let(pairs.map { it.polynomialName(0) }, node.items[2],
                                frame.usage, frame.usage.sharedLetBindings(node)))
                            for (pair in pairs.asReversed()) {
                                work.addLast(Frame.Evaluate(pair.items[1], frame.usage))
                            }
                        } else if (syntax == "!") {
                            work.addLast(Frame.Evaluate(node.items[1], frame.usage))
                        } else if (syntax == "as") {
                            val selected = node.items[1]
                            val binding = identifierName(selected)?.let { binding(it, currentVersion) }
                            when {
                                binding?.term != null -> values.addLast(binding.term)
                                binding?.macro != null -> {
                                    val cached = if (binding.macro.parameters.isEmpty()) {
                                        nullaryMacroCache[binding.macro]
                                    } else null
                                    if (cached != null) values.addLast(cached) else {
                                        if (binding.macro.parameters.isEmpty()) {
                                            work.addLast(Frame.CacheNullary(binding.macro))
                                        }
                                        work.addLast(Frame.Coerce(binding.macro.result))
                                        work.addLast(Frame.RestoreScope(currentVersion, currentLocals))
                                        currentVersion = binding.macro.visibleVersion
                                        currentLocals = HashMap()
                                        work.addLast(Frame.Evaluate(binding.macro.body, binding.macro.usage))
                                    }
                                }
                                selected is SExpr.Atom -> values.addLast(atom(polynomialSymbol(selected.text)))
                                else -> values.addLast(literalTerm(selected))
                            }
                        } else if (syntax == "_") {
                            val indexedSort = smtBuiltinResultSort(node, emptyList())
                            values.addLast(intern(head, node.items.drop(1).map { literalTerm(it) }, indexedSort))
                        } else {
                            val binding = name?.let { binding(it, currentVersion) }
                            val qualified = head is SExpr.SList && head.polynomialHead() == "as"
                            val selected = if (!encodeUninterpreted && binding == null && qualified)
                                sortScope.sourceSort(head.items[2]) else null
                            val unqualified = unqualifiedIdentifier(head)
                            val identifier = when {
                                binding?.passthrough != null -> head
                                selected == SmtSort.Real -> expression("as", unqualified, SExpr.Atom("Real"))
                                else -> unqualified
                            }
                            if (binding?.macro != null) work.addLast(Frame.Call(binding.macro))
                            else work.addLast(Frame.Combine(identifier, node.items.size - 1,
                                binding?.function, binding?.passthrough))
                            for (argument in node.items.drop(1).asReversed()) {
                                work.addLast(Frame.Evaluate(argument, frame.usage))
                            }
                        }
                    }
                }
                is Frame.Let -> {
                    val args = pop(frame.names.size).mapIndexed { index, term ->
                        if (frame.shared?.getOrNull(index) == true) shareBinding(term) else term
                    }
                    work.addLast(Frame.DefinedArguments(args.filter { it.partial }))
                    work.addLast(Frame.PopLocals(frame.names))
                    pushLocals(frame.names, args)
                    work.addLast(Frame.Evaluate(frame.body, frame.usage))
                }
                is Frame.PopLocals -> popLocals(frame.names)
                is Frame.RestoreScope -> {
                    currentVersion = frame.version
                    currentLocals = frame.locals
                }
                is Frame.Call -> {
                    val args = pop(frame.macro.parameters.size)
                    val selected = args.indices.map { index ->
                        val coerced = coerce(args[index], frame.macro.sorts[index])
                        if (frame.macro.usage.sharedParams[index]) shareBinding(coerced) else coerced
                    }
                    work.addLast(Frame.DefinedArguments(args.filter { it.partial }))
                    work.addLast(Frame.Coerce(frame.macro.result))
                    work.addLast(Frame.RestoreScope(currentVersion, currentLocals))
                    currentVersion = frame.macro.visibleVersion
                    currentLocals = HashMap(frame.macro.parameters.size * 2)
                    pushLocals(frame.macro.parameters, selected)
                    work.addLast(Frame.Evaluate(frame.macro.body, frame.macro.usage))
                }
                is Frame.Combine -> {
                    val args = pop(frame.count)
                    values.addLast(if (frame.function == null) intern(frame.head, args, frame.passthrough?.result)
                    else apply(frame.function, args))
                }
                is Frame.Coerce -> values.addLast(coerce(values.removeLast(), frame.sort))
                is Frame.CacheNullary -> {
                    val result = shareBinding(values.removeLast())
                    if (!result.partial) nullaryMacroCache[frame.macro] = result
                    values.addLast(result)
                }
                is Frame.DefinedArguments -> if (frame.arguments.isNotEmpty()) {
                    val value = values.removeLast()
                    val domains = frame.arguments.map { intern(SExpr.Atom("="), listOf(it, it)) }
                    val condition = intern(SExpr.Atom("and"), domains)
                    values.addLast(intern(SExpr.Atom("ite"), listOf(condition, value, value)))
                }
            }
        }
        return values.single()
    }

    private fun literalTerm(root: SExpr): Term =
        foldTree(root, ::step, { (it as? SExpr.SList)?.items.orEmpty().drop(1) }) { node, operands ->
            when (node) {
                is SExpr.Atom -> atom(node.text)
                is SExpr.SList -> intern(node.items[0], operands)
            }
        }

    private fun binding(name: String, visibleVersion: Int): Binding? =
        bindings[name]?.takeIf { it.version < visibleVersion }

    private fun shareBinding(term: Term): Term {
        if (term.partial || isTrivialSmtValue(term.expression)) return term
        val sort = term.sort ?: return term
        return capturedTerms.getOrPut(term.id to sort) {
            val captured = freshValue(sort)
            output += groundCommand("assert", expression("=", captured.expression, term.expression))
            if (!hasScopes) recordCaptureEquality((captured.expression as SExpr.Atom).text, term.expression)
            captured
        }
    }

    private fun apply(function: Function, args: List<Term>): Term {
        if (args.any { it.partial }) {
            smtUnsupported("uninterpreted applications require total arguments outside the partial real extension")
        }
        val key = ApplicationKey(function.id, args.map { it.id })
        applications[key]?.let { return it }
        val argumentNames = args.mapIndexed { index, argument ->
            step()
            val parameter = function.declaration.parameters[index]
            coordinateSorts[argument.id]?.let { sort ->
                sort.checkpointStructure(cancellation)
                parameter.checkpointStructure(cancellation)
                if (sort == parameter) return@mapIndexed (argument.expression as SExpr.Atom).text
            }
            val captured = capturedTerms.getOrPut(argument.id to parameter) {
                val fresh = freshValue(parameter)
                output += groundCommand("assert", expression("=", fresh.expression, argument.expression))
                if (!hasScopes) recordCaptureEquality((fresh.expression as SExpr.Atom).text, argument.expression)
                fresh
            }
            (captured.expression as SExpr.Atom).text
        }
        val result = freshValue(function.declaration.result)
        val resultName = (result.expression as SExpr.Atom).text
        val application = Application(function, argumentNames, resultName, function.applications.size, output.size)
        applicationOrder += application
        function.applications += application
        applications[key] = result
        return result
    }

    private fun recordCaptureEquality(freshName: String, rhs: SExpr) {
        val freshKey = polynomialSymbol(freshName)
        val literal = smtLiteralKey(rhs)
        if (literal != null) {
            assignLiteral(freshKey, literal)
            return
        }
        val rhsAtom = (rhs as? SExpr.Atom)?.text?.takeUnless(::lexicalLiteral) ?: return
        unionSymbols(freshKey, polynomialSymbol(rhsAtom))
    }

    private fun ufFind(key: String): String {
        var cur = key
        while (true) {
            val parent = ufParent[cur] ?: return cur
            if (parent == cur) return cur
            step()
            val grand = ufParent[parent]
            if (grand != null && grand != parent) ufParent[cur] = grand
            cur = parent
        }
    }

    private fun unionSymbols(a: String, b: String) {
        val ra = ufFind(a)
        val rb = ufFind(b)
        if (ra == rb) return
        ufParent[rb] = ra
        val litB = ufLiteral[rb]
        if (litB != null && ra !in ufLiteral) ufLiteral[ra] = litB
        distinctGroups.remove(rb)?.let { groupsB ->
            val groupsA = distinctGroups[ra]
            if (groupsA == null) {
                distinctGroups[ra] = groupsB
            } else {
                distinctGroups[ra] = mergeSortedGroups(groupsA, groupsB)
            }
        }
        distinctFromLiteral.remove(rb)?.let { litsB ->
            distinctFromLiteral.getOrPut(ra) { HashSet() }.addAll(litsB)
        }
    }

    private fun mergeSortedGroups(left: MutableList<Int>, right: MutableList<Int>): MutableList<Int> {
        val merged = ArrayList<Int>(left.size + right.size)
        var i = 0
        var j = 0
        while (i < left.size && j < right.size) {
            step()
            val a = left[i]
            val b = right[j]
            when {
                a < b -> {
                    merged.add(a)
                    i++
                }
                b < a -> {
                    merged.add(b)
                    j++
                }
                else -> {
                    merged.add(a)
                    i++
                    j++
                }
            }
        }
        while (i < left.size) {
            step()
            merged.add(left[i++])
        }
        while (j < right.size) {
            step()
            merged.add(right[j++])
        }
        return merged
    }

    private fun assignLiteral(key: String, literal: String) {
        val root = ufFind(key)
        if (root !in ufLiteral) ufLiteral[root] = literal
    }

    private fun addDistinctGroup(symKey: String, groupId: Int) {
        val root = ufFind(symKey)
        val list = distinctGroups.getOrPut(root) { ArrayList() }
        if (list.isEmpty() || list.last() != groupId) list.add(groupId)
    }

    private fun recordTopLevelFacts(root: SExpr) {
        if (root !is SExpr.SList) return
        val pending = ArrayDeque<SExpr>()
        pending.addLast(root)
        while (pending.isNotEmpty()) {
            step()
            val list = pending.removeLast() as? SExpr.SList ?: continue
            val head = (list.items.firstOrNull() as? SExpr.Atom)?.text ?: continue
            when {
                head == "and" -> {
                    for (index in list.items.lastIndex downTo 1) {
                        poll()
                        pending.addLast(list.items[index])
                    }
                }
                head == "=" && list.items.size >= 3 -> {
                    var literal: String? = null
                    var firstSym: String? = null
                    for (index in 1 until list.items.size) {
                        step()
                        val item = list.items[index]
                        if (literal == null) literal = smtLiteralKey(item)
                        val name = (item as? SExpr.Atom)?.text?.takeUnless(::lexicalLiteral) ?: continue
                        val key = polynomialSymbol(name)
                        if (firstSym == null) firstSym = key else unionSymbols(firstSym, key)
                    }
                    if (literal != null && firstSym != null) assignLiteral(firstSym, literal)
                }
                head == "distinct" && list.items.size >= 3 -> {
                    var literals: MutableList<String>? = null
                    val symbols = ArrayList<String>()
                    for (index in 1 until list.items.size) {
                        step()
                        val item = list.items[index]
                        val lit = smtLiteralKey(item)
                        if (lit != null) {
                            if (literals == null) literals = ArrayList()
                            literals.add(lit)
                            continue
                        }
                        val name = (item as? SExpr.Atom)?.text?.takeUnless(::lexicalLiteral) ?: continue
                        symbols.add(polynomialSymbol(name))
                    }
                    if (symbols.size >= 2) {
                        val groupId = nextDistinctGroup++
                        for (sym in symbols) {
                            step()
                            addDistinctGroup(sym, groupId)
                        }
                    }
                    if (literals != null && symbols.isNotEmpty()) {
                        for (sym in symbols) {
                            val set = distinctFromLiteral.getOrPut(ufFind(sym)) { HashSet() }
                            for (lit in literals) {
                                step()
                                set.add(lit)
                            }
                        }
                    }
                }
                head == "not" && list.items.size == 2 -> {
                    val inner = list.items[1] as? SExpr.SList ?: continue
                    if ((inner.items.firstOrNull() as? SExpr.Atom)?.text == "=" && inner.items.size == 3) {
                        recordInequality(inner.items[1], inner.items[2])
                    }
                }
                head in STRICT_ORDER_OPS && list.items.size >= 3 -> {
                    for (index in 1 until list.items.lastIndex) {
                        step()
                        recordInequality(list.items[index], list.items[index + 1])
                    }
                }
            }
        }
    }

    private fun recordInequality(leftExpr: SExpr, rightExpr: SExpr) {
        val leftLit = smtLiteralKey(leftExpr)
        val rightLit = smtLiteralKey(rightExpr)
        val leftSym = (leftExpr as? SExpr.Atom)?.text?.takeUnless(::lexicalLiteral)?.let(::polynomialSymbol)
        val rightSym = (rightExpr as? SExpr.Atom)?.text?.takeUnless(::lexicalLiteral)?.let(::polynomialSymbol)
        when {
            leftSym != null && rightSym != null -> {
                step()
                val groupId = nextDistinctGroup++
                addDistinctGroup(leftSym, groupId)
                addDistinctGroup(rightSym, groupId)
            }
            leftSym != null && rightLit != null -> {
                step()
                distinctFromLiteral.getOrPut(ufFind(leftSym)) { HashSet() }.add(rightLit)
            }
            rightSym != null && leftLit != null -> {
                step()
                distinctFromLiteral.getOrPut(ufFind(rightSym)) { HashSet() }.add(leftLit)
            }
        }
    }

    private fun literalOf(symbolKey: String): String? = ufLiteral[ufFind(symbolKey)]

    private fun canonicalArgKey(name: String): String {
        val root = ufFind(polynomialSymbol(name))
        return ufLiteral[root] ?: "s:$root"
    }

    private fun shareDistinctGroup(leftRoot: String, rightRoot: String): Boolean {
        val leftGroups = distinctGroups[leftRoot] ?: return false
        val rightGroups = distinctGroups[rightRoot] ?: return false
        var i = 0
        var j = 0
        while (i < leftGroups.size && j < rightGroups.size) {
            step()
            val a = leftGroups[i]
            val b = rightGroups[j]
            if (a == b) return true
            if (a < b) i++ else j++
        }
        return false
    }

    private fun provablyDistinct(left: String, right: String): Boolean {
        val leftRoot = ufFind(polynomialSymbol(left))
        val rightRoot = ufFind(polynomialSymbol(right))
        if (leftRoot == rightRoot) return false
        val leftLit = ufLiteral[leftRoot]
        val rightLit = ufLiteral[rightRoot]
        if (leftLit != null && rightLit != null && leftLit != rightLit) return true
        if (leftLit != null && distinctFromLiteral[rightRoot]?.contains(leftLit) == true) return true
        if (rightLit != null && distinctFromLiteral[leftRoot]?.contains(rightLit) == true) return true
        return shareDistinctGroup(leftRoot, rightRoot)
    }

    private fun provablyEqual(left: String, right: String): Boolean {
        val leftRoot = ufFind(polynomialSymbol(left))
        val rightRoot = ufFind(polynomialSymbol(right))
        if (leftRoot == rightRoot) return true
        val leftLit = ufLiteral[leftRoot]
        return leftLit != null && leftLit == ufLiteral[rightRoot]
    }

    private fun emitPairwiseCongruence(application: Application) {
        val function = application.function
        val argumentNames = application.arguments
        val result = SExpr.Atom(application.result)
        val canonicalKey = List(argumentNames.size) { index ->
            step()
            canonicalArgKey(argumentNames[index])
        }
        val existing = function.canonicalApplications[canonicalKey]
        if (existing != null) {
            if (!provablyEqual(existing.result, application.result)) {
                output += groundCommand("assert", expression("=", SExpr.Atom(existing.result), result))
                if (!hasScopes) {
                    unionSymbols(polynomialSymbol(existing.result), polynomialSymbol(application.result))
                }
            }
            return
        }
        function.canonicalApplications[canonicalKey] = application
        var bestPos = -1
        var bestCount = function.activeApplications.size
        var bestLit: String? = null
        for (pos in argumentNames.indices) {
            step()
            val lit = literalOf(polynomialSymbol(argumentNames[pos])) ?: continue
            val bucketSize = function.literalBuckets[pos][lit]?.size ?: 0
            val count = bucketSize + function.symbolicByPos[pos].size
            if (count < bestCount) {
                bestCount = count
                bestPos = pos
                bestLit = lit
            }
        }
        fun compareWith(previous: Application) {
            step()
            if (provablyEqual(previous.result, application.result)) return
            val equalArguments = ArrayList<SExpr>(argumentNames.size)
            for (index in argumentNames.indices) {
                step()
                val left = previous.arguments[index]
                val right = argumentNames[index]
                if (provablyDistinct(left, right)) return
                if (!provablyEqual(left, right)) {
                    equalArguments += expression("=", SExpr.Atom(left), SExpr.Atom(right))
                }
            }
            val consequent = expression("=", SExpr.Atom(previous.result), result)
            output += groundCommand(
                "assert",
                when (equalArguments.size) {
                    0 -> consequent
                    1 -> expression("=>", equalArguments[0], consequent)
                    else -> expression("=>", *(equalArguments + consequent).toTypedArray())
                },
            )
        }
        if (bestPos < 0) {
            for (previous in function.activeApplications) compareWith(previous)
        } else {
            function.literalBuckets[bestPos][bestLit!!]?.forEach(::compareWith)
            for (previous in function.symbolicByPos[bestPos]) compareWith(previous)
        }
        function.activeApplications += application
        for (pos in argumentNames.indices) {
            step()
            val lit = literalOf(polynomialSymbol(argumentNames[pos]))
            if (lit != null) {
                function.literalBuckets[pos].getOrPut(lit) { ArrayList() }.add(application)
            } else {
                function.symbolicByPos[pos].add(application)
            }
        }
    }

    private fun completeCongruence(deferredDeclarations: Map<Int, List<SExpr>>): List<SExpr> {
        if (applicationOrder.isEmpty() && deferredDeclarations.isEmpty()) return emptyList()
        val tables = if (encodeUninterpreted) planFunctionTables() else emptyMap()
        val commands = output.toList()
        output.clear()
        var applicationIndex = 0
        for (index in 0..commands.size) {
            step()
            while (applicationIndex < applicationOrder.size &&
                applicationOrder[applicationIndex].afterDeclaration == index
            ) {
                poll()
                val application = applicationOrder[applicationIndex]
                if (application.function !in tables) emitPairwiseCongruence(application)
                applicationIndex++
            }
            deferredDeclarations[index]?.let(output::addAll)
            if (index < commands.size) output += commands[index]
        }
        val lookups = ArrayList<SExpr>()
        for ((function, table) in tables) {
            step()
            val result = function.declaration.result
            val upper = (result as? SmtSort.Uninterpreted)?.let {
                atom(identities.getValue(it).lastIndex.toString()).expression
            }
            val sort = sortExpression(if (upper == null) result else SmtSort.Int)
            table.emit(lookups) {
                val coordinate = SExpr.Atom(freshName())
                lookups += groundCommand("declare-const", coordinate, sort)
                if (upper != null) lookups += freeSortBound(coordinate, upper)
                coordinate
            }
        }
        return lookups
    }

    // Shared representative tables replace pairwise congruence only when every
    // argument is covered and every representative tuple has an interpretation.
    private fun planFunctionTables(): Map<Function, SmtGroundFunctionTable> {
        if (applicationOrder.isEmpty() || identities.isEmpty()) return emptyMap()
        val domains = SmtGroundFunctionDomains(output, identities, cancellation)
        val tables = LinkedHashMap<Function, SmtGroundFunctionTable>()
        for (function in functions.values) {
            poll()
            val parameters = domains.parameters(function.declaration.parameters) ?: continue
            val entries = function.applications.associate { application ->
                step()
                application.arguments to application.result
            }
            val table = SmtGroundFunctionTable.create(parameters, entries, cancellation) ?: continue
            tables[function] = table
        }
        // A table's range follows from the source facts about its representative entries.
        val ranges = tables.keys.filterTo(HashSet()) { function ->
            poll()
            domains.hasDomain(function.declaration.result) &&
                tables.getValue(function).representativeResultsCovered(domains)
        }
        val uncovered = HashSet<Function>()
        for (application in applicationOrder) {
            step()
            val function = application.function
            val table = tables[function] ?: continue
            if (!table.covers(application.arguments, domains)) uncovered += function
            else if (function in ranges) domains.markCovered(application.result)
        }
        tables.keys.removeAll(uncovered)
        return tables
    }

    private fun freshValue(sort: SmtSort, declarations: MutableList<SExpr> = output): Term {
        step()
        val name = freshName()
        val encodedSort = if (encodeUninterpreted && sort is SmtSort.Uninterpreted) SmtSort.Int else sort
        declarations += groundCommand("declare-const", SExpr.Atom(name), sortExpression(encodedSort))
        privateBindings[name] = if (encodeUninterpreted && sort is SmtSort.Uninterpreted) {
            sort.checkpointStructure(cancellation)
            val names = identities.getOrPut(sort) { ArrayList() }
            names += name
            FreeSortReconstruction(sort, name)
        } else SmtReconstruction.Scalar(name, sort)
        return atom(name, encodedSort).also { coordinateSorts[it.id] = sort }
    }

    private fun freshName(): String = generateSequence {
        step()
        "@klause.uf.${nextName++}"
    }.first(usedNames::add)

    private fun atom(text: String, sort: SmtSort? = null): Term {
        val literal = lexicalLiteral(text)
        val key = if (literal) "literal:$text" else "symbol:${polynomialSymbol(text)}"
        return atoms.getOrPut(key) {
            Term(nextTerm++, SExpr.Atom(text), sort ?: sortScope.literalSort(text)
                ?: smtBuiltinResultSort(SExpr.Atom(text), emptyList()))
        }
    }

    private fun intern(head: SExpr, args: List<Term>, explicitSort: SmtSort? = null): Term =
        nodes.getOrPut(NodeKey(head, args.map { it.id })) {
            val qualified = (head as? SExpr.SList)?.takeIf { it.polynomialHead() == "as" }
            for (argument in args) {
                val argSort = argument.sort
                if (argSort != null) argSort.checkpointStructure(cancellation) else poll()
            }
            val sort = explicitSort ?: if (args.all { it.sort != null }) smtBuiltinResultSort(head,
                args.map { it.sort!! }, qualified?.let { sortScope.sourceSort(it.items[2]) }) else null
            Term(nextTerm++, SExpr.SList(listOf(head) + args.map { it.expression }),
                sort, identifierName(head) == "log" || args.any { it.partial })
        }

    private fun coerce(term: Term, sort: SmtSort): Term =
        if (term.sort == SmtSort.Int && sort == SmtSort.Real) intern(SExpr.Atom("to_real"), listOf(term)) else term

    private fun step() = cancellation.polynomialSourceCheckpoint(1)

    private fun poll() {
        if (cancellation()) throw PolynomialSourceInterrupted()
    }
}

private val STRICT_ORDER_OPS = setOf("<", ">", "bvult", "bvugt", "bvslt", "bvsgt")

private fun lexicalLiteral(text: String): Boolean = text in setOf("true", "false") ||
    (text.isNotEmpty() && text[0] in '0'..'9') || text.startsWith('#')

private data class FreeSortReconstruction(val sort: SmtSort.Uninterpreted, val name: String) : SmtReconstruction {
    override fun reconstruct(values: SmtModelValues): SmtValue =
        SmtValue.Uninterpreted(sort, freeIdentity(sort, values.integer(name)))
}

private fun freeIdentity(sort: SmtSort.Uninterpreted, identity: String): String =
    "@klause.u." + sort.toSmtLib().encodeToByteArray().joinToString("") {
        (it.toInt() and 255).toString(16).padStart(2, '0')
    } + "!$identity"

private data class GroundFunctionReconstruction(val parameters: List<SmtSort>,
    val entries: List<Pair<List<String>, String>>, val default: String) : SmtReconstruction {
    override fun reconstruct(values: SmtModelValues): SmtValue = SmtValue.Function(parameters,
        entries.map { (args, result) -> args.map { values.value(it) } to values.value(result) }, values.value(default))
}

private class GroundFunctionCheck(private val applications: List<Pair<List<String>, String>>) : SmtSourceCheck {
    override fun check(values: SmtModelValues): Boolean {
        for (first in applications.indices) {
            for (second in first + 1 until applications.size) {
                values.checkpoint()
                val a = applications[first]
                val b = applications[second]
                var different = false
                var unavailable = false
                for (index in a.first.indices) {
                    values.checkpoint()
                    when (values.equal(a.first[index], b.first[index])) {
                        true -> Unit
                        false -> {
                            different = true
                            break
                        }
                        null -> unavailable = true
                    }
                }
                if (different) continue
                when (values.equal(a.second, b.second)) {
                    true -> Unit
                    false -> if (!unavailable) return false else throw SmtSourceCheckingUnavailable()
                    null -> throw SmtSourceCheckingUnavailable()
                }
            }
        }
        return true
    }
}

private fun expression(head: String, vararg args: SExpr): SExpr.SList =
    SExpr.SList(listOf(SExpr.Atom(head)) + args)

private fun groundCommand(head: String, vararg args: SExpr): SExpr.SList = expression(head, *args)

private fun freeSortBound(coordinate: SExpr.Atom, upper: SExpr): SExpr.SList = groundCommand("assert",
    expression("and", expression("<=", SExpr.Atom("0"), coordinate), expression("<=", coordinate, upper)))

private fun sortExpression(sort: SmtSort): SExpr = SExprReader(sort.toSmtLib()).readAll().single()

private fun identifierName(identifier: SExpr): String? = when (identifier) {
    is SExpr.Atom -> polynomialSymbol(identifier.text)
    is SExpr.SList -> if ((identifier.items.firstOrNull() as? SExpr.Atom)?.text == "as") {
        (identifier.items.getOrNull(1) as? SExpr.Atom)?.text?.let(::polynomialSymbol)
    } else null
}

private fun unqualifiedIdentifier(identifier: SExpr): SExpr = when (identifier) {
    is SExpr.Atom -> SExpr.Atom(polynomialSymbol(identifier.text))
    is SExpr.SList -> if ((identifier.items.firstOrNull() as? SExpr.Atom)?.text == "as") {
        unqualifiedIdentifier(identifier.items[1])
    } else identifier
}

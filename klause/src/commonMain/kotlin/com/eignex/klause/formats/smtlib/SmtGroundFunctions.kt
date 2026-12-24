package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.foldTree

internal fun reduceSmtGroundFunctions(input: SmtReduction, cancellation: ExecutionControl): SmtReduction {
    val pending = ArrayDeque<SExpr>()
    for (command in input.commands) pending.addLast(command)
    var needed = false
    while (pending.isNotEmpty() && !needed) {
        cancellation.polynomialSourceCheckpoint(1)
        val expression = pending.removeLast()
        if (expression is SExpr.SList) {
            val head = (expression.items.firstOrNull() as? SExpr.Atom)?.text
            needed = head in setOf("declare-sort", "define-sort", "as") ||
                (head == "define-fun" && expression.polynomialName(1) in setOf("let", "as", "_", "!")) ||
                (head == "declare-fun" &&
                    (expression.items.getOrNull(2) as? SExpr.SList)?.items?.isNotEmpty() == true)
            for (item in expression.items) pending.addLast(item)
        }
    }
    return if (needed) SmtGroundFunctionReducer(input, cancellation, encodeUninterpreted = true).reduce() else input
}

internal fun exposeSmtGroundFunctions(input: SmtReduction, cancellation: ExecutionControl): SmtReduction =
    SmtGroundFunctionReducer(input, cancellation, encodeUninterpreted = false).reduce()

internal fun needsSmtGroundExposure(input: SmtReduction, cancellation: ExecutionControl): Boolean {
    if (input.datatypes != null) return true
    val sorts = ArrayDeque<SmtSort>()
    for (declaration in input.declarations) {
        cancellation.polynomialSourceCheckpoint(1)
        sorts.addLast(declaration.result)
        for (parameter in declaration.parameters) sorts.addLast(parameter)
    }
    for (term in input.original?.terms.orEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        if (term.datatype == null && term.operator == "log") return true
        sorts.addLast(term.sort)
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
    }
    private class Macro(val parameters: List<String>, val sorts: List<SmtSort>, val result: SmtSort,
        val body: SExpr, val environment: Environment, val usage: SmtBindingUsage)
    private class Environment(val version: Int, val locals: Map<String, Term> = emptyMap(),
        val parent: Environment? = null) {
        fun local(name: String): Term? {
            var scope: Environment? = this
            while (scope != null) {
                scope.locals[name]?.let { return it }
                scope = scope.parent
            }
            return null
        }
    }
    private sealed interface Frame {
        data class Evaluate(val expression: SExpr, val environment: Environment, val usage: SmtBindingUsage) : Frame
        data class Combine(val head: SExpr, val count: Int, val function: Function?,
            val passthrough: SmtSourceDeclaration? = null) : Frame
        data class Let(val names: List<String>, val body: SExpr, val environment: Environment,
            val usage: SmtBindingUsage, val shared: BooleanArray?) : Frame
        data class Call(val macro: Macro) : Frame
        data class Coerce(val sort: SmtSort) : Frame
        data class CacheNullary(val macro: Macro) : Frame
        data class DefinedArguments(val arguments: List<Term>) : Frame
    }

    private val sortScope = SmtLibScope(cancellation, allowSolverSymbols = true)
    private val hasArrays = if (encodeUninterpreted) false else hasSmtArraySort(input, cancellation)
    private val datatypeNames = input.datatypes?.registry?.names.orEmpty()
    private val hasScopes = input.commands.any {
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
    private val literalValues = HashMap<String, String>()
    private val distinctPairs = HashSet<Pair<String, String>>()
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
                    val value = evaluate(command.items[1], Environment(bindings.size))
                    if (command.polynomialHead() == "assert" && !hasScopes && functions.isNotEmpty()) {
                        recordTopLevelFacts(value.expression)
                    }
                    output += SExpr.SList(listOf(command.items[0], value.expression))
                }
                "check-sat-assuming" -> {
                    val assumptions = command.items[1] as SExpr.SList
                    val environment = Environment(bindings.size)
                    val values = assumptions.items.map { evaluate(it, environment).expression }
                    output += SExpr.SList(listOf(command.items[0], SExpr.SList(values)))
                }
                "get-value" -> {
                    val terms = command.items[1] as SExpr.SList
                    val environment = Environment(bindings.size)
                    output += SExpr.SList(listOf(command.items[0],
                        SExpr.SList(terms.items.map { evaluate(it, environment).expression })))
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
            it is SExpr.SList &&
                it.polynomialHead() in setOf("check-sat", "check-sat-assuming", "get-model", "exit")
        }
        val firstQuery = if (query < 0) output.size else query
        output.addAll(firstQuery, bounds)
        output.addAll(firstQuery + bounds.size, lookups)
        for ((name, function) in functions) {
            step()
            val declaration = function.declaration
            val entries = function.applications.map { it.arguments.toList() to it.result }
            val original = sourceBindings[name]
            val recipe = GroundFunctionReconstruction((original?.declaration ?: declaration).parameters.toList(),
                entries, defaults.getValue(function))
            if (original == null) privateBindings[declaration.name] = recipe
            else sourceBindings[name] = original.copy(reconstruction = recipe)
        }
        return input.copy(commands = output.toList(), bindings = sourceBindings.values.toList(),
            privateBindings = privateBindings.toMap(), checks = input.checks + functions.values.map { function ->
                GroundFunctionCheck(function.applications.map { it.arguments.toList() to it.result })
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
                    output += command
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
        val names = parameters.items.map { (it as SExpr.SList).polynomialName(0) }
        val sorts = parameters.items.map { sortScope.sourceSort((it as SExpr.SList).items[1]) }
        val usage = if (hasLet || names.isNotEmpty()) {
            analyzeSmtBindingUsage(command.items[4], names, ::step)
        } else SmtBindingUsage.EMPTY
        val macro = Macro(names, sorts, sortScope.sourceSort(command.items[3]), command.items[4],
            Environment(bindings.size), usage)
        bindings[command.polynomialName(1)] = Binding(bindings.size, macro = macro)
    }

    private fun evaluate(root: SExpr, environment: Environment): Term {
        val work = ArrayDeque<Frame>()
        val values = ArrayDeque<Term>()
        val rootUsage = if (hasLet) analyzeSmtBindingUsage(root, step = ::step) else SmtBindingUsage.EMPTY
        work.addLast(Frame.Evaluate(root, environment, rootUsage))
        fun pop(count: Int): List<Term> = List(count) { values.removeLast() }.reversed()
        while (work.isNotEmpty()) {
            step()
            when (val frame = work.removeLast()) {
                is Frame.Evaluate -> when (val node = frame.expression) {
                    is SExpr.Atom -> {
                        val name = polynomialSymbol(node.text)
                        val local = frame.environment.local(name)
                        val binding = binding(name, frame.environment)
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
                                    work.addLast(Frame.Evaluate(binding.macro.body, binding.macro.environment,
                                        binding.macro.usage))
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
                                frame.environment, frame.usage, frame.usage.sharedLetBindings(node)))
                            for (pair in pairs.asReversed()) {
                                work.addLast(Frame.Evaluate(pair.items[1], frame.environment, frame.usage))
                            }
                        } else if (syntax == "!") {
                            work.addLast(Frame.Evaluate(node.items[1], frame.environment, frame.usage))
                        } else if (syntax == "as") {
                            val selected = node.items[1]
                            val binding = identifierName(selected)?.let { binding(it, frame.environment) }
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
                                        work.addLast(Frame.Evaluate(binding.macro.body, binding.macro.environment,
                                            binding.macro.usage))
                                    }
                                }
                                selected is SExpr.Atom -> values.addLast(atom(polynomialSymbol(selected.text)))
                                else -> values.addLast(literalTerm(selected))
                            }
                        } else if (syntax == "_") {
                            val indexedSort = smtBuiltinResultSort(node, emptyList())
                            values.addLast(intern(head, node.items.drop(1).map { literalTerm(it) }, indexedSort))
                        } else {
                            val binding = name?.let { binding(it, frame.environment) }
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
                                work.addLast(Frame.Evaluate(argument, frame.environment, frame.usage))
                            }
                        }
                    }
                }
                is Frame.Let -> {
                    val args = pop(frame.names.size).mapIndexed { index, term ->
                        if (frame.shared?.getOrNull(index) == true) shareBinding(term) else term
                    }
                    val locals = frame.names.zip(args).toMap()
                    work.addLast(Frame.DefinedArguments(args.filter { it.partial }))
                    work.addLast(Frame.Evaluate(frame.body, Environment(frame.environment.version, locals,
                        frame.environment), frame.usage))
                }
                is Frame.Call -> {
                    val args = pop(frame.macro.parameters.size)
                    val selected = args.indices.map { index ->
                        val coerced = coerce(args[index], frame.macro.sorts[index])
                        if (frame.macro.usage.sharedParams[index]) shareBinding(coerced) else coerced
                    }
                    val locals = frame.macro.parameters.zip(selected).toMap()
                    work.addLast(Frame.DefinedArguments(args.filter { it.partial }))
                    work.addLast(Frame.Coerce(frame.macro.result))
                    work.addLast(Frame.Evaluate(frame.macro.body, Environment(frame.macro.environment.version,
                        locals, frame.macro.environment), frame.macro.usage))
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

    private fun binding(name: String, environment: Environment): Binding? =
        bindings[name]?.takeIf { it.version < environment.version }

    private fun shareBinding(term: Term): Term {
        if (term.partial || isTrivialSmtValue(term.expression)) return term
        val sort = term.sort ?: return term
        return capturedTerms.getOrPut(term.id to sort) {
            val captured = freshValue(sort)
            output += groundCommand("assert", expression("=", captured.expression, term.expression))
            smtLiteralKey(term.expression)?.let {
                literalValues[polynomialSymbol((captured.expression as SExpr.Atom).text)] = it
            }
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
                smtLiteralKey(argument.expression)?.let {
                    literalValues[polynomialSymbol((fresh.expression as SExpr.Atom).text)] = it
                }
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

    private fun recordTopLevelFacts(root: SExpr) {
        if (root !is SExpr.SList) return
        val pending = ArrayDeque<SExpr>()
        pending.addLast(root)
        while (pending.isNotEmpty()) {
            val list = pending.removeLast() as? SExpr.SList ?: continue
            val head = (list.items.firstOrNull() as? SExpr.Atom)?.text ?: continue
            when {
                head == "and" -> {
                    step()
                    for (index in list.items.lastIndex downTo 1) pending.addLast(list.items[index])
                }
                head == "=" && list.items.size >= 3 -> {
                    val literal = list.items.drop(1).firstNotNullOfOrNull(::smtLiteralKey) ?: continue
                    step()
                    for (item in list.items.drop(1)) {
                        val name = (item as? SExpr.Atom)?.text?.takeUnless(::lexicalLiteral) ?: continue
                        val key = polynomialSymbol(name)
                        if (key !in literalValues) literalValues[key] = literal
                    }
                }
                head == "distinct" && list.items.size in 3..64 -> {
                    val names = list.items.drop(1).mapNotNull {
                        (it as? SExpr.Atom)?.text?.takeUnless(::lexicalLiteral)?.let(::polynomialSymbol)
                    }
                    for (i in names.indices) {
                        for (j in i + 1 until names.size) {
                            step()
                            distinctPairs += canonicalPair(names[i], names[j])
                        }
                    }
                }
                head == "not" && list.items.size == 2 -> {
                    val inner = list.items[1] as? SExpr.SList ?: continue
                    if ((inner.items.firstOrNull() as? SExpr.Atom)?.text == "=" && inner.items.size == 3) {
                        val left = (inner.items[1] as? SExpr.Atom)?.text?.takeUnless(::lexicalLiteral)
                            ?.let(::polynomialSymbol) ?: continue
                        val right = (inner.items[2] as? SExpr.Atom)?.text?.takeUnless(::lexicalLiteral)
                            ?.let(::polynomialSymbol) ?: continue
                        step()
                        distinctPairs += canonicalPair(left, right)
                    }
                }
            }
        }
    }

    private fun canonicalPair(a: String, b: String): Pair<String, String> = if (a <= b) a to b else b to a

    private fun provablyDistinct(left: String, right: String): Boolean {
        val leftKey = polynomialSymbol(left)
        val rightKey = polynomialSymbol(right)
        if (leftKey == rightKey) return false
        val leftLit = literalValues[leftKey]
        val rightLit = literalValues[rightKey]
        if (leftLit != null && rightLit != null && leftLit != rightLit) return true
        return canonicalPair(leftKey, rightKey) in distinctPairs
    }

    private fun provablyEqual(left: String, right: String): Boolean {
        val leftKey = polynomialSymbol(left)
        val rightKey = polynomialSymbol(right)
        if (leftKey == rightKey) return true
        val leftLit = literalValues[leftKey]
        return leftLit != null && leftLit == literalValues[rightKey]
    }

    private fun emitPairwiseCongruence(application: Application) {
        val argumentNames = application.arguments
        val result = SExpr.Atom(application.result)
        for (previousIndex in 0 until application.index) {
            step()
            val previous = application.function.applications[previousIndex]
            if (provablyEqual(previous.result, application.result)) continue
            var disjoint = false
            val equalArguments = ArrayList<SExpr>(argumentNames.size)
            for (index in argumentNames.indices) {
                step()
                val left = previous.arguments[index]
                val right = argumentNames[index]
                if (provablyDistinct(left, right)) {
                    disjoint = true
                    break
                }
                if (!provablyEqual(left, right)) {
                    equalArguments += expression("=", SExpr.Atom(left), SExpr.Atom(right))
                }
            }
            if (disjoint) continue
            val consequent = expression("=", SExpr.Atom(previous.result), result)
            output += groundCommand(
                "assert",
                when (equalArguments.size) {
                    0 -> consequent
                    1 -> expression("=>", equalArguments[0], consequent)
                    else -> expression("=>", expression("and", *equalArguments.toTypedArray()), consequent)
                },
            )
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
            for (argument in args) argument.sort?.checkpointStructure(cancellation)
            val sort = explicitSort ?: if (args.all { it.sort != null }) smtBuiltinResultSort(head,
                args.map { it.sort!! }, qualified?.let { sortScope.sourceSort(it.items[2]) }) else null
            Term(nextTerm++, SExpr.SList(listOf(head) + args.map { it.expression }),
                sort, identifierName(head) == "log" || args.any { it.partial })
        }

    private fun coerce(term: Term, sort: SmtSort): Term =
        if (term.sort == SmtSort.Int && sort == SmtSort.Real) intern(SExpr.Atom("to_real"), listOf(term)) else term

    private fun step() = cancellation.polynomialSourceCheckpoint(1)
}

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

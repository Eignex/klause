package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

internal data class SmtDatatypeCoordinate(val name: String, val sort: SmtSort.Uninterpreted)
internal data class SmtDatatypeAlternative(val constructor: Int, val fields: List<String>)
internal data class SmtDatatypeShape(val coordinate: SmtDatatypeCoordinate, val tag: String,
    val alternatives: List<SmtDatatypeAlternative>)
internal data class SmtDatatypeSelector(val coordinate: SmtDatatypeCoordinate, val constructor: Int,
    val field: Int, val result: String)
internal data class SmtDatatypeSelectorDefinition(val instance: SmtDatatypeInstance, val constructor: Int,
    val field: Int, val default: String)
internal data class SmtDatatypeReduction(val registry: SmtDatatypes,
    val shapes: List<SmtDatatypeShape>, val selectors: List<SmtDatatypeSelector>,
    val selectorDefinitions: List<SmtDatatypeSelectorDefinition>)

internal fun exposeSmtGroundDatatypes(input: SmtReduction, cancellation: ExecutionControl): SmtReduction =
    if (input.commands.any {
            (it as? SExpr.SList)?.polynomialHead() in setOf("declare-datatype", "declare-datatypes")
        }) SmtGroundDatatypeReducer(input, cancellation).reduce()
    else input

private class SmtGroundDatatypeReducer(private val input: SmtReduction, private val cancellation: ExecutionControl) {
    private data class Term(val sort: SmtSort, val expression: SExpr, val partial: Boolean = false)
    private data class Function(val parameters: List<SmtSort>, val result: SmtSort)
    private data class OperationApplication(val function: String, val arguments: List<String>)
    private class Versioned<T>(val version: Int, val value: T)
    private class Macro(val parameters: List<String>, val sorts: List<SmtSort>, val result: SmtSort,
        val body: SExpr, val visibleVersion: Int, val usage: SmtBindingUsage)
    private sealed interface Frame {
        class Evaluate(val expression: SExpr, val usage: SmtBindingUsage) : Frame
        class Combine(val identifier: SExpr, val name: String?, val qualification: SmtSort?,
            val tester: Boolean, val count: Int) : Frame
        class Let(val names: List<String>, val body: SExpr, val usage: SmtBindingUsage,
            val shared: BooleanArray?) : Frame
        class PushLocals(val names: List<String>, val terms: List<Term>) : Frame
        class PopLocals(val names: List<String>) : Frame
        class RestoreScope(val visibleVersion: Int, val locals: HashMap<String, ArrayDeque<Term>>) : Frame
        class Match(val cases: SExpr, val usage: SmtBindingUsage) : Frame
        class Branches(val shape: SmtDatatypeShape, val cases: List<SmtDatatypeCase>) : Frame
        class Coerce(val sort: SmtSort) : Frame
        class CacheNullary(val macro: Macro) : Frame
    }
    private val scope = SmtLibScope(cancellation, allowSolverSymbols = true)
    private val registry get() = scope.datatypes
    private val symbols = HashMap<String, Versioned<Term>>()
    private val functions = HashMap<String, Versioned<Function>>()
    private val macros = HashMap<String, Versioned<Macro>>()
    private var globalVersion = 0
    private val output = ArrayList<SExpr>()
    private val axioms = ArrayList<SExpr>()
    private val generated = ArrayList<SExpr>()
    private val usedNames = HashSet<String>()
    private val privateBindings = input.privateBindings.toMutableMap()
    private val operationNames = HashMap<Pair<SmtSort, String>, String>()
    private val operationValues = HashMap<OperationApplication, Term>()
    private val constructedShapes = HashMap<String, SmtDatatypeShape>()
    private val defined = LinkedHashMap<Pair<SExpr, SmtSort>, SmtDatatypeShape>()
    private val explicit = ArrayList<SmtDatatypeShape>()
    private val selectors = LinkedHashSet<SmtDatatypeSelector>()
    private val instances = HashSet<SmtSort>()
    private val selectorDefinitions = ArrayList<SmtDatatypeSelectorDefinition>()
    private val capturedAtoms = HashMap<Pair<SmtSort, String>, Term>()
    private val capturedLists = HashMap<Pair<SmtSort, SmtExpressionIdentity>, Term>()
    private val nullaryMacroCache = HashMap<Macro, Term>()
    private var hasLet = false
    private var nextName = 0

    fun reduce(): SmtReduction {
        collectNames()
        for (expression in input.commands) {
            step()
            val command = expression as SExpr.SList
            when (command.polynomialHead()) {
                "set-logic" -> {
                    scope.command(command)
                    output += command
                }
                "declare-datatype", "declare-datatypes" -> {
                    scope.command(command)
                    for ((name, arity) in registry.headers(command)) {
                        output += form("declare-sort", SExpr.Atom(name), SExpr.Atom(arity.toString()))
                    }
                }
                "declare-sort", "define-sort" -> {
                    scope.command(command)
                    output += command
                }
                "declare-const", "declare-fun" -> {
                    val name = command.polynomialName(1)
                    val parameters = if (command.polynomialHead() == "declare-fun") {
                        (command.items[2] as SExpr.SList).items.map(scope::sourceSort)
                    } else emptyList()
                    val result = scope.sourceSort(command.items.last())
                    scope.command(command)
                    for (sort in parameters + result) registerSort(sort)
                    if (parameters.isEmpty()) symbols[name] = Versioned(globalVersion++, Term(result, command.items[1]))
                    else functions[name] = Versioned(globalVersion++, Function(parameters, result))
                    output += command
                }
                "define-fun" -> {
                    scope.command(command)
                    val arguments = (command.items[2] as SExpr.SList).items
                    val parameters = arguments.map {
                        (it as SExpr.SList).polynomialName(0)
                    }
                    val sorts = arguments.map { scope.sourceSort((it as SExpr.SList).items[1]) }
                    val usage = if (hasLet || parameters.isNotEmpty()) {
                        analyzeSmtBindingUsage(command.items[4], parameters, ::step)
                    } else SmtBindingUsage.EMPTY
                    val macro = Macro(parameters, sorts, scope.sourceSort(command.items[3]),
                        command.items[4], globalVersion, usage)
                    macros[command.polynomialName(1)] = Versioned(globalVersion++, macro)
                }
                "assert", "minimize", "maximize" -> {
                    output += form(command.items[0], rewrite(command.items[1], globalVersion).expression)
                }
                "check-sat-assuming", "get-value" -> {
                    val version = globalVersion
                    val terms = (command.items[1] as SExpr.SList).items.map { rewrite(it, version).expression }
                    output += form(command.items[0], SExpr.SList(terms))
                }
                else -> output += command
            }
        }
        val declarations = ArrayList<SExpr>()
        val remaining = ArrayList<SExpr>()
        for (command in output) {
            step()
            val head = (command as? SExpr.SList)?.polynomialHead()
            if (head == "declare-sort" || head == "define-sort" ||
                head == "declare-const" || head == "declare-fun"
            ) {
                declarations += command
            } else {
                remaining += command
            }
        }
        val body = remaining.toMutableList()
        body.addAll(remaining.firstQueryPosition(), axioms)
        return input.copy(commands = declarations + generated + body, privateBindings = privateBindings.toMap(),
            datatypes = SmtDatatypeReduction(registry.snapshot(ExecutionControl.Never),
                explicit.toList() + defined.values, selectors.toList(), selectorDefinitions.toList()))
    }

    private fun visibleSymbol(name: String, visibleVersion: Int): Term? =
        symbols[name]?.takeIf { it.version < visibleVersion }?.value

    private fun visibleFunction(name: String, visibleVersion: Int): Function? =
        functions[name]?.takeIf { it.version < visibleVersion }?.value

    private fun visibleMacro(name: String, visibleVersion: Int): Macro? =
        macros[name]?.takeIf { it.version < visibleVersion }?.value

    private fun rewrite(expression: SExpr, visibleVersion: Int): Term {
        val work = ArrayDeque<Frame>()
        val values = ArrayDeque<Term>()
        var currentVersion = visibleVersion
        var currentLocals = HashMap<String, ArrayDeque<Term>>()
        fun lookupSymbol(name: String): Term? =
            currentLocals[name]?.lastOrNull() ?: visibleSymbol(name, currentVersion)
        fun pushLocals(names: List<String>, terms: List<Term>) {
            for (index in names.indices) {
                currentLocals.getOrPut(names[index]) { ArrayDeque() }.addLast(terms[index])
            }
        }
        fun popLocals(names: List<String>) {
            for (index in names.lastIndex downTo 0) {
                val name = names[index]
                val stack = currentLocals[name] ?: continue
                stack.removeLast()
                if (stack.isEmpty()) currentLocals.remove(name)
            }
        }
        val rootUsage = if (hasLet) analyzeSmtBindingUsage(expression, step = ::step) else SmtBindingUsage.EMPTY
        work.addLast(Frame.Evaluate(expression, rootUsage))
        fun pop(count: Int): List<Term> = List(count) { values.removeLast() }.reversed()
        while (work.isNotEmpty()) {
            step()
            when (val frame = work.removeLast()) {
                is Frame.Evaluate -> when (val node = frame.expression) {
                    is SExpr.Atom -> {
                        val name = polynomialSymbol(node.text)
                        val bound = lookupSymbol(name)
                        val macro = visibleMacro(name, currentVersion)?.takeIf { it.parameters.isEmpty() }
                        when {
                            lexicalLiteral(node.text) -> values.addLast(literal(node))
                            bound != null -> values.addLast(bound)
                            macro != null -> {
                                val cached = nullaryMacroCache[macro]
                                if (cached != null) values.addLast(cached) else {
                                    work.addLast(Frame.CacheNullary(macro))
                                    work.addLast(Frame.Coerce(macro.result))
                                    work.addLast(Frame.RestoreScope(currentVersion, currentLocals))
                                    currentVersion = macro.visibleVersion
                                    currentLocals = HashMap()
                                    work.addLast(Frame.Evaluate(macro.body, macro.usage))
                                }
                            }
                            else -> values.addLast(registry.resolve(name, emptyList())?.let {
                                constructor(it, emptyList())
                            } ?: literal(node))
                        }
                    }
                    is SExpr.SList -> {
                        val original = node.items.firstOrNull() ?: smtUnsupported("empty datatype expression")
                        val qualified = (original as? SExpr.SList)?.takeIf {
                            (it.items.firstOrNull() as? SExpr.Atom)?.text == "as"
                        }
                        val identifier = qualified?.items?.get(1) ?: original
                        val indexed = identifier as? SExpr.SList
                        val testerName = indexed?.takeIf {
                            (it.items.firstOrNull() as? SExpr.Atom)?.text == "_" && it.items.size == 3 &&
                                (it.items[1] as? SExpr.Atom)?.text == "is"
                        }?.polynomialName(2)
                        val tester = testerName != null
                        val name = when {
                            testerName != null -> testerName
                            identifier is SExpr.Atom -> polynomialSymbol(identifier.text)
                            else -> null
                        }
                        when ((original as? SExpr.Atom)?.text) {
                            "let" -> {
                                val bindings = (node.items[1] as SExpr.SList).items.map { it as SExpr.SList }
                                work.addLast(Frame.Let(bindings.map { it.polynomialName(0) }, node.items[2],
                                    frame.usage, frame.usage.sharedLetBindings(node)))
                                for (binding in bindings.asReversed()) {
                                    work.addLast(Frame.Evaluate(binding.items[1], frame.usage))
                                }
                            }
                            "!" -> work.addLast(Frame.Evaluate(node.items[1], frame.usage))
                            "match" -> {
                                work.addLast(Frame.Match(node.items[2], frame.usage))
                                work.addLast(Frame.Evaluate(node.items[1], frame.usage))
                            }
                            "as" -> {
                                val constant = node.polynomialName(1)
                                val sort = scope.sourceSort(node.items[2])
                                val macro = visibleMacro(constant, currentVersion)
                                if (macro != null) {
                                    val cached = if (macro.parameters.isEmpty()) nullaryMacroCache[macro] else null
                                    if (cached != null) values.addLast(cached) else {
                                        if (macro.parameters.isEmpty()) work.addLast(Frame.CacheNullary(macro))
                                        work.addLast(Frame.Coerce(macro.result))
                                        work.addLast(Frame.RestoreScope(currentVersion, currentLocals))
                                        currentVersion = macro.visibleVersion
                                        currentLocals = HashMap()
                                        work.addLast(Frame.Evaluate(macro.body, macro.usage))
                                    }
                                    continue
                                }
                                val term = lookupSymbol(constant) ?: registry.resolve(constant,
                                    emptyList(), sort)?.let { constructor(it, emptyList()) }
                                    ?: smtUnsupported("ambiguous qualified datatype constant")
                                values.addLast(term)
                            }
                            "_" -> {
                                val width = node.polynomialAtom(2).toIntOrNull()
                                    ?: smtUnsupported("invalid indexed bitvector constant")
                                values.addLast(Term(SmtSort.BitVector(width), node))
                            }
                            else -> {
                                work.addLast(Frame.Combine(identifier, name,
                                    qualified?.let { scope.sourceSort(it.items[2]) }, tester,
                                    node.items.size - 1))
                                for (argument in node.items.drop(1).asReversed()) {
                                    work.addLast(Frame.Evaluate(argument, frame.usage))
                                }
                            }
                        }
                    }
                }
                is Frame.Let -> {
                    val evaluated = pop(frame.names.size).mapIndexed { index, term ->
                        if (frame.shared?.getOrNull(index) == true) shareBinding(term) else term
                    }
                    work.addLast(Frame.PopLocals(frame.names))
                    pushLocals(frame.names, evaluated)
                    work.addLast(Frame.Evaluate(frame.body, frame.usage))
                }
                is Frame.PushLocals -> pushLocals(frame.names, frame.terms)
                is Frame.PopLocals -> popLocals(frame.names)
                is Frame.RestoreScope -> {
                    currentVersion = frame.visibleVersion
                    currentLocals = frame.locals
                }
                is Frame.Combine -> {
                    val arguments = pop(frame.count)
                    val macro = frame.name?.let { visibleMacro(it, currentVersion) }
                    if (macro != null) {
                        val selected = arguments.indices.map { index ->
                            val coerced = coerce(arguments[index], macro.sorts[index])
                            if (macro.usage.sharedParams[index]) shareBinding(coerced) else coerced
                        }
                        work.addLast(Frame.Coerce(macro.result))
                        work.addLast(Frame.RestoreScope(currentVersion, currentLocals))
                        currentVersion = macro.visibleVersion
                        currentLocals = HashMap(macro.parameters.size * 2)
                        pushLocals(macro.parameters, selected)
                        work.addLast(Frame.Evaluate(macro.body, macro.usage))
                    } else values.addLast(combine(frame, arguments, currentVersion))
                }
                is Frame.Coerce -> values.addLast(coerce(values.removeLast(), frame.sort))
                is Frame.CacheNullary -> {
                    val result = shareBinding(values.removeLast())
                    if (!result.partial) nullaryMacroCache[frame.macro] = result
                    values.addLast(result)
                }
                is Frame.Match -> {
                    val scrutinee = capture(values.removeLast())
                    val instance = registry.instance(scrutinee.sort) ?: smtUnsupported("match expects datatype")
                    val shape = define(scrutinee)
                    val cases = registry.cases(scrutinee.sort, frame.cases)
                    work.addLast(Frame.Branches(shape, cases))
                    for (case in cases.asReversed()) {
                        val arguments = if (case.constructor == null) listOf(scrutinee) else {
                            instance.constructors[case.constructor].fields.mapIndexed { index, field ->
                                operation(instance, "selector:${case.constructor}:$index", listOf(scrutinee),
                                    field.sort)
                            }
                        }
                        if (case.variables.isEmpty()) {
                            work.addLast(Frame.Evaluate(case.body, frame.usage))
                        } else {
                            work.addLast(Frame.PopLocals(case.variables))
                            work.addLast(Frame.Evaluate(case.body, frame.usage))
                            work.addLast(Frame.PushLocals(case.variables, arguments))
                        }
                    }
                }
                is Frame.Branches -> {
                    val branches = pop(frame.cases.size)
                    var result = branches.last().expression
                    for (index in frame.cases.lastIndex - 1 downTo 0) {
                        val constructor = frame.cases[index].constructor
                            ?: smtUnsupported("non-final catch-all pattern")
                        result = form("ite", form("=", SExpr.Atom(frame.shape.tag), SExpr.Atom(constructor.toString())),
                            branches[index].expression, result)
                    }
                    val sort = if (branches.any { it.sort == SmtSort.Real }) SmtSort.Real else branches.first().sort
                    values.addLast(Term(sort, result, branches.any { it.partial }))
                }
            }
        }
        return values.single()
    }

    private fun coerce(term: Term, sort: SmtSort): Term = if (term.sort == SmtSort.Int && sort == SmtSort.Real)
        Term(SmtSort.Real, form("to_real", term.expression), term.partial) else term

    private fun combine(frame: Frame.Combine, arguments: List<Term>, visibleVersion: Int): Term {
        val operator = registry.resolve(frame.name ?: "", arguments.map { it.sort }, frame.qualification, frame.tester)
        if (operator != null) return when {
            operator.tester -> {
                val shape = define(capture(arguments.single()))
                val known = shape.alternatives.singleOrNull()
                Term(SmtSort.Bool, if (known != null) SExpr.Atom((known.constructor == operator.constructor).toString())
                else form("=", SExpr.Atom(shape.tag), SExpr.Atom(operator.constructor.toString())))
            }
            operator.selector != null -> {
                val value = capture(arguments.single())
                val known = define(value).alternatives.singleOrNull()
                if (known?.constructor == operator.constructor)
                    Term(operator.result, SExpr.Atom(known.fields[operator.selector]))
                else operation(operator.instance, "selector:${operator.constructor}:${operator.selector}",
                    listOf(value), operator.result)
            }
            else -> constructor(operator, arguments)
        }
        val function = frame.name?.let { visibleFunction(it, visibleVersion) }
        val sort = function?.result
            ?: smtBuiltinResultSort(frame.identifier, arguments.map { it.sort }, frame.qualification)
            ?: smtUnsupported("unsupported datatype scalar expression")
        val identifier = if (function == null)
            smtBuiltinIdentifierAtRank(frame.identifier, arguments.map { it.sort }, sort) else frame.identifier
        val partial = (function == null && frame.name == "log") || arguments.any { it.partial }
        return Term(sort, form(identifier, *arguments.map { it.expression }.toTypedArray()), partial)
    }

    private fun constructor(operator: SmtDatatypeOperator, arguments: List<Term>): Term {
        val values = arguments.mapIndexed { index, argument ->
            val expected = operator.arguments[index]
            capture(if (expected == SmtSort.Real && argument.sort == SmtSort.Int)
                Term(SmtSort.Real, form("to_real", argument.expression), argument.partial) else argument)
        }
        val result = operation(operator.instance, "constructor:${operator.constructor}", values, operator.instance.sort)
        if (result.name() in constructedShapes) return result
        val tag = operation(operator.instance, "tag", listOf(result), SmtSort.Int)
        val conditions = constructorSpec(operator.instance, operator.constructor, result, values, tag)
        axioms += form("assert", form("and", *conditions.toTypedArray()))
        val shape = SmtDatatypeShape(SmtDatatypeCoordinate(result.name(), operator.instance.sort), tag.name(),
            listOf(SmtDatatypeAlternative(operator.constructor, values.map { it.name() })))
        constructedShapes[result.name()] = shape
        explicit += shape
        return result
    }

    private fun define(value: Term): SmtDatatypeShape {
        step()
        constructedShapes[value.name()]?.let { return it }
        value.sort.checkpointStructure(cancellation)
        return defined.getOrPut(value.expression to value.sort) {
            val instance = registry.instance(value.sort) ?: smtUnsupported("datatype constructor expected")
            val tag = operation(instance, "tag", listOf(value), SmtSort.Int)
            val alternatives = ArrayList<SmtDatatypeAlternative>()
            val disjunction = instance.constructors.mapIndexed { index, constructor ->
                step()
                val fields = constructor.fields.map { fresh(it.sort) }
                alternatives += SmtDatatypeAlternative(index, fields.map { it.name() })
                form("and", *constructorSpec(instance, index, value, fields, tag).toTypedArray())
            }
            axioms += form("assert", form("or", *disjunction.toTypedArray()))
            SmtDatatypeShape(SmtDatatypeCoordinate(value.name(), instance.sort), tag.name(), alternatives)
        }
    }

    private fun constructorSpec(instance: SmtDatatypeInstance, index: Int, value: Term,
        fields: List<Term>, tag: Term): List<SExpr> = buildList {
        add(form("=", tag.expression, SExpr.Atom(index.toString())))
        val reconstructed = operation(instance, "constructor:$index", fields, instance.sort)
        add(form("=", value.expression, reconstructed.expression))
        for ((fieldIndex, field) in fields.withIndex()) {
            step()
            val selector = operation(instance, "selector:$index:$fieldIndex", listOf(value), field.sort)
            add(form("=", selector.expression, field.expression))
            val child = registry.instance(field.sort)
            if (child != null) {
                val parentDepth = operation(instance, "depth", listOf(value), SmtSort.Int)
                val childDepth = operation(child, "depth", listOf(field), SmtSort.Int)
                add(form(">", parentDepth.expression, childDepth.expression))
            }
        }
    }

    private fun operation(instance: SmtDatatypeInstance, operation: String, args: List<Term>, result: SmtSort): Term {
        step()
        register(instance)
        instance.sort.checkpointStructure(cancellation)
        val name = operationNames.getOrPut(instance.sort to operation) {
            freshName().also { name ->
                generated += form("declare-fun", SExpr.Atom(name), SExpr.SList(args.map { sortSyntax(it.sort) }),
                    sortSyntax(result))
            }
        }
        val application = OperationApplication(name, args.map { it.name() })
        operationValues[application]?.let { return it }
        val expression = if (args.isEmpty()) SExpr.Atom(name)
        else form(name, *args.map { it.expression }.toTypedArray())
        val captured = capture(Term(result, expression))
        operationValues[application] = captured
        if (operation.startsWith("selector:")) {
            val parts = operation.split(':')
            selectors += SmtDatatypeSelector(SmtDatatypeCoordinate(args.single().name(), instance.sort),
                parts[1].toInt(), parts[2].toInt(), captured.name())
        }
        return captured
    }

    private fun shareBinding(term: Term): Term {
        if (term.partial || isTrivialSmtValue(term.expression)) return term
        return capture(term)
    }

    private fun capture(term: Term): Term {
        if (term.partial) {
            smtUnsupported("datatype capture requires total arguments outside the partial real extension")
        }
        val expr = term.expression
        if (expr is SExpr.Atom) {
            if (!lexicalLiteral(expr.text) && polynomialSymbol(expr.text) in symbols) return term
            return capturedAtoms.getOrPut(term.sort to expr.text) {
                fresh(term.sort).also { axioms += form("assert", form("=", it.expression, expr)) }
            }
        }
        return capturedLists.getOrPut(term.sort to SmtExpressionIdentity(expr)) {
            fresh(term.sort).also { axioms += form("assert", form("=", it.expression, expr)) }
        }
    }

    private fun fresh(sort: SmtSort): Term {
        step()
        val name = freshName()
        generated += form("declare-const", SExpr.Atom(name), sortSyntax(sort))
        privateBindings[name] = SmtReconstruction.Scalar(name, sort)
        val term = Term(sort, SExpr.Atom(name))
        symbols[name] = Versioned(globalVersion++, term)
        return term
    }

    private fun registerSort(root: SmtSort) {
        val pending = ArrayDeque<SmtSort>()
        pending.addLast(root)
        while (pending.isNotEmpty()) {
            step()
            when (val sort = pending.removeLast()) {
                is SmtSort.Array -> {
                    pending.addLast(sort.index)
                    pending.addLast(sort.element)
                }
                is SmtSort.Uninterpreted -> registry.instance(sort)?.let(::register)
                else -> Unit
            }
        }
    }

    private fun register(instance: SmtDatatypeInstance) {
        instance.sort.checkpointStructure(cancellation)
        if (!instances.add(instance.sort)) return
        if (instance.constructors.size == 1) return
        for ((constructor, definition) in instance.constructors.withIndex()) {
            for ((field, selector) in definition.fields.withIndex()) {
                step()
                selectorDefinitions += SmtDatatypeSelectorDefinition(instance, constructor, field,
                    fresh(selector.sort).name())
            }
        }
    }

    private fun freshName(): String = generateSequence { "@klause.adt.${nextName++}" }.first(usedNames::add)

    private fun literal(expression: SExpr.Atom): Term {
        val text = expression.text
        val sort = when {
            text in setOf("true", "false") -> SmtSort.Bool
            text.startsWith("#b") -> SmtSort.BitVector(text.length - 2)
            text.startsWith("#x") -> SmtSort.BitVector((text.length - 2) * 4)
            text == "pi" || '.' in text -> SmtSort.Real
            text.isNotEmpty() && text.all { it in '0'..'9' } -> SmtSort.Int
            else -> smtUnsupported("unbound datatype-lowering symbol '$text'")
        }
        return Term(sort, expression)
    }

    private fun lexicalLiteral(text: String): Boolean = text in setOf("true", "false") ||
        text.startsWith("#b") || text.startsWith("#x") ||
        (text.isNotEmpty() && text.all { it in '0'..'9' }) ||
        text.indexOf('.').let { dot ->
            dot > 0 && dot < text.lastIndex && text.indices.all { it == dot || text[it] in '0'..'9' }
        }

    private fun collectNames() = input.commands.forEachAtom(::step) {
        if (it.text == "let") hasLet = true
        usedNames += polynomialSymbol(it.text)
    }

    private fun Term.name() = (expression as SExpr.Atom).text
    private fun step() = cancellation.polynomialSourceCheckpoint(1)
}

private fun form(head: String, vararg args: SExpr): SExpr.SList = form(SExpr.Atom(head), *args)
private fun form(head: SExpr, vararg args: SExpr): SExpr.SList = SExpr.SList(listOf(head) + args)
private fun sortSyntax(sort: SmtSort): SExpr = SExprReader(sort.toSmtLib()).readAll().single()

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
    private data class Macro(val parameters: List<String>, val sorts: List<SmtSort>, val result: SmtSort,
        val body: SExpr, val environment: Environment)
    private data class Environment(val symbols: Map<String, Term>, val functions: Map<String, Function>,
        val macros: Map<String, Macro>)
    private sealed interface Frame {
        data class Evaluate(val expression: SExpr, val environment: Environment) : Frame
        data class Combine(val identifier: SExpr, val name: String?, val qualification: SmtSort?,
            val tester: Boolean, val count: Int, val environment: Environment) : Frame
        data class Let(val names: List<String>, val body: SExpr, val environment: Environment) : Frame
        data class Match(val cases: SExpr, val environment: Environment) : Frame
        data class Branches(val shape: SmtDatatypeShape, val cases: List<SmtDatatypeCase>) : Frame
        data class Coerce(val sort: SmtSort) : Frame
    }
    private val scope = SmtLibScope(cancellation, allowSolverSymbols = true)
    private val registry get() = scope.datatypes
    private val symbols = LinkedHashMap<String, Term>()
    private val functions = LinkedHashMap<String, Function>()
    private val macros = LinkedHashMap<String, Macro>()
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
    private var nextName = 0

    fun reduce(): SmtReduction {
        collectNames()
        for (expression in input.commands) {
            step()
            val command = expression as SExpr.SList
            when (command.polynomialHead()) {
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
                    if (parameters.isEmpty()) symbols[name] = Term(result, command.items[1])
                    else functions[name] = Function(parameters, result)
                    output += command
                }
                "define-fun" -> {
                    scope.command(command)
                    val arguments = (command.items[2] as SExpr.SList).items
                    val parameters = arguments.map {
                        (it as SExpr.SList).polynomialName(0)
                    }
                    val sorts = arguments.map { scope.sourceSort((it as SExpr.SList).items[1]) }
                    macros[command.polynomialName(1)] = Macro(parameters, sorts, scope.sourceSort(command.items[3]),
                        command.items[4], environment())
                }
                "assert", "minimize", "maximize" -> {
                    output += form(command.items[0], rewrite(command.items[1], environment()).expression)
                }
                "check-sat-assuming", "get-value" -> {
                    val terms = (command.items[1] as SExpr.SList).items.map { rewrite(it, environment()).expression }
                    output += form(command.items[0], SExpr.SList(terms))
                }
                else -> output += command
            }
        }
        val declarations = output.filter {
            (it as? SExpr.SList)?.polynomialHead() in
                setOf("declare-sort", "define-sort", "declare-const", "declare-fun")
        }
        val remaining = output.filter { it !in declarations }
        val query = remaining.indexOfFirst {
            (it as? SExpr.SList)?.polynomialHead() in
                setOf("check-sat", "check-sat-assuming", "get-model", "get-value", "exit")
        }
        val body = remaining.toMutableList()
        body.addAll(if (query < 0) body.size else query, axioms)
        return input.copy(commands = declarations + generated + body, privateBindings = privateBindings.toMap(),
            datatypes = SmtDatatypeReduction(registry.snapshot(ExecutionControl.Never),
                explicit.toList() + defined.values, selectors.toList(), selectorDefinitions.toList()))
    }

    private fun environment() = Environment(symbols.toMap(), functions.toMap(), macros.toMap())

    private fun rewrite(expression: SExpr, environment: Environment): Term {
        val work = ArrayDeque<Frame>()
        val values = ArrayDeque<Term>()
        work.addLast(Frame.Evaluate(expression, environment))
        fun pop(count: Int): List<Term> = List(count) { values.removeLast() }.reversed()
        while (work.isNotEmpty()) {
            step()
            when (val frame = work.removeLast()) {
                is Frame.Evaluate -> when (val node = frame.expression) {
                    is SExpr.Atom -> {
                        val name = polynomialSymbol(node.text)
                        val bound = frame.environment.symbols[name]
                        val macro = frame.environment.macros[name]?.takeIf { it.parameters.isEmpty() }
                        when {
                            lexicalLiteral(node.text) -> values.addLast(literal(node))
                            bound != null -> values.addLast(bound)
                            macro != null -> {
                                work.addLast(Frame.Coerce(macro.result))
                                work.addLast(Frame.Evaluate(macro.body, macro.environment))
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
                                    frame.environment))
                                for (binding in bindings.asReversed()) {
                                    work.addLast(Frame.Evaluate(binding.items[1], frame.environment))
                                }
                            }
                            "!" -> work.addLast(Frame.Evaluate(node.items[1], frame.environment))
                            "match" -> {
                                work.addLast(Frame.Match(node.items[2], frame.environment))
                                work.addLast(Frame.Evaluate(node.items[1], frame.environment))
                            }
                            "as" -> {
                                val constant = node.polynomialName(1)
                                val sort = scope.sourceSort(node.items[2])
                                val macro = frame.environment.macros[constant]
                                if (macro != null) {
                                    work.addLast(Frame.Coerce(macro.result))
                                    work.addLast(Frame.Evaluate(macro.body, macro.environment))
                                    continue
                                }
                                val term = frame.environment.symbols[constant] ?: registry.resolve(constant,
                                    emptyList(), sort)?.let { constructor(it, emptyList()) }
                                    ?: smtUnsupported("ambiguous qualified datatype constant")
                                values.addLast(term)
                            }
                            "_" -> {
                                val sort = smtIndexedBitVectorSort(node, emptyList())
                                    ?: smtIndexedFloatingPointSort(node, emptyList())
                                    ?: smtUnsupported("invalid indexed constant")
                                values.addLast(Term(sort, node))
                            }
                            else -> {
                                work.addLast(Frame.Combine(identifier, name,
                                    qualified?.let { scope.sourceSort(it.items[2]) }, tester,
                                    node.items.size - 1, frame.environment))
                                for (argument in node.items.drop(1).asReversed()) {
                                    work.addLast(Frame.Evaluate(argument, frame.environment))
                                }
                            }
                        }
                    }
                }
                is Frame.Let -> {
                    val locals = frame.names.zip(pop(frame.names.size))
                    work.addLast(Frame.Evaluate(frame.body,
                        frame.environment.copy(symbols = frame.environment.symbols + locals)))
                }
                is Frame.Combine -> {
                    val arguments = pop(frame.count)
                    val macro = frame.environment.macros[frame.name]
                    if (macro != null) {
                        val selected = arguments.indices.map { coerce(arguments[it], macro.sorts[it]) }
                        work.addLast(Frame.Coerce(macro.result))
                        work.addLast(Frame.Evaluate(macro.body, macro.environment.copy(symbols =
                            macro.environment.symbols + macro.parameters.zip(selected))))
                    } else values.addLast(combine(frame, arguments))
                }
                is Frame.Coerce -> values.addLast(coerce(values.removeLast(), frame.sort))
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
                        work.addLast(Frame.Evaluate(case.body, frame.environment.copy(symbols =
                            frame.environment.symbols + case.variables.zip(arguments))))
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

    private fun combine(frame: Frame.Combine, arguments: List<Term>): Term {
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
        val function = frame.environment.functions[frame.name]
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

    private fun capture(term: Term): Term {
        if (term.partial) {
            smtUnsupported("datatype capture requires total arguments outside the partial real extension")
        }
        if (term.expression is SExpr.Atom && !lexicalLiteral(term.expression.text) &&
            polynomialSymbol(term.expression.text) in symbols) return term
        return fresh(term.sort).also { axioms += form("assert", form("=", it.expression, term.expression)) }
    }

    private fun fresh(sort: SmtSort): Term {
        step()
        val name = freshName()
        generated += form("declare-const", SExpr.Atom(name), sortSyntax(sort))
        privateBindings[name] = SmtReconstruction.Scalar(name, sort)
        val term = Term(sort, SExpr.Atom(name))
        symbols[name] = term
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

    private fun freshName(): String {
        var name: String
        do {
            name = "@klause.adt.${nextName++}"
        } while (!usedNames.add(name))
        return name
    }

    private fun literal(expression: SExpr.Atom): Term {
        val text = expression.text
        val sort = when {
            text in setOf("true", "false") -> SmtSort.Bool
            text.startsWith("#b") -> SmtSort.BitVector(text.length - 2)
            text.startsWith("#x") -> SmtSort.BitVector((text.length - 2) * 4)
            smtFloatingPointLiteralSort(polynomialSymbol(text)) != null -> SmtSort.RoundingMode
            text == "pi" || '.' in text -> SmtSort.Real
            text.isNotEmpty() && text.all { it in '0'..'9' } -> SmtSort.Int
            else -> smtUnsupported("unbound datatype-lowering symbol '$text'")
        }
        return Term(sort, expression)
    }

    private fun lexicalLiteral(text: String): Boolean = text in setOf("true", "false") ||
        text.startsWith("#b") || text.startsWith("#x") ||
        smtFloatingPointLiteralSort(polynomialSymbol(text)) != null ||
        (text.isNotEmpty() && text.all { it in '0'..'9' }) ||
        text.indexOf('.').let { dot ->
            dot > 0 && dot < text.lastIndex && text.indices.all { it == dot || text[it] in '0'..'9' }
        }

    private fun collectNames() {
        val work = ArrayDeque<SExpr>()
        input.commands.forEach(work::addLast)
        while (work.isNotEmpty()) {
            step()
            when (val expression = work.removeLast()) {
                is SExpr.Atom -> usedNames += polynomialSymbol(expression.text)
                is SExpr.SList -> expression.items.forEach(work::addLast)
            }
        }
    }

    private fun Term.name() = (expression as SExpr.Atom).text
    private fun step() = cancellation.polynomialSourceCheckpoint(1)
}

private fun form(head: String, vararg args: SExpr): SExpr.SList = form(SExpr.Atom(head), *args)
private fun form(head: SExpr, vararg args: SExpr): SExpr.SList = SExpr.SList(listOf(head) + args)
private fun sortSyntax(sort: SmtSort): SExpr = SExprReader(sort.toSmtLib()).readAll().single()

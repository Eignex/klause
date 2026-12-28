package com.eignex.klause.formats.smtlib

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

private class SmtGroundDatatypeReducer(private val input: SmtReduction, cancellation: ExecutionControl) :
    SmtTermWalk<SmtGroundDatatypeReducer.Term, SmtSort>(cancellation) {
    data class Term(val sort: SmtSort, val expression: SExpr, val partial: Boolean = false)
    private class FunctionBinding(val result: SmtSort) : SmtBinding<Term, SmtSort>()
    private data class OperationApplication(val function: String, val arguments: List<String>)

    private val scope = SmtLibScope(cancellation, allowSolverSymbols = true)
    private val registry get() = scope.datatypes
    private val output = ArrayList<SExpr>()
    private val axioms = ArrayList<SExpr>()
    private val generated = ArrayList<SExpr>()
    private val usedNames = collectNames(input.commands)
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
    private var nextName = 0

    fun reduce(): SmtReduction {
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
                    bindings[name] = if (parameters.isEmpty()) SmtBinding(Term(result, command.items[1]))
                    else FunctionBinding(result)
                    output += command
                }
                "define-fun" -> {
                    scope.command(command)
                    define(command, scope::sourceSort)
                }
                "assert", "minimize", "maximize" -> {
                    output += form(command.items[0], evaluate(command.items[1]).expression)
                }
                "check-sat-assuming", "get-value" -> {
                    val terms = (command.items[1] as SExpr.SList).items.map { evaluate(it).expression }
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

    override fun literal(node: SExpr.Atom): Term? = if (lexicalLiteral(node.text)) constant(node) else null

    override fun unbound(node: SExpr.Atom): Term =
        registry.resolve(polynomialSymbol(node.text), emptyList())?.let { constructor(it, emptyList()) }
            ?: constant(node)

    override fun application(node: SExpr.SList) {
        val head = node.items.firstOrNull() ?: smtUnsupported("empty datatype expression")
        when ((head as? SExpr.Atom)?.text) {
            "match" -> match(node)
            "as" -> qualifiedConstant(node)
            "_" -> {
                val width = node.polynomialAtom(2).toIntOrNull()
                    ?: smtUnsupported("invalid indexed bitvector constant")
                push(Term(SmtSort.BitVector(width), node))
            }
            else -> applyOperator(head, node.items.drop(1))
        }
    }

    private fun qualifiedConstant(node: SExpr.SList) {
        val selected = node.items[1]
        if (selected !is SExpr.Atom) return schedule(selected)
        val constant = polynomialSymbol(selected.text)
        literal(selected)?.let { return push(it) }
        lookup(constant)?.let { return push(it) }
        val macro = visible(constant)?.macro
        if (macro != null) return callNullary(macro)
        val sort = scope.sourceSort(node.items[2])
        push(registry.resolve(constant, emptyList(), sort)?.let { constructor(it, emptyList()) }
            ?: if (constant in setOf("true", "false", "pi")) constant(SExpr.Atom(constant))
            else smtUnsupported("ambiguous qualified datatype constant"))
    }

    private fun applyOperator(head: SExpr, arguments: List<SExpr>) {
        val qualified = (head as? SExpr.SList)?.takeIf { (it.items.firstOrNull() as? SExpr.Atom)?.text == "as" }
        val identifier = qualified?.items?.get(1) ?: head
        val testerName = (identifier as? SExpr.SList)?.takeIf {
            (it.items.firstOrNull() as? SExpr.Atom)?.text == "_" && it.items.size == 3 &&
                (it.items[1] as? SExpr.Atom)?.text == "is"
        }?.polynomialName(2)
        val name = testerName ?: (identifier as? SExpr.Atom)?.text?.let(::polynomialSymbol)
        val qualification = qualified?.let { scope.sourceSort(it.items[2]) }
        val macro = name?.let(::visible)?.macro
        if (macro != null) call(macro, arguments)
        else withOperands(arguments) { push(combine(identifier, name, qualification, testerName != null, it)) }
    }

    private fun match(node: SExpr.SList) = withOperands(listOf(node.items[1])) { (value) ->
        val scrutinee = capture(value)
        val instance = registry.instance(scrutinee.sort) ?: smtUnsupported("match expects datatype")
        val shape = define(scrutinee)
        val cases = registry.cases(scrutinee.sort, node.items[2])
        defer { push(select(shape, cases, pop(cases.size))) }
        for (case in cases.asReversed()) {
            val arguments = if (case.constructor == null) listOf(scrutinee) else {
                instance.constructors[case.constructor].fields.mapIndexed { index, field ->
                    operation(instance, "selector:${case.constructor}:$index", listOf(scrutinee), field.sort)
                }
            }
            if (case.variables.isEmpty()) schedule(case.body) else {
                defer { unbind(case.variables) }
                schedule(case.body)
                defer { bind(case.variables, arguments) }
            }
        }
    }

    private fun select(shape: SmtDatatypeShape, cases: List<SmtDatatypeCase>, branches: List<Term>): Term {
        var result = branches.last().expression
        for (index in cases.lastIndex - 1 downTo 0) {
            val constructor = cases[index].constructor ?: smtUnsupported("non-final catch-all pattern")
            result = form("ite", form("=", SExpr.Atom(shape.tag), SExpr.Atom(constructor.toString())),
                branches[index].expression, result)
        }
        val sort = if (branches.any { it.sort == SmtSort.Real }) SmtSort.Real else branches.first().sort
        return Term(sort, result, branches.any { it.partial })
    }

    override fun coerce(value: Term, sort: SmtSort): Term = if (value.sort == SmtSort.Int && sort == SmtSort.Real)
        Term(SmtSort.Real, form("to_real", value.expression), value.partial) else value

    private fun combine(identifier: SExpr, name: String?, qualification: SmtSort?, tester: Boolean,
        arguments: List<Term>): Term {
        val operator = registry.resolve(name ?: "", arguments.map { it.sort }, qualification, tester)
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
        val function = name?.let(::visible) as? FunctionBinding
        val sort = function?.result
            ?: smtBuiltinResultSort(identifier, arguments.map { it.sort }, qualification)
            ?: smtUnsupported("unsupported datatype scalar expression")
        val head = if (function == null)
            smtBuiltinIdentifierAtRank(identifier, arguments.map { it.sort }, sort) else identifier
        val partial = (function == null && name == "log") || arguments.any { it.partial }
        return Term(sort, form(head, *arguments.map { it.expression }.toTypedArray()), partial)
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

    override fun cacheable(value: Term): Boolean = !value.partial

    override fun share(value: Term): Term =
        if (value.partial || isTrivialSmtValue(value.expression)) value else capture(value)

    private fun capture(term: Term): Term {
        if (term.partial) {
            smtUnsupported("datatype capture requires total arguments outside the partial real extension")
        }
        val expr = term.expression
        if (expr is SExpr.Atom) {
            if (!lexicalLiteral(expr.text) && bindings[polynomialSymbol(expr.text)]?.value != null) return term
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
        bindings[name] = SmtBinding(term)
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

    private fun constant(expression: SExpr.Atom): Term {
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

    private fun Term.name() = (expression as SExpr.Atom).text
}

private fun form(head: String, vararg args: SExpr): SExpr.SList = form(SExpr.Atom(head), *args)
private fun form(head: SExpr, vararg args: SExpr): SExpr.SList = SExpr.SList(listOf(head) + args)
private fun sortSyntax(sort: SmtSort): SExpr = SExprReader(sort.toSmtLib()).readAll().single()

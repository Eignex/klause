package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

internal fun reduceSmtGroundArrays(input: SmtReduction, cancellation: ExecutionControl): SmtReduction {
    val work = ArrayDeque<SExpr>()
    for (expression in input.commands) {
        cancellation.polynomialSourceCheckpoint(1)
        val command = expression as? SExpr.SList ?: continue
        if (command.polynomialHead() in setOf("declare-const", "declare-fun")) work.addLast(command.items.last())
    }
    while (work.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        when (val sort = work.removeLast()) {
            is SExpr.Atom -> Unit
            is SExpr.SList -> {
                if (sort.polynomialHead() == "Array") return SmtGroundArrayReducer(input, cancellation).reduce()
                sort.items.drop(1).forEach(work::addLast)
            }
        }
    }
    return input
}

private class SmtGroundArrayReducer(private val input: SmtReduction, private val cancellation: ExecutionControl) {
    private data class Term(val id: Int, val sort: SmtSort, val expression: SExpr)
    private data class Node(val head: SExpr, val arguments: List<Int>)
    private class ArrayTerm(val term: Term, val operator: String, val arguments: List<Term>) {
        val reads = LinkedHashMap<Int, Read>()
        val peers = LinkedHashSet<ArrayTerm>()
        val agreements = ArrayList<Agreement>()
    }
    private data class PairKey(val first: Int, val second: Int)
    private class Equality(val left: Term, val right: Term, val flag: Term)
    private data class Agreement(val left: ArrayTerm, val right: ArrayTerm, val guard: SExpr)
    private class Read(val array: ArrayTerm, val index: Term, val value: Term) {
        var processed = false
    }
    private data class Frame(val expression: SExpr, val combine: Boolean)

    private val output = ArrayList<SExpr>()
    private val sortScope = SmtLibScope(cancellation)
    private val axioms = ArrayList<SExpr>()
    private val symbols = LinkedHashMap<String, Term>()
    private val nodes = HashMap<Node, Term>()
    private val arrays = LinkedHashMap<Int, ArrayTerm>()

    private val atoms = HashMap<Pair<String, SmtSort>, Term>()
    private val equalities = LinkedHashMap<PairKey, Equality>()
    private val agreements = HashSet<Agreement>()
    private val pendingAgreements = ArrayDeque<Agreement>()
    private val pendingReads = ArrayDeque<Read>()
    private val captures = HashMap<Int, Term>()
    private val defaults = LinkedHashMap<SmtSort, Term>()
    private val sourceBindings = input.bindings.associateByTo(LinkedHashMap()) { polynomialSymbol(it.key) }
    private val privateBindings = input.privateBindings.toMutableMap()
    private val usedNames = HashSet<String>()
    private var nextTerm = 0
    private var nextName = 0
    private var queryPosition: Int? = null

    fun reduce(): SmtReduction {
        collectNames()
        for (expression in input.commands) {
            step()
            val command = expression as SExpr.SList
            when (command.polynomialHead()) {
                "declare-sort", "define-sort" -> {
                    sortScope.command(command)
                    append(expression)
                }
                "declare-const", "declare-fun" -> declare(command)
                "assert", "minimize", "maximize" ->
                    output += form(command.items[0], rewrite(command.items[1]).expression)
                "check-sat-assuming", "get-value" -> {
                    val values = (command.items[1] as SExpr.SList).items.map { rewrite(it).expression }
                    append(form(command.items[0], SExpr.SList(values)))
                }
                "define-fun" -> smtUnsupported("array reduction requires expanded ground definitions")
                else -> append(expression)
            }
        }
        close()
        val checks = ArrayList<SmtSourceCheck>()
        checks.addAll(input.checks)
        for (equality in equalities.values) {
            step()
            checks += SmtArrayEqualityCheck(equality.flag.expressionName(),
                equality.left.expressionName(), equality.right.expressionName())
        }
        val originalArrays = arrays.values.toList()
        for (array in originalArrays) {
            registerDefaults((array.term.sort as SmtSort.Array).element)
        }
        for (array in arrays.values) {
            step()
            reconstruct(array, checks)
        }
        output.addAll(queryPosition ?: output.size, axioms)
        return input.copy(commands = output, bindings = sourceBindings.values.toList(),
            privateBindings = privateBindings, checks = checks)
    }

    private fun reconstruct(array: ArrayTerm, checks: MutableList<SmtSourceCheck>) {
        val sort = array.term.sort as SmtSort.Array
        val name = array.term.expressionName()
        if (array.operator != "base") {
            checks += SmtArrayOperationCheck(name, array.operator, array.arguments.map { it.expressionName() })
        }
        val entries = array.reads.values.map { read ->
            step()
            val index = read.index.expressionName()
            val value = read.value.expressionName()
            checks += SmtArrayReadCheck(name, index, value)
            index to value
        }
        val recipe = SmtArrayReconstruction(sort, defaults.getValue(sort.element).expressionName(), entries)
        privateBindings[name] = recipe
        val key = polynomialSymbol(name)
        sourceBindings[key]?.let { sourceBindings[key] = it.copy(reconstruction = recipe) }
    }

    private fun declare(command: SExpr.SList) {
        val name = command.polynomialName(1)
        val args = if (command.polynomialHead() == "declare-fun") (command.items[2] as SExpr.SList).items
        else emptyList()
        if (args.isNotEmpty()) smtUnsupported("array reduction requires eliminated ground function applications")
        val sort = sortScope.sourceSort(command.items.last())
        val term = atom((command.items[1] as SExpr.Atom).text, sort)
        symbols[name] = term
        if (sort is SmtSort.Array) {
            arrays[term.id] = ArrayTerm(term, "base", emptyList())
        } else output += command
    }

    private fun rewrite(root: SExpr): Term {
        val work = ArrayDeque<Frame>()
        val values = ArrayDeque<Term>()
        work.addLast(Frame(root, false))
        while (work.isNotEmpty()) {
            step()
            val frame = work.removeLast()
            when (val expression = frame.expression) {
                is SExpr.Atom -> values.addLast(if (arrayLexicalLiteral(expression.text)) literal(expression)
                else symbols[polynomialSymbol(expression.text)] ?: literal(expression))
                is SExpr.SList -> if ((expression.items.firstOrNull() as? SExpr.Atom)?.text == "_") {
                    val normalized = smtBuiltinIdentifier(expression) as SExpr.SList
                    val sort = smtIndexedBitVectorSort(normalized, emptyList())
                        ?: smtUnsupported("invalid indexed bitvector literal")
                    values.addLast(raw(normalized, sort))
                } else if (frame.combine) {
                    val args = List(expression.items.size - 1) { values.removeLast() }.reversed()
                    values.addLast(combine(expression.items[0], args))
                } else {
                    work.addLast(Frame(expression, true))
                    for (argument in expression.items.drop(1).asReversed()) work.addLast(Frame(argument, false))
                }
            }
        }
        return values.single()
    }

    private fun combine(head: SExpr, args: List<Term>): Term {
        val resolved = smtBuiltinIdentifier(head)
        val qualification = (head as? SExpr.SList)?.takeIf {
            (it.items.firstOrNull() as? SExpr.Atom)?.text == "as"
        }?.let { sortScope.sourceSort(it.items[2]) }
        val name = (resolved as? SExpr.Atom)?.text
        name?.let(symbols::get)?.let { binding ->
            if (args.isEmpty()) return binding
            smtUnsupported("a constant cannot be applied to arguments")
        }
        return when {
            name == "select" -> read(arrays.getValue(args[0].id), capture(args[1]))
            name == "store" -> array(resolved, listOf(args[0], capture(args[1]), capture(args[2])),
                args[0].sort as SmtSort.Array, "store")
            name == "ite" && args[1].sort is SmtSort.Array -> array(resolved,
                listOf(capture(args[0]), args[1], args[2]), args[1].sort as SmtSort.Array, "ite")
            name in setOf("=", "distinct") && args[0].sort is SmtSort.Array -> {
                val comparisons = if (name == "=") args.zipWithNext().map { equal(it.first, it.second) }
                else args.indices.flatMap { i ->
                    (i + 1 until args.size).map { j -> form("not", equal(args[i], args[j])) }
                }
                intern(SExpr.Atom("and"), comparisons.map { raw(it, SmtSort.Bool) }, SmtSort.Bool)
            }
            else -> intern(resolved, args, smtBuiltinResultSort(resolved, args.map { it.sort }, qualification)
                ?: smtUnsupported("unsupported array scalar expression"))
        }
    }

    private fun array(head: SExpr, args: List<Term>, sort: SmtSort.Array, operator: String): Term {
        val key = Node(head, args.map { it.id })
        nodes[key]?.let { return it }
        val term = fresh(sort)
        val array = ArrayTerm(term, operator, args)
        arrays[term.id] = array
        nodes[key] = term
        when (operator) {
            "store" -> {
                connect(array, arrays.getValue(args[0].id))
                read(array, args[1])
            }
            "ite" -> {
                connect(array, arrays.getValue(args[1].id))
                if (args[1].id != args[2].id) connect(array, arrays.getValue(args[2].id))
            }
        }
        return term
    }

    private fun read(array: ArrayTerm, index: Term): Term =
        array.reads.getOrPut(index.id) {
            step()
            val element = (array.term.sort as SmtSort.Array).element
            val value = fresh(element)
            if (element is SmtSort.Array) arrays[value.id] = ArrayTerm(value, "base", emptyList())
            Read(array, index, value).also(pendingReads::addLast)
        }.value

    private fun equal(left: Term, right: Term): SExpr {
        if (left.id == right.id) return SExpr.Atom("true")
        if (left.sort !is SmtSort.Array) return form("=", left.expression, right.expression)
        val key = if (left.id < right.id) PairKey(left.id, right.id) else PairKey(right.id, left.id)
        return equalities.getOrPut(key) {
            step()
            val flag = fresh(SmtSort.Bool)
            requireEqual(flag.expression, left, right)
            axioms += assertion(form("or", flag.expression, separatingRead(left, right)))
            Equality(left, right, flag)
        }.flag.expression
    }

    // A witness is needed for the negative direction of a comparison. It follows one
    // path to scalar elements, even when every positive agreement spans many reads.
    private fun separatingRead(left: Term, right: Term): SExpr {
        var first = left
        var second = right
        while (true) {
            step()
            val sort = first.sort as? SmtSort.Array ?: return form("not", equal(first, second))
            val witness = fresh(sort.index)
            if (sort.index is SmtSort.Array) arrays[witness.id] = ArrayTerm(witness, "base", emptyList())
            first = read(arrays.getValue(first.id), witness)
            second = read(arrays.getValue(second.id), witness)
        }
    }

    private fun requireEqual(guard: SExpr, left: Term, right: Term) {
        if (left.id == right.id) return
        if (left.sort !is SmtSort.Array) {
            axioms += assertion(form("=>", guard, equal(left, right)))
            return
        }
        val first = arrays.getValue(minOf(left.id, right.id))
        val second = arrays.getValue(maxOf(left.id, right.id))
        val agreement = Agreement(first, second, guard)
        if (agreements.add(agreement)) pendingAgreements.addLast(agreement)
    }

    private fun close() {
        while (pendingAgreements.isNotEmpty() || pendingReads.isNotEmpty()) {
            step()
            while (pendingAgreements.isNotEmpty()) expand(pendingAgreements.removeFirst())
            pendingReads.removeFirstOrNull()?.let(::expand)
        }
    }

    // Connected arrays must share the same finite support for pointwise comparison and reconstruction.
    private fun connect(left: ArrayTerm, right: ArrayTerm) {
        if (!left.peers.add(right)) return
        right.peers += left
        // FIFO expansion leaves the processed reads at the start of each insertion-ordered map.
        for (read in left.reads.values) {
            if (!read.processed) break
            step()
            read(right, read.index)
        }
        for (read in right.reads.values) {
            if (!read.processed) break
            step()
            read(left, read.index)
        }
    }

    private fun expand(agreement: Agreement) {
        step()
        connect(agreement.left, agreement.right)
        agreement.left.agreements += agreement
        for (read in agreement.left.reads.values) {
            if (!read.processed) break
            agree(agreement, read)
        }
    }

    private fun agree(agreement: Agreement, read: Read) {
        step()
        requireEqual(agreement.guard, read.value, read(agreement.right, read.index))
    }

    private fun expand(read: Read) {
        val array = read.array
        val index = read.index
        val value = read.value
        for (peer in array.peers) {
            step()
            read(peer, index)
        }
        for (agreement in array.agreements) agree(agreement, read)
        val args = array.arguments
        when (array.operator) {
            "store" -> requireBranch(equal(index, args[1]), value, args[2],
                read(arrays.getValue(args[0].id), index))
            "ite" -> requireBranch(args[0].expression, value, read(arrays.getValue(args[1].id), index),
                read(arrays.getValue(args[2].id), index))
            // Stores and conditionals inherit congruence from their operands via the pointwise equations.
            "base" -> for (previous in array.reads.values) {
                if (!previous.processed) break
                step()
                requireEqual(equal(previous.index, index), previous.value, value)
            }
        }
        read.processed = true
    }

    private fun requireBranch(guard: SExpr, value: Term, selected: Term, otherwise: Term) {
        if (value.sort is SmtSort.Array) {
            requireEqual(guard, value, selected)
            requireEqual(form("not", guard), value, otherwise)
        } else {
            axioms += assertion(form("ite", guard, equal(value, selected), equal(value, otherwise)))
        }
    }

    private fun registerDefaults(element: SmtSort) {
        var sort = element
        while (true) {
            sort.checkpointStructure(cancellation)
            if (sort in defaults) return
            val term = fresh(sort)
            defaults[sort] = term
            if (sort !is SmtSort.Array) return
            arrays[term.id] = ArrayTerm(term, "base", emptyList())
            sort = sort.element
        }
    }

    private fun capture(term: Term): Term {
        if (term.sort is SmtSort.Array) return term
        val atom = term.expression as? SExpr.Atom
        if (atom != null && !arrayLexicalLiteral(atom.text) && polynomialSymbol(atom.text) in symbols) return term
        return captures.getOrPut(term.id) {
            fresh(term.sort).also { axioms += assertion(form("=", it.expression, term.expression)) }
        }
    }

    private fun fresh(sort: SmtSort): Term {
        var name: String
        do {
            name = "@klause.array.${nextName++}"
        } while (!usedNames.add(name))
        val term = atom(name, sort)
        if (sort !is SmtSort.Array) {
            output.add(queryPosition ?: output.size, form("declare-const", term.expression, sortSyntax(sort)))
            queryPosition = queryPosition?.plus(1)
            privateBindings[name] = SmtReconstruction.Scalar(name, sort)
        }
        symbols[polynomialSymbol(name)] = term
        return term
    }

    private fun literal(expression: SExpr.Atom): Term {
        val text = expression.text
        val sort = smtBitVectorLiteralSort(text) ?: when {
            text in setOf("true", "false") -> SmtSort.Bool
            text == "pi" || '.' in text -> SmtSort.Real
            text.all { it in '0'..'9' } -> SmtSort.Int
            else -> smtUnsupported("unbound array-lowering symbol '$text'")
        }
        return atom(text, sort)
    }

    private fun atom(name: String, sort: SmtSort): Term {
        sort.checkpointStructure(cancellation)
        return atoms.getOrPut(
            (if (arrayLexicalLiteral(name)) "literal:$name" else "symbol:${polynomialSymbol(name)}") to sort,
        ) { raw(SExpr.Atom(name), sort) }
    }
    private fun raw(expression: SExpr, sort: SmtSort): Term = Term(nextTerm++, sort, expression)
    private fun intern(head: SExpr, arguments: List<Term>, sort: SmtSort): Term =
        nodes.getOrPut(Node(head, arguments.map { it.id })) {
            raw(SExpr.SList(listOf(head) + arguments.map { it.expression }), sort)
        }
    private fun Term.expressionName(): String = (expression as SExpr.Atom).text
    private fun step() = cancellation.polynomialSourceCheckpoint(1)

    private fun append(expression: SExpr) {
        if (queryPosition == null && (expression as? SExpr.SList)?.polynomialHead() in
            setOf("check-sat", "check-sat-assuming", "get-model", "get-value", "exit")) queryPosition = output.size
        output += expression
    }

    private fun collectNames() {
        val work = ArrayDeque<SExpr>()
        input.commands.forEach(work::addLast)
        while (work.isNotEmpty()) {
            step()
            when (val node = work.removeLast()) {
                is SExpr.Atom -> usedNames += polynomialSymbol(node.text)
                is SExpr.SList -> node.items.forEach(work::addLast)
            }
        }
    }
}

private data class SmtArrayReconstruction(val sort: SmtSort.Array, val default: String,
    val entries: List<Pair<String, String>>) : SmtReconstruction {
    override fun reconstruct(values: SmtModelValues): SmtValue {
        values.checkpoint()
        return SmtValue.Array(sort, values.value(default), entries.map { (index, value) ->
            values.checkpoint()
            values.value(index) to values.value(value)
        })
    }
}

private data class SmtArrayEqualityCheck(val flag: String, val left: String, val right: String) : SmtSourceCheck {
    override fun check(values: SmtModelValues): Boolean = values.boolean(flag) ==
        (values.equal(left, right) ?: throw SmtSourceCheckingUnavailable())
}

private data class SmtArrayReadCheck(val array: String, val index: String, val value: String) : SmtSourceCheck {
    override fun check(values: SmtModelValues): Boolean {
        val selected = smtArraySelect(values.value(array) as SmtValue.Array, values.value(index), values)
            ?: throw SmtSourceCheckingUnavailable()
        return values.equal(selected, values.value(value)) ?: throw SmtSourceCheckingUnavailable()
    }
}

private data class SmtArrayOperationCheck(val result: String, val operator: String,
    val arguments: List<String>) : SmtSourceCheck {
    override fun check(values: SmtModelValues): Boolean {
        val expected = if (operator == "store") {
            val base = values.value(arguments[0]) as SmtValue.Array
            base.copy(entries = base.entries + (values.value(arguments[1]) to values.value(arguments[2])))
        } else values.value(arguments[if (values.boolean(arguments[0])) 1 else 2])
        return values.equal(values.value(result), expected) ?: throw SmtSourceCheckingUnavailable()
    }
}

private fun arrayLexicalLiteral(text: String): Boolean {
    if (text in setOf("true", "false")) return true
    if (text.startsWith('#')) return true
    return text.isNotEmpty() && text[0] in '0'..'9'
}

private fun form(head: String, vararg args: SExpr): SExpr.SList = form(SExpr.Atom(head), *args)
private fun form(head: SExpr, vararg args: SExpr): SExpr.SList = SExpr.SList(listOf(head) + args)
private fun assertion(expression: SExpr): SExpr.SList = form("assert", expression)
private fun sortSyntax(sort: SmtSort): SExpr = SExprReader(sort.toSmtLib()).readAll().single()

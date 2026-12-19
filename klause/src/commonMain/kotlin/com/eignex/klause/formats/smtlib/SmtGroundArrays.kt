package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.unaryMinus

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
    private data class OffsetKey(val baseId: Int, val offset: BigInt, val width: Int)
    private class ArrayTerm(val term: Term, val operator: String, val arguments: List<Term>) {
        val reads = LinkedHashMap<Int, Read>()
        val peers = LinkedHashSet<ArrayTerm>()
        val agreements = ArrayList<Agreement>()
        var extensional = false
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
    private val offsets = HashMap<Int, OffsetKey>()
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
                    output += form1(command.items[0], rewrite(command.items[1]).expression)
                "check-sat-assuming", "get-value" -> {
                    val values = (command.items[1] as SExpr.SList).items.map { rewrite(it).expression }
                    append(form1(command.items[0], SExpr.SList(values)))
                }
                "define-fun" -> smtUnsupported("array reduction requires expanded ground definitions")
                else -> append(expression)
            }
        }
        close()
        val checks = ArrayList<SmtSourceCheck>()
        checks.addAll(input.checks)
        val originalArrays = arrays.values.toList()
        for (array in originalArrays) {
            registerDefaults((array.term.sort as SmtSort.Array).element)
        }
        for (array in arrays.values) {
            step()
            reconstruct(array, checks)
        }
        for (equality in equalities.values) {
            step()
            checks += SmtArrayEqualityCheck(
                equality.flag.expressionName(),
                equality.left.expressionName(),
                equality.right.expressionName(),
            )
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
        val entries = if (array.operator == "base") {
            array.reads.values.map { read ->
                step()
                val index = read.index.expressionName()
                val value = read.value.expressionName()
                checks += SmtArrayReadCheck(name, index, value)
                index to value
            }
        } else {
            for (read in array.reads.values) {
                step()
                checks += SmtArrayReadCheck(name, read.index.expressionName(), read.value.expressionName())
            }
            emptyList()
        }
        val recipe: SmtReconstruction = when (array.operator) {
            "store" -> SmtStoreArrayReconstruction(
                array.arguments[0].expressionName(),
                array.arguments[1].expressionName(),
                array.arguments[2].expressionName(),
            )
            "ite" -> SmtIteArrayReconstruction(
                array.arguments[0].expressionName(),
                array.arguments[1].expressionName(),
                array.arguments[2].expressionName(),
            )
            else -> SmtArrayReconstruction(sort, defaults.getValue(sort.element).expressionName(), entries)
        }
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
                    val term = raw(normalized, sort)
                    indexedBitVectorOffset(normalized, sort)?.let { offsets[term.id] = it }
                    values.addLast(term)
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
                    (i + 1 until args.size).map { j -> form1(ATOM_NOT, equal(args[i], args[j])) }
                }
                intern(ATOM_AND, comparisons.map { raw(it, SmtSort.Bool) }, SmtSort.Bool)
            }
            else -> {
                val resultSort = smtBuiltinResultSort(resolved, args.map { it.sort }, qualification)
                    ?: smtUnsupported("unsupported array scalar expression")
                val result = intern(resolved, args, resultSort)
                if (name != null && result.id !in offsets) {
                    deriveOffset(name, args, resultSort)?.let { offsets[result.id] = it }
                }
                result
            }
        }
    }

    private fun array(head: SExpr, args: List<Term>, sort: SmtSort.Array, operator: String): Term {
        val key = Node(head, args.map { it.id })
        nodes[key]?.let { return it }
        val term = fresh(sort)
        val array = ArrayTerm(term, operator, args)
        arrays[term.id] = array
        nodes[key] = term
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
        if (left.id == right.id) return ATOM_TRUE
        if (left.sort !is SmtSort.Array) return form2(ATOM_EQ, left.expression, right.expression)
        val key = if (left.id < right.id) PairKey(left.id, right.id) else PairKey(right.id, left.id)
        return equalities.getOrPut(key) {
            step()
            val flag = fresh(SmtSort.Bool)
            requireEqual(flag.expression, left, right)
            axioms += assertion(form2(ATOM_OR, flag.expression, separatingRead(left, right)))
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
            val sort = first.sort as? SmtSort.Array ?: return form1(ATOM_NOT, equal(first, second))
            val witness = fresh(sort.index)
            if (sort.index is SmtSort.Array) arrays[witness.id] = ArrayTerm(witness, "base", emptyList())
            first = read(arrays.getValue(first.id), witness)
            second = read(arrays.getValue(second.id), witness)
        }
    }

    private fun requireEqual(guard: SExpr, left: Term, right: Term) {
        if (left.id == right.id) return
        if (left.sort !is SmtSort.Array) {
            val eq = equal(left, right)
            axioms += assertion(if (guard === ATOM_TRUE) eq else form2(ATOM_IMPLIES, guard, eq))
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

    // Only arrays reachable from an extensional agreement need upward support propagation and store-index reads.
    private fun markExtensional(root: ArrayTerm) {
        if (root.extensional) return
        val work = ArrayDeque<ArrayTerm>()
        work.addLast(root)
        while (work.isNotEmpty()) {
            val current = work.removeLast()
            if (current.extensional) continue
            step()
            current.extensional = true
            when (current.operator) {
                "store" -> {
                    val base = arrays.getValue(current.arguments[0].id)
                    connect(current, base)
                    read(current, current.arguments[1])
                    if (!base.extensional) work.addLast(base)
                }
                "ite" -> {
                    val thenBranch = arrays.getValue(current.arguments[1].id)
                    val elseBranch = arrays.getValue(current.arguments[2].id)
                    connect(current, thenBranch)
                    if (thenBranch !== elseBranch) connect(current, elseBranch)
                    if (!thenBranch.extensional) work.addLast(thenBranch)
                    if (!elseBranch.extensional) work.addLast(elseBranch)
                }
            }
        }
    }

    // Connected arrays must share the same finite support for pointwise comparison.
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
        markExtensional(agreement.left)
        markExtensional(agreement.right)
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
            "store" -> when {
                definitelyEqual(index, args[1]) -> requireEqual(ATOM_TRUE, value, args[2])
                definitelyDistinct(index, args[1]) ->
                    requireEqual(ATOM_TRUE, value, read(arrays.getValue(args[0].id), index))
                else -> requireBranch(
                    equal(index, args[1]),
                    value,
                    args[2],
                    read(arrays.getValue(args[0].id), index),
                )
            }
            "ite" -> requireBranch(
                args[0].expression,
                value,
                read(arrays.getValue(args[1].id), index),
                read(arrays.getValue(args[2].id), index),
            )
            // Stores and conditionals inherit congruence from their operands via the pointwise equations.
            "base" -> for (previous in array.reads.values) {
                if (!previous.processed) break
                if (definitelyDistinct(previous.index, index)) continue
                step()
                if (definitelyEqual(previous.index, index)) {
                    requireEqual(ATOM_TRUE, previous.value, value)
                } else {
                    requireEqual(equal(previous.index, index), previous.value, value)
                }
            }
        }
        read.processed = true
    }

    private fun requireBranch(guard: SExpr, value: Term, selected: Term, otherwise: Term) {
        if (value.sort is SmtSort.Array) {
            requireEqual(guard, value, selected)
            requireEqual(form1(ATOM_NOT, guard), value, otherwise)
        } else {
            axioms += assertion(form3(ATOM_ITE, guard, equal(value, selected), equal(value, otherwise)))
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
            fresh(term.sort).also { captured ->
                offsetOf(term)?.let { offsets[captured.id] = it }
                axioms += assertion(form2(ATOM_EQ, captured.expression, term.expression))
            }
        }
    }

    private fun fresh(sort: SmtSort): Term {
        var name: String
        do {
            name = "@klause.array.${nextName++}"
        } while (!usedNames.add(name))
        val term = atom(name, sort)
        if (sort !is SmtSort.Array) {
            output.add(queryPosition ?: output.size, form2(ATOM_DECLARE_CONST, term.expression, sortSyntax(sort)))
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
        val term = atom(text, sort)
        if (term.id !in offsets) {
            literalOffset(text, sort)?.let { offsets[term.id] = it }
        }
        return term
    }

    private fun offsetOf(term: Term): OffsetKey? {
        offsets[term.id]?.let { return it }
        return when (val sort = term.sort) {
            SmtSort.Int -> OffsetKey(term.id, BIG_ZERO, 0)
            is SmtSort.BitVector ->
                if (sort.width <= MAX_OFFSET_WIDTH) OffsetKey(term.id, BIG_ZERO, sort.width) else null
            else -> null
        }
    }

    private fun definitelyEqual(left: Term, right: Term): Boolean {
        if (left.id == right.id) return true
        val leftOffset = offsetOf(left) ?: return false
        val rightOffset = offsetOf(right) ?: return false
        return leftOffset == rightOffset
    }

    private fun definitelyDistinct(left: Term, right: Term): Boolean {
        if (left.id == right.id) return false
        val leftOffset = offsetOf(left) ?: return false
        val rightOffset = offsetOf(right) ?: return false
        return leftOffset.baseId == rightOffset.baseId &&
            leftOffset.width == rightOffset.width &&
            leftOffset.offset != rightOffset.offset
    }

    private fun literalOffset(text: String, sort: SmtSort): OffsetKey? = when (sort) {
        SmtSort.Bool -> when (text) {
            "true" -> OffsetKey(CONSTANT_BASE, BIG_ONE, BOOL_WIDTH)
            "false" -> OffsetKey(CONSTANT_BASE, BIG_ZERO, BOOL_WIDTH)
            else -> null
        }
        SmtSort.Int -> if (text.isNotEmpty() && text.all { it in '0'..'9' }) {
            OffsetKey(CONSTANT_BASE, parseBigInt(text), 0)
        } else null
        is SmtSort.BitVector -> {
            if (sort.width > MAX_OFFSET_WIDTH) return null
            val parsed = when {
                text.startsWith("#b") -> parseRadixBits(text.drop(2), 1)
                text.startsWith("#x") -> parseRadixBits(text.drop(2), 4)
                else -> null
            }
            parsed?.let { OffsetKey(CONSTANT_BASE, it, sort.width) }
        }
        else -> null
    }

    private fun indexedBitVectorOffset(normalized: SExpr.SList, sort: SmtSort): OffsetKey? {
        val bv = sort as? SmtSort.BitVector ?: return null
        if (bv.width > MAX_OFFSET_WIDTH) return null
        val numeral = (normalized.items.getOrNull(1) as? SExpr.Atom)?.text ?: return null
        if (!numeral.startsWith("bv")) return null
        val digits = numeral.drop(2)
        if (digits.isEmpty() || !digits.all { it in '0'..'9' }) return null
        return OffsetKey(CONSTANT_BASE, wrapBitVec(parseBigInt(digits), bv.width), bv.width)
    }

    private fun deriveOffset(name: String, args: List<Term>, sort: SmtSort): OffsetKey? = when (sort) {
        is SmtSort.BitVector -> {
            if (sort.width > MAX_OFFSET_WIDTH) return null
            when (name) {
                "bvadd" -> combineAffine(args, sort.width, subtractTail = false)
                "bvsub" -> if (args.size == 2) combineAffine(args, sort.width, subtractTail = true) else null
                "bvneg" -> if (args.size == 1) {
                    val only = offsetOf(args[0])
                    if (only != null && only.baseId == CONSTANT_BASE) {
                        OffsetKey(CONSTANT_BASE, wrapBitVec(-only.offset, sort.width), sort.width)
                    } else null
                } else null
                else -> null
            }
        }
        SmtSort.Int -> when (name) {
            "+" -> combineAffine(args, 0, subtractTail = false)
            "-" -> when (args.size) {
                1 -> offsetOf(args[0])?.takeIf { it.baseId == CONSTANT_BASE }?.let {
                    OffsetKey(CONSTANT_BASE, -it.offset, 0)
                }
                else -> combineAffine(args, 0, subtractTail = true)
            }
            else -> null
        }
        else -> null
    }

    private fun combineAffine(args: List<Term>, width: Int, subtractTail: Boolean): OffsetKey? {
        if (args.isEmpty()) return null
        var baseId = CONSTANT_BASE
        var total = BIG_ZERO
        for (index in args.indices) {
            val operand = offsetOf(args[index]) ?: return null
            if (operand.width != width) return null
            val negate = subtractTail && index > 0
            if (operand.baseId != CONSTANT_BASE) {
                if (negate || baseId != CONSTANT_BASE) return null
                baseId = operand.baseId
            }
            total = if (negate) total - operand.offset else total + operand.offset
        }
        val normalized = if (width > 0) wrapBitVec(total, width) else total
        return OffsetKey(baseId, normalized, width)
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
            val items = ArrayList<SExpr>(arguments.size + 1)
            items.add(head)
            for (argument in arguments) items.add(argument.expression)
            raw(SExpr.SList(items), sort)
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

    private companion object {
        const val CONSTANT_BASE = -1
        const val BOOL_WIDTH = -1
        const val MAX_OFFSET_WIDTH = 4096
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

private data class SmtStoreArrayReconstruction(
    val base: String,
    val index: String,
    val value: String,
) : SmtReconstruction {
    override fun reconstruct(values: SmtModelValues): SmtValue {
        values.checkpoint()
        val array = values.value(base) as SmtValue.Array
        return array.copy(entries = array.entries + (values.value(index) to values.value(value)))
    }
}

private data class SmtIteArrayReconstruction(
    val condition: String,
    val thenBranch: String,
    val elseBranch: String,
) : SmtReconstruction {
    override fun reconstruct(values: SmtModelValues): SmtValue {
        values.checkpoint()
        return values.value(if (values.boolean(condition)) thenBranch else elseBranch)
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

private fun parseRadixBits(digits: String, bitsPerDigit: Int): BigInt? {
    var total = BIG_ZERO
    for (ch in digits) {
        val digit = when {
            bitsPerDigit == 1 && (ch == '0' || ch == '1') -> ch - '0'
            bitsPerDigit == 4 && ch in '0'..'9' -> ch - '0'
            bitsPerDigit == 4 && ch in 'a'..'f' -> ch - 'a' + 10
            bitsPerDigit == 4 && ch in 'A'..'F' -> ch - 'A' + 10
            else -> return null
        }
        total = (total shl bitsPerDigit) + bigIntOf(digit)
    }
    return total
}

private fun wrapBitVec(value: BigInt, width: Int): BigInt {
    val modulus = BIG_ONE shl width
    val rem = value.remainderOf(modulus)
    return if (rem.signum() < 0) rem + modulus else rem
}

private fun arrayLexicalLiteral(text: String): Boolean {
    if (text in setOf("true", "false")) return true
    if (text.startsWith('#')) return true
    return text.isNotEmpty() && text[0] in '0'..'9'
}

private val ATOM_ASSERT = SExpr.Atom("assert")
private val ATOM_IMPLIES = SExpr.Atom("=>")
private val ATOM_EQ = SExpr.Atom("=")
private val ATOM_ITE = SExpr.Atom("ite")
private val ATOM_NOT = SExpr.Atom("not")
private val ATOM_OR = SExpr.Atom("or")
private val ATOM_AND = SExpr.Atom("and")
private val ATOM_TRUE = SExpr.Atom("true")
private val ATOM_DECLARE_CONST = SExpr.Atom("declare-const")

private fun form1(head: SExpr, first: SExpr): SExpr.SList = SExpr.SList(listOf(head, first))
private fun form2(head: SExpr, first: SExpr, second: SExpr): SExpr.SList = SExpr.SList(listOf(head, first, second))
private fun form3(head: SExpr, first: SExpr, second: SExpr, third: SExpr): SExpr.SList =
    SExpr.SList(listOf(head, first, second, third))
private fun assertion(expression: SExpr): SExpr.SList = form1(ATOM_ASSERT, expression)
private fun sortSyntax(sort: SmtSort): SExpr = SExprReader(sort.toSmtLib()).readAll().single()

package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.identityHashCode
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal fun reduceSmtGroundArrays(input: SmtReduction, cancellation: ExecutionControl): SmtReduction {
    if (hasSmtArraySort(input, cancellation)) return SmtGroundArrayReducer(input, cancellation).reduce()
    return input
}

internal fun hasSmtArraySort(input: SmtReduction, cancellation: ExecutionControl): Boolean {
    val work = ArrayDeque<SExpr>()
    for (expression in input.commands) {
        cancellation.polynomialSourceCheckpoint(1)
        val command = expression as? SExpr.SList ?: continue
        when (command.polynomialHead()) {
            "declare-const" -> command.items.lastOrNull()?.let(work::addLast)
            "declare-fun" -> {
                (command.items.getOrNull(2) as? SExpr.SList)?.items?.forEach {
                    cancellation.polynomialSourceCheckpoint(1)
                    work.addLast(it)
                }
                command.items.lastOrNull()?.let(work::addLast)
            }
            "define-sort" -> command.items.lastOrNull()?.let(work::addLast)
        }
    }
    while (work.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        when (val sort = work.removeLast()) {
            is SExpr.Atom -> Unit
            is SExpr.SList -> {
                if (sort.polynomialHead() == "Array") return true
                sort.items.drop(1).forEach(work::addLast)
            }
        }
    }
    for (declaration in input.declarations) {
        if (smtSortContainsArray(declaration.result) { cancellation.polynomialSourceCheckpoint(1) } ||
            declaration.parameters.any { smtSortContainsArray(it) { cancellation.polynomialSourceCheckpoint(1) } }
        ) return true
    }
    if (input.original?.hasArraySortTerm == true) return true
    return false
}

private class SmtGroundArrayReducer(private val input: SmtReduction, private val cancellation: ExecutionControl) {
    private data class Term(val id: Int, val sort: SmtSort, val expression: SExpr)
    private data class Node(val head: SExpr, val arguments: List<Int>)
    private data class OffsetKey(val baseId: Int, val offset: BigInt, val width: Int)
    private data class ExtensionKey(val operator: String, val amount: Int, val argument: Term)
    private class ArrayTerm(
        val term: Term,
        var operator: String,
        var arguments: List<Term>,
        var idom: ArrayTerm? = null,
        val readOrigin: ArrayTerm? = null,
    ) {
        val reads = LinkedHashMap<Int, Read>()
        val peers = LinkedHashSet<ArrayTerm>()
        val agreements = ArrayList<Agreement>()
        var extensional = false
        var baseParent: ArrayTerm? = null
        var baseParentIndex: Term? = null
        var extensionalChildren = false
        var nestedReads: ArrayList<NestedRead>? = null
        val constantReads = HashMap<OffsetKey, Read>()
        val symbolicReads = ArrayList<Read>()
        var tableSlots: Array<Term>? = null
        var tableKeys: Array<Term>? = null
    }
    private class NestedRead(val child: ArrayTerm, val outerIndex: Term, val innerIndex: Term, val value: Term)
    private data class PairKey(val first: Int, val second: Int)
    private class Equality(val left: Term, val right: Term, val flag: Term)
    private data class Agreement(val left: ArrayTerm, val right: ArrayTerm, val guard: SExpr)
    private class Read(val array: ArrayTerm, val index: Term, val value: Term) {
        var processed = false
    }
    private data class Frame(val expression: SExpr, val combine: Boolean)
    private class IdentityKey(val value: SExpr.SList) {
        override fun equals(other: Any?): Boolean = other is IdentityKey && value === other.value
        override fun hashCode(): Int = identityHashCode(value)
    }

    private val output = ArrayList<SExpr>()
    private val sortScope = SmtLibScope(cancellation)
    private val axioms = ArrayList<SExpr>()
    private val symbols = LinkedHashMap<String, Term>()
    private val nodes = HashMap<Node, Term>()
    private val rewritten = HashMap<IdentityKey, Term>()
    private val arrays = LinkedHashMap<Int, ArrayTerm>()

    private val atoms = HashMap<Pair<String, SmtSort>, Term>()
    private val offsets = HashMap<Int, OffsetKey>()
    private val concats = HashMap<Int, List<Term>>()
    private val extensions = HashMap<Int, ExtensionKey>()
    private val capturedOrigin = MutableIntIntMap()
    private val distinctPairs = HashSet<PairKey>()
    private val distinctGroups = MutableIntObjectMap<IntArrayList>()
    private var nextDistinctGroup = 0
    private val equalities = LinkedHashMap<PairKey, Equality>()
    private val pendingEqualities = ArrayDeque<Equality>()
    private val agreements = HashSet<Agreement>()
    private val pendingAgreements = ArrayDeque<Agreement>()
    private val pendingReads = ArrayDeque<Read>()
    private val captures = HashMap<Int, Term>()
    private val guardCaptures = HashMap<SExpr, Term>()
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
                "assert" -> rewriteTopLevelAssertion(command.items[1])
                "minimize", "maximize" ->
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
            step()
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
            "alias" -> SmtAliasArrayReconstruction(array.arguments[0].expressionName())
            else -> {
                val parent = array.baseParent
                val parentIndex = array.baseParentIndex
                if (parent != null && parentIndex != null && !parent.extensionalChildren) {
                    SmtSelectArrayReconstruction(parent.term.expressionName(), parentIndex.expressionName())
                } else if (isDirectNestedBase(array) && !array.extensionalChildren && array.reads.isNotEmpty()) {
                    val innerSort = sort.element as SmtSort.Array
                    val grouped = array.reads.values.map { read ->
                        step()
                        val child = arrays.getValue(read.value.id)
                        val innerEntries = child.reads.values.map { inner ->
                            step()
                            inner.index.expressionName() to inner.value.expressionName()
                        }
                        read.index.expressionName() to innerEntries
                    }
                    SmtNestedBaseArrayReconstruction(
                        sort,
                        defaults.getValue(sort.element).expressionName(),
                        defaults.getValue(innerSort.element).expressionName(),
                        grouped,
                    )
                } else {
                    SmtArrayReconstruction(sort, defaults.getValue(sort.element).expressionName(), entries)
                }
            }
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

    // Unwraps top-level conjunctions to alias SSA base-array definitions and harvest unconditional
    // index equalities and disequalities before array closure runs.
    private fun rewriteTopLevelAssertion(root: SExpr) {
        val work = ArrayDeque<SExpr>()
        work.addLast(root)
        while (work.isNotEmpty()) {
            step()
            val expr = work.removeLast()
            val list = expr as? SExpr.SList
            if (list == null || list.items.isEmpty()) {
                output += assertion(rewrite(expr).expression)
                continue
            }
            val resolved = smtBuiltinIdentifier(list.items[0])
            val head = (resolved as? SExpr.Atom)?.text?.takeUnless { it in symbols }
            when {
                head == "and" && list.items.size > 1 -> {
                    for (index in list.items.lastIndex downTo 1) {
                        step()
                        work.addLast(list.items[index])
                    }
                }
                head == "=" && list.items.size >= 3 -> {
                    val args = List(list.items.size - 1) { rewrite(list.items[it + 1]) }
                    if (args[0].sort is SmtSort.Array) {
                        for (index in 0 until args.lastIndex) {
                            step()
                            val left = args[index]
                            val right = args[index + 1]
                            if (!tryAliasBaseArray(left, right)) output += assertion(equal(left, right))
                        }
                    } else {
                        recordAssertedEqualities(args)
                        output += assertion(combine(list.items[0], args).expression)
                    }
                }
                head == "distinct" && list.items.size >= 3 -> {
                    val args = List(list.items.size - 1) { rewrite(list.items[it + 1]) }
                    if (args[0].sort !is SmtSort.Array) recordDistinctTerms(args)
                    output += assertion(combine(list.items[0], args).expression)
                }
                (head == "<" || head == ">") && list.items.size >= 3 -> {
                    val args = List(list.items.size - 1) { rewrite(list.items[it + 1]) }
                    recordDistinctTerms(args)
                    output += assertion(combine(list.items[0], args).expression)
                }
                head == "not" && list.items.size == 2 -> {
                    val inner = list.items[1] as? SExpr.SList
                    val innerHead = inner?.items?.firstOrNull()?.let { smtBuiltinIdentifier(it) as? SExpr.Atom }
                        ?.text?.takeUnless { it in symbols }
                    if (innerHead == "=" && inner.items.size == 3) {
                        val left = rewrite(inner.items[1])
                        val right = rewrite(inner.items[2])
                        if (left.sort !is SmtSort.Array) recordDistinctPair(left, right)
                        output += assertion(form1(ATOM_NOT, equal(left, right)))
                    } else {
                        output += assertion(rewrite(expr).expression)
                    }
                }
                else -> output += assertion(rewrite(expr).expression)
            }
        }
    }

    private fun tryAliasBaseArray(left: Term, right: Term): Boolean {
        if (left.id == right.id) return true
        val leftArray = arrays.getValue(left.id)
        val rightArray = arrays.getValue(right.id)
        val leftCanAlias = leftArray.operator == "base" && leftArray.readOrigin == null
        val rightCanAlias = rightArray.operator == "base" && rightArray.readOrigin == null
        if (leftCanAlias && !rightCanAlias && !reaches(rightArray, leftArray)) {
            aliasBaseArray(leftArray, rightArray)
            return true
        }
        if (rightCanAlias && !leftCanAlias && !reaches(leftArray, rightArray)) {
            aliasBaseArray(rightArray, leftArray)
            return true
        }
        if (leftCanAlias && rightCanAlias) {
            val (source, target) = if (leftArray.term.id > rightArray.term.id) {
                leftArray to rightArray
            } else {
                rightArray to leftArray
            }
            if (!reaches(target, source)) {
                aliasBaseArray(source, target)
                return true
            }
        }
        return false
    }

    private fun aliasBaseArray(source: ArrayTerm, target: ArrayTerm) {
        source.operator = "alias"
        source.arguments = listOf(target.term)
        source.idom = target
    }

    private fun reaches(start: ArrayTerm, needle: ArrayTerm): Boolean {
        if (start === needle) return true
        val visited = HashSet<Int>()
        val work = ArrayDeque<ArrayTerm>()
        visited.add(start.term.id)
        work.addLast(start)
        while (work.isNotEmpty()) {
            step()
            val current = work.removeLast()
            current.readOrigin?.let { origin ->
                if (origin === needle) return true
                if (visited.add(origin.term.id)) work.addLast(origin)
            }
            for (arg in current.arguments) {
                if (arg.sort !is SmtSort.Array) continue
                val child = arrays.getValue(arg.id)
                if (child === needle) return true
                if (visited.add(child.term.id)) work.addLast(child)
            }
        }
        return false
    }

    private fun recordAssertedEqualities(args: List<Term>) {
        var constant: OffsetKey? = null
        for (arg in args) {
            step()
            val offset = offsets[arg.id]
            if (offset != null && offset.baseId == CONSTANT_BASE) {
                constant = offset
                break
            }
        }
        if (constant == null) return
        for (arg in args) {
            step()
            if (arg.id !in offsets) offsets[arg.id] = constant
        }
    }

    private fun recordDistinctPair(left: Term, right: Term) {
        val leftId = canonicalId(left)
        val rightId = canonicalId(right)
        if (leftId == rightId) return
        distinctPairs.add(if (leftId < rightId) PairKey(leftId, rightId) else PairKey(rightId, leftId))
    }

    private fun recordDistinctTerms(args: List<Term>) {
        if (args.size == 2) {
            recordDistinctPair(args[0], args[1])
            return
        }
        val groupId = nextDistinctGroup++
        for (arg in args) {
            step()
            val id = canonicalId(arg)
            val groups = distinctGroups[id] ?: IntArrayList(2).also { distinctGroups.put(id, it) }
            groups.add(groupId)
        }
    }

    private fun canonicalId(term: Term): Int = capturedOrigin.getOrDefault(term.id, term.id)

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
                is SExpr.SList -> if (frame.combine) {
                    val args = List(expression.items.size - 1) { values.removeLast() }.reversed()
                    val result = combine(expression.items[0], args)
                    rewritten[IdentityKey(expression)] = result
                    values.addLast(result)
                } else {
                    val key = IdentityKey(expression)
                    val cached = rewritten[key]
                    if (cached != null) {
                        values.addLast(cached)
                    } else if ((expression.items.firstOrNull() as? SExpr.Atom)?.text == "_") {
                        val normalized = smtBuiltinIdentifier(expression) as SExpr.SList
                        val sort = smtIndexedBitVectorSort(normalized, emptyList())
                            ?: smtUnsupported("invalid indexed bitvector literal")
                        val term = raw(normalized, sort)
                        indexedBitVectorOffset(normalized, sort)?.let { offsets[term.id] = it }
                        rewritten[key] = term
                        values.addLast(term)
                    } else {
                        work.addLast(Frame(expression, true))
                        for (index in expression.items.lastIndex downTo 1) {
                            step()
                            work.addLast(Frame(expression.items[index], false))
                        }
                    }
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
                val comparisons = if (name == "=") {
                    args.zipWithNext().map {
                        step()
                        equal(it.first, it.second)
                    }
                } else {
                    args.indices.flatMap { i ->
                        (i + 1 until args.size).map { j ->
                            step()
                            form1(ATOM_NOT, equal(args[i], args[j]))
                        }
                    }
                }
                intern(ATOM_AND, comparisons.map { raw(it, SmtSort.Bool) }, SmtSort.Bool)
            }
            else -> {
                val resultSort = smtBuiltinResultSort(resolved, args.map { it.sort }, qualification)
                    ?: smtUnsupported("unsupported array scalar expression")
                val result = intern(resolved, args, resultSort)
                if (result.id !in offsets) {
                    deriveOffset(resolved, name, args, resultSort)?.let { offsets[result.id] = it }
                }
                if (name == "concat" && args.size >= 2 && result.id !in concats) {
                    concats[result.id] = args
                }
                if (result.id !in extensions) {
                    deriveExtension(resolved, args)?.let { extensions[result.id] = it }
                }
                result
            }
        }
    }

    private fun array(head: SExpr, args: List<Term>, sort: SmtSort.Array, operator: String): Term {
        val key = Node(head, args.map { it.id })
        nodes[key]?.let { return it }
        val term = fresh(sort)
        val idom = when (operator) {
            "store" -> arrays.getValue(args[0].id)
            "ite" -> commonDominator(arrays.getValue(args[1].id), arrays.getValue(args[2].id))
            else -> null
        }
        val array = ArrayTerm(term, operator, args, idom)
        arrays[term.id] = array
        nodes[key] = term
        return term
    }

    private fun read(array: ArrayTerm, index: Term): Term =
        array.reads.getOrPut(index.id) {
            step()
            val element = (array.term.sort as SmtSort.Array).element
            val value = fresh(element)
            if (element is SmtSort.Array) {
                arrays[value.id] = ArrayTerm(value, "base", emptyList(), readOrigin = array)
            }
            Read(array, index, value).also(pendingReads::addLast)
        }.value

    private fun equal(left: Term, right: Term): SExpr {
        if (left.id == right.id) return ATOM_TRUE
        if (left.sort !is SmtSort.Array) return form2(ATOM_EQ, left.expression, right.expression)
        val key = if (left.id < right.id) PairKey(left.id, right.id) else PairKey(right.id, left.id)
        return equalities.getOrPut(key) {
            step()
            val flag = fresh(SmtSort.Bool)
            Equality(left, right, flag).also(pendingEqualities::addLast)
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
        while (pendingReads.isNotEmpty() || pendingEqualities.isNotEmpty() || pendingAgreements.isNotEmpty()) {
            step()
            while (pendingReads.isNotEmpty()) expand(pendingReads.removeFirst())
            if (pendingEqualities.isNotEmpty()) {
                expand(pendingEqualities.removeFirst())
                continue
            }
            if (pendingAgreements.isNotEmpty()) expand(pendingAgreements.removeFirst())
        }
    }

    // Two arrays sharing a DAG dominator agree everywhere outside the stores above that dominator,
    // so equality reduces to pointwise comparison at those write indexes without a fresh witness.
    private fun expand(equality: Equality) {
        step()
        val left = arrays.getValue(equality.left.id)
        val right = arrays.getValue(equality.right.id)
        val dominator = commonDominator(left, right)
        if (dominator != null) {
            val indices = collectWriteIndices(left, right, dominator)
            val comparisons = ArrayList<SExpr>(indices.size)
            for (index in indices) {
                step()
                val comparison = equal(read(left, index), read(right, index))
                if (comparison !== ATOM_TRUE) comparisons.add(comparison)
            }
            val rhs = when (comparisons.size) {
                0 -> ATOM_TRUE
                1 -> comparisons[0]
                else -> SExpr.SList(buildList(comparisons.size + 1) {
                    add(ATOM_AND)
                    addAll(comparisons)
                })
            }
            axioms += assertion(form2(ATOM_EQ, equality.flag.expression, rhs))
            return
        }
        requireEqual(equality.flag.expression, equality.left, equality.right)
        axioms += assertion(form2(ATOM_OR, equality.flag.expression, separatingRead(equality.left, equality.right)))
    }

    private fun commonDominator(left: ArrayTerm, right: ArrayTerm): ArrayTerm? {
        var a: ArrayTerm? = left
        var depthA = 0
        while (a != null) {
            step()
            a = a.idom
            depthA++
        }
        var b: ArrayTerm? = right
        var depthB = 0
        while (b != null) {
            step()
            b = b.idom
            depthB++
        }
        a = left
        b = right
        while (depthA > depthB) {
            step()
            a = a!!.idom
            depthA--
        }
        while (depthB > depthA) {
            step()
            b = b!!.idom
            depthB--
        }
        while (a != null && b != null) {
            step()
            if (a === b) return a
            a = a.idom
            b = b.idom
        }
        return null
    }

    private fun collectWriteIndices(left: ArrayTerm, right: ArrayTerm, stopAt: ArrayTerm): List<Term> {
        val visited = HashSet<Int>()
        visited.add(stopAt.term.id)
        val seenIndexIds = HashSet<Int>()
        val seenOffsets = HashSet<OffsetKey>()
        val indices = ArrayList<Term>()
        val work = ArrayDeque<ArrayTerm>()
        if (visited.add(left.term.id)) work.addLast(left)
        if (visited.add(right.term.id)) work.addLast(right)
        while (work.isNotEmpty()) {
            step()
            val current = work.removeLast()
            when (current.operator) {
                "store" -> {
                    val index = current.arguments[1]
                    if (seenIndexIds.add(index.id)) {
                        val offset = offsetOf(index)
                        if (offset == null || seenOffsets.add(offset)) indices.add(index)
                    }
                    val base = arrays.getValue(current.arguments[0].id)
                    if (visited.add(base.term.id)) work.addLast(base)
                }
                "ite" -> {
                    val thenBranch = arrays.getValue(current.arguments[1].id)
                    val elseBranch = arrays.getValue(current.arguments[2].id)
                    if (visited.add(thenBranch.term.id)) work.addLast(thenBranch)
                    if (visited.add(elseBranch.term.id)) work.addLast(elseBranch)
                }
                "alias" -> {
                    val target = arrays.getValue(current.arguments[0].id)
                    if (visited.add(target.term.id)) work.addLast(target)
                }
            }
        }
        return indices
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
            current.baseParent?.let(::promoteExtensionalChildren)
            if (isDirectNestedBase(current)) promoteExtensionalChildren(current)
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
                "alias" -> {
                    val target = arrays.getValue(current.arguments[0].id)
                    connect(current, target)
                    if (!target.extensional) work.addLast(target)
                }
            }
        }
    }

    private fun isDirectNestedBase(array: ArrayTerm): Boolean {
        if (array.operator != "base" || array.baseParent != null) return false
        val element = (array.term.sort as SmtSort.Array).element
        return element is SmtSort.Array && element.element !is SmtSort.Array
    }

    // Promotes a 2D base array from direct pairwise (outer, inner) congruence to full extensional agreements
    // when an extensional equality touches the outer array or any of its read children.
    private fun promoteExtensionalChildren(parent: ArrayTerm) {
        if (parent.extensionalChildren) return
        parent.extensionalChildren = true
        parent.nestedReads = null
        val processed = ArrayList<Read>()
        for (read in parent.reads.values) {
            step()
            if (!read.processed) break
            processed.add(read)
        }
        for (read in processed) {
            step()
            emitBaseCongruence(parent, read)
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
                definitelyEqual(index, args[1]) -> assignRead(value, args[2])
                definitelyDistinct(index, args[1]) ->
                    assignRead(value, read(arrays.getValue(args[0].id), index))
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
                guardTerm = args[0],
            )
            "alias" -> assignRead(value, read(arrays.getValue(args[0].id), index))
            // Stores and conditionals inherit congruence from their operands via the pointwise equations.
            "base" -> if (isDirectNestedBase(array) && !array.extensional && !array.extensionalChildren) {
                val child = arrays.getValue(value.id)
                if (!child.extensional) {
                    child.baseParent = array
                    child.baseParentIndex = index
                } else {
                    promoteExtensionalChildren(array)
                    emitBaseCongruence(array, read)
                }
            } else {
                emitBaseCongruence(array, read)
                val parent = array.baseParent
                val outerIndex = array.baseParentIndex
                if (parent != null && outerIndex != null && !parent.extensionalChildren) {
                    emitNestedBaseCongruence(parent, array, outerIndex, index, value)
                }
            }
        }
        read.processed = true
    }

    // Finite Bool or bitvector index sorts fit in a positive Int table up to 30 bits; switching
    // only once symbolicReads reaches 2^w ensures table size never exceeds the observed reads.
    private fun finiteIndexDomainSize(sort: SmtSort): Int? = when (sort) {
        SmtSort.Bool -> 2
        is SmtSort.BitVector -> if (sort.width in 1 until Int.SIZE_BITS - 1) 1 shl sort.width else null
        else -> null
    }

    private fun finiteIndexKeyTerm(sort: SmtSort, value: Int): Term = when (sort) {
        SmtSort.Bool -> literal(if (value == 0) ATOM_FALSE else ATOM_TRUE)
        is SmtSort.BitVector -> literal(SExpr.Atom("#b" + value.toString(2).padStart(sort.width, '0')))
        else -> error("unexpected finite table index sort $sort")
    }

    private fun finiteConstantIndex(offset: OffsetKey, indexSort: SmtSort): Int? {
        if (offset.baseId != CONSTANT_BASE) return null
        return when (indexSort) {
            SmtSort.Bool -> if (offset.offset == BIG_ZERO) 0 else 1
            is SmtSort.BitVector -> offset.offset.toLongExact().toInt()
            else -> null
        }
    }

    private fun promoteBaseArrayToTable(array: ArrayTerm, domainSize: Int) {
        val arraySort = array.term.sort as SmtSort.Array
        val keys = Array(domainSize) { k ->
            step()
            finiteIndexKeyTerm(arraySort.index, k)
        }
        val slots = Array(domainSize) { k ->
            step()
            val keyOffset = offsets[keys[k].id]
            keyOffset?.let { array.constantReads[it]?.value } ?: fresh(arraySort.element)
        }
        array.tableKeys = keys
        array.tableSlots = slots
        for (existing in array.symbolicReads) {
            constrainReadAgainstTable(array, existing.index, existing.value)
        }
        array.symbolicReads.clear()
        array.constantReads.clear()
    }

    private fun constrainReadAgainstTable(array: ArrayTerm, index: Term, value: Term) {
        val keys = array.tableKeys!!
        val slots = array.tableSlots!!
        val indexSort = (array.term.sort as SmtSort.Array).index
        val offset = offsets[index.id]
        val constantSlot = offset?.let { finiteConstantIndex(it, indexSort) }
        if (constantSlot != null) {
            step()
            requireEqual(ATOM_TRUE, slots[constantSlot], value)
            return
        }
        for (k in keys.indices) {
            step()
            val key = keys[k]
            if (definitelyDistinct(key, index)) continue
            if (definitelyEqual(key, index)) {
                requireEqual(ATOM_TRUE, slots[k], value)
                return
            }
            requireEqual(equal(key, index), slots[k], value)
        }
    }

    private fun emitBaseCongruence(array: ArrayTerm, read: Read) {
        val index = read.index
        val value = read.value
        if (array.tableSlots != null) {
            constrainReadAgainstTable(array, index, value)
            return
        }
        val offset = offsets[index.id]
        if (offset != null && offset.baseId == CONSTANT_BASE) {
            val canonical = array.constantReads[offset]
            if (canonical != null) {
                step()
                requireEqual(ATOM_TRUE, canonical.value, value)
                return
            }
            for (previous in array.symbolicReads) {
                step()
                if (definitelyDistinct(previous.index, index)) continue
                if (definitelyEqual(previous.index, index)) {
                    requireEqual(ATOM_TRUE, previous.value, value)
                } else {
                    requireEqual(equal(previous.index, index), previous.value, value)
                }
            }
            array.constantReads[offset] = read
            return
        }
        val arraySort = array.term.sort as SmtSort.Array
        val domainSize = if (array.baseParent == null && arraySort.element !is SmtSort.Array) {
            finiteIndexDomainSize(arraySort.index)
        } else {
            null
        }
        if (domainSize != null && array.symbolicReads.size >= domainSize) {
            promoteBaseArrayToTable(array, domainSize)
            constrainReadAgainstTable(array, index, value)
            return
        }
        for (previous in array.symbolicReads) {
            step()
            if (definitelyEqual(previous.index, index)) {
                requireEqual(ATOM_TRUE, previous.value, value)
                return
            }
        }
        for (previous in array.constantReads.values) {
            step()
            if (definitelyDistinct(previous.index, index)) continue
            if (definitelyEqual(previous.index, index)) {
                requireEqual(ATOM_TRUE, previous.value, value)
                return
            }
            requireEqual(equal(previous.index, index), previous.value, value)
        }
        for (previous in array.symbolicReads) {
            step()
            if (definitelyDistinct(previous.index, index)) continue
            requireEqual(equal(previous.index, index), previous.value, value)
        }
        array.symbolicReads.add(read)
    }

    // Direct 2D congruence avoids connecting sibling inner base arrays across unrelated inner indexes.
    private fun emitNestedBaseCongruence(
        parent: ArrayTerm,
        child: ArrayTerm,
        outerIndex: Term,
        innerIndex: Term,
        value: Term,
    ) {
        val reads = parent.nestedReads ?: ArrayList<NestedRead>().also { parent.nestedReads = it }
        for (previous in reads) {
            step()
            if (previous.child === child) continue
            if (definitelyDistinct(previous.outerIndex, outerIndex) ||
                definitelyDistinct(previous.innerIndex, innerIndex)
            ) continue
            val outerEq = definitelyEqual(previous.outerIndex, outerIndex)
            val innerEq = definitelyEqual(previous.innerIndex, innerIndex)
            when {
                outerEq && innerEq -> requireEqual(ATOM_TRUE, previous.value, value)
                outerEq -> requireEqual(equal(previous.innerIndex, innerIndex), previous.value, value)
                innerEq -> requireEqual(equal(previous.outerIndex, outerIndex), previous.value, value)
                else -> requireEqual(
                    form2(ATOM_AND, equal(previous.outerIndex, outerIndex), equal(previous.innerIndex, innerIndex)),
                    previous.value,
                    value,
                )
            }
        }
        reads.add(NestedRead(child, outerIndex, innerIndex, value))
    }

    private fun assignRead(value: Term, target: Term) {
        if (value.sort is SmtSort.Array) {
            defineArray(arrays.getValue(value.id), "alias", listOf(target))
        } else {
            requireEqual(ATOM_TRUE, value, target)
        }
    }

    private fun requireBranch(
        guard: SExpr,
        value: Term,
        selected: Term,
        otherwise: Term,
        guardTerm: Term? = null,
    ) {
        if (guard === ATOM_TRUE || selected.id == otherwise.id) {
            assignRead(value, selected)
            return
        }
        if (value.sort is SmtSort.Array) {
            defineArray(arrays.getValue(value.id), "ite", listOf(guardTerm ?: captureGuard(guard), selected, otherwise))
        } else {
            axioms += assertion(form3(ATOM_ITE, guard, equal(value, selected), equal(value, otherwise)))
        }
    }

    // Rewrites a freshly created nested read result into an alias or conditional array term,
    // avoiding extensional agreements when reads descend through nested stores and conditionals.
    private fun defineArray(target: ArrayTerm, operator: String, arguments: List<Term>) {
        target.operator = operator
        target.arguments = arguments
        target.idom = when (operator) {
            "alias" -> arrays.getValue(arguments[0].id)
            "ite" -> commonDominator(arrays.getValue(arguments[1].id), arrays.getValue(arguments[2].id))
            else -> null
        }
        if (!target.extensional) return
        when (operator) {
            "alias" -> {
                val next = arrays.getValue(arguments[0].id)
                connect(target, next)
                markExtensional(next)
            }
            "ite" -> {
                val thenBranch = arrays.getValue(arguments[1].id)
                val elseBranch = arrays.getValue(arguments[2].id)
                connect(target, thenBranch)
                if (thenBranch !== elseBranch) connect(target, elseBranch)
                markExtensional(thenBranch)
                markExtensional(elseBranch)
            }
        }
    }

    private fun captureGuard(guard: SExpr): Term {
        val atom = guard as? SExpr.Atom
        if (atom != null && !arrayLexicalLiteral(atom.text)) {
            symbols[polynomialSymbol(atom.text)]?.let { return it }
        }
        return guardCaptures.getOrPut(guard) {
            fresh(SmtSort.Bool).also { captured ->
                axioms += assertion(form2(ATOM_EQ, captured.expression, guard))
            }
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
                capturedOrigin.put(captured.id, canonicalId(term))
                offsetOf(term)?.let { offsets[captured.id] = it }
                concats[term.id]?.let { concats[captured.id] = it }
                extensions[term.id]?.let { extensions[captured.id] = it }
                axioms += assertion(form2(ATOM_EQ, captured.expression, term.expression))
            }
        }
    }

    private fun fresh(sort: SmtSort): Term {
        val name = generateSequence {
            step()
            "@klause.array.${nextName++}"
        }.first(usedNames::add)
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
                if (sort.width <= ARRAY_MAX_OFFSET_WIDTH) OffsetKey(term.id, BIG_ZERO, sort.width) else null
            else -> null
        }
    }

    private fun naturalOffsetWidth(sort: SmtSort): Int = when (sort) {
        SmtSort.Int -> 0
        is SmtSort.BitVector -> if (sort.width <= ARRAY_MAX_OFFSET_WIDTH) sort.width else INVALID_WIDTH
        else -> INVALID_WIDTH
    }

    private fun definitelyEqual(left: Term, right: Term): Boolean {
        if (left.id == right.id) return true
        val leftOffset = offsets[left.id]
        val rightOffset = offsets[right.id]
        if (leftOffset == null && rightOffset == null) return false
        val leftBase = leftOffset?.baseId ?: left.id
        val rightBase = rightOffset?.baseId ?: right.id
        if (leftBase != rightBase) return false
        val leftWidth = leftOffset?.width ?: naturalOffsetWidth(left.sort)
        val rightWidth = rightOffset?.width ?: naturalOffsetWidth(right.sort)
        if (leftWidth == INVALID_WIDTH || leftWidth != rightWidth) return false
        return (leftOffset?.offset ?: BIG_ZERO) == (rightOffset?.offset ?: BIG_ZERO)
    }

    private fun definitelyDistinct(left: Term, right: Term, depth: Int = 0): Boolean {
        if (left.id == right.id) return false
        val leftCanon = canonicalId(left)
        val rightCanon = canonicalId(right)
        if (leftCanon != rightCanon) {
            if (distinctPairs.isNotEmpty()) {
                val key = if (leftCanon < rightCanon) PairKey(leftCanon, rightCanon) else PairKey(rightCanon, leftCanon)
                if (key in distinctPairs) return true
            }
            val leftGroups = distinctGroups[leftCanon]
            val rightGroups = distinctGroups[rightCanon]
            if (leftGroups != null && rightGroups != null && shareDistinctGroup(leftGroups, rightGroups)) return true
        }
        val leftOffset = offsets[left.id]
        val rightOffset = offsets[right.id]
        if (leftOffset != null || rightOffset != null) {
            val leftBase = leftOffset?.baseId ?: left.id
            val rightBase = rightOffset?.baseId ?: right.id
            if (leftBase == rightBase) {
                val leftWidth = leftOffset?.width ?: naturalOffsetWidth(left.sort)
                val rightWidth = rightOffset?.width ?: naturalOffsetWidth(right.sort)
                if (leftWidth != INVALID_WIDTH && leftWidth == rightWidth &&
                    (leftOffset?.offset ?: BIG_ZERO) != (rightOffset?.offset ?: BIG_ZERO)
                ) return true
            }
        }
        if (depth >= ARRAY_MAX_DISTINCT_DEPTH) return false
        val leftConcat = concats[left.id]
        val rightConcat = concats[right.id]
        if (leftConcat != null && rightConcat != null && leftConcat.size == rightConcat.size) {
            var widthsMatch = true
            for (i in leftConcat.indices) {
                step()
                if (leftConcat[i].sort != rightConcat[i].sort) {
                    widthsMatch = false
                    break
                }
            }
            if (widthsMatch) {
                for (i in leftConcat.indices) {
                    step()
                    if (definitelyDistinct(leftConcat[i], rightConcat[i], depth + 1)) return true
                }
            }
        }
        if (leftConcat != null && rightOffset != null && rightOffset.baseId == CONSTANT_BASE) {
            if (concatDistinctFromConstant(leftConcat, rightOffset)) return true
        }
        if (rightConcat != null && leftOffset != null && leftOffset.baseId == CONSTANT_BASE) {
            if (concatDistinctFromConstant(rightConcat, leftOffset)) return true
        }
        val leftExt = extensions[left.id]
        val rightExt = extensions[right.id]
        if (leftExt != null && rightExt != null &&
            leftExt.operator == rightExt.operator &&
            leftExt.amount == rightExt.amount &&
            leftExt.argument.sort == rightExt.argument.sort
        ) {
            return definitelyDistinct(leftExt.argument, rightExt.argument, depth + 1)
        }
        return false
    }

    private fun shareDistinctGroup(left: IntArrayList, right: IntArrayList): Boolean {
        var i = 0
        var j = 0
        while (i < left.size && j < right.size) {
            step()
            val a = left[i]
            val b = right[j]
            when {
                a == b -> return true
                a < b -> i++
                else -> j++
            }
        }
        return false
    }

    private fun concatDistinctFromConstant(parts: List<Term>, constant: OffsetKey): Boolean {
        var remainingWidth = constant.width
        for (part in parts) {
            step()
            val partSort = part.sort as? SmtSort.BitVector ?: return false
            remainingWidth -= partSort.width
            if (remainingWidth < 0) return false
            val partOffset = offsetOf(part)
            if (partOffset != null && partOffset.baseId == CONSTANT_BASE) {
                val slice = wrapBitVec(constant.offset shr remainingWidth, partSort.width)
                if (slice != partOffset.offset) return true
            }
        }
        return false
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
            if (sort.width > ARRAY_MAX_OFFSET_WIDTH) return null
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
        if (bv.width > ARRAY_MAX_OFFSET_WIDTH) return null
        val numeral = (normalized.items.getOrNull(1) as? SExpr.Atom)?.text ?: return null
        if (!numeral.startsWith("bv")) return null
        val digits = numeral.drop(2)
        if (digits.isEmpty() || !digits.all { it in '0'..'9' }) return null
        return OffsetKey(CONSTANT_BASE, wrapBitVec(parseBigInt(digits), bv.width), bv.width)
    }

    private fun deriveOffset(
        resolved: SExpr,
        name: String?,
        args: List<Term>,
        sort: SmtSort,
    ): OffsetKey? = when (sort) {
        is SmtSort.BitVector -> {
            if (sort.width > ARRAY_MAX_OFFSET_WIDTH) return null
            when (name) {
                "bvadd" -> combineAffine(args, sort.width, subtractTail = false)
                "bvsub" -> if (args.size == 2) combineAffine(args, sort.width, subtractTail = true) else null
                "bvneg" -> if (args.size == 1) {
                    val only = offsetOf(args[0])
                    if (only != null && only.baseId == CONSTANT_BASE) {
                        OffsetKey(CONSTANT_BASE, wrapBitVec(-only.offset, sort.width), sort.width)
                    } else null
                } else null
                "concat" -> deriveConcatConstant(args, sort.width)
                null -> deriveExtensionConstant(resolved, args, sort.width)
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

    private fun deriveConcatConstant(args: List<Term>, totalWidth: Int): OffsetKey? {
        if (args.isEmpty()) return null
        var total = BIG_ZERO
        for (arg in args) {
            step()
            val argSort = arg.sort as? SmtSort.BitVector ?: return null
            val offset = offsetOf(arg) ?: return null
            if (offset.baseId != CONSTANT_BASE) return null
            total = (total shl argSort.width) + offset.offset
        }
        return OffsetKey(CONSTANT_BASE, total, totalWidth)
    }

    private fun deriveExtension(resolved: SExpr, args: List<Term>): ExtensionKey? {
        if (args.size != 1) return null
        val list = resolved as? SExpr.SList ?: return null
        if ((list.items.firstOrNull() as? SExpr.Atom)?.text != "_") return null
        val op = (list.items.getOrNull(1) as? SExpr.Atom)?.text ?: return null
        if (op != "zero_extend" && op != "sign_extend") return null
        val amount = (list.items.getOrNull(2) as? SExpr.Atom)?.text?.toIntOrNull() ?: return null
        return ExtensionKey(op, amount, args[0])
    }

    private fun deriveExtensionConstant(resolved: SExpr, args: List<Term>, width: Int): OffsetKey? {
        val ext = deriveExtension(resolved, args) ?: return null
        val only = offsetOf(ext.argument) ?: return null
        if (only.baseId != CONSTANT_BASE || only.width <= 0) return null
        val value = if (ext.operator == "sign_extend" && ext.amount > 0) {
            val signBit = BIG_ONE shl (only.width - 1)
            if (only.offset >= signBit) {
                (((BIG_ONE shl ext.amount) - BIG_ONE) shl only.width) + only.offset
            } else only.offset
        } else only.offset
        return OffsetKey(CONSTANT_BASE, value, width)
    }

    private fun combineAffine(args: List<Term>, width: Int, subtractTail: Boolean): OffsetKey? {
        if (args.isEmpty()) return null
        var baseId = CONSTANT_BASE
        var total = BIG_ZERO
        for (index in args.indices) {
            step()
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
            for (argument in arguments) {
                step()
                items.add(argument.expression)
            }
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
        val seen = HashSet<IdentityKey>()
        val work = ArrayDeque<SExpr>()
        input.commands.forEach(work::addLast)
        while (work.isNotEmpty()) {
            step()
            when (val node = work.removeLast()) {
                is SExpr.Atom -> usedNames += polynomialSymbol(node.text)
                is SExpr.SList -> if (seen.add(IdentityKey(node))) node.items.forEach(work::addLast)
            }
        }
    }

    private companion object {
        const val CONSTANT_BASE = -1
        const val BOOL_WIDTH = -1
        const val INVALID_WIDTH = -2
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

private data class SmtAliasArrayReconstruction(val target: String) : SmtReconstruction {
    override fun reconstruct(values: SmtModelValues): SmtValue {
        values.checkpoint()
        return values.value(target)
    }
}

private data class SmtSelectArrayReconstruction(val array: String, val index: String) : SmtReconstruction {
    override fun reconstruct(values: SmtModelValues): SmtValue {
        values.checkpoint()
        return smtArraySelect(values.value(array) as SmtValue.Array, values.value(index), values)
            ?: throw SmtSourceCheckingUnavailable()
    }
}

private data class SmtNestedBaseArrayReconstruction(
    val sort: SmtSort.Array,
    val default: String,
    val innerDefault: String,
    val groupedReads: List<Pair<String, List<Pair<String, String>>>>,
) : SmtReconstruction {
    override fun reconstruct(values: SmtModelValues): SmtValue {
        values.checkpoint()
        val innerSort = sort.element as SmtSort.Array
        val outerDefault = values.value(default)
        val elementDefault = values.value(innerDefault)
        val groups = ArrayList<Pair<SmtValue, MutableList<Pair<SmtValue, SmtValue>>>>(groupedReads.size)
        for ((outerIndexName, innerPairs) in groupedReads) {
            values.checkpoint()
            val outerKey = values.value(outerIndexName)
            var bucket: MutableList<Pair<SmtValue, SmtValue>>? = null
            for ((existingKey, existingEntries) in groups) {
                values.checkpoint()
                val same = values.equal(existingKey, outerKey) ?: throw SmtSourceCheckingUnavailable()
                if (same) {
                    bucket = existingEntries
                    break
                }
            }
            if (bucket == null) {
                bucket = ArrayList(innerPairs.size)
                groups.add(outerKey to bucket)
            }
            for ((innerIndexName, innerValueName) in innerPairs) {
                values.checkpoint()
                bucket.add(values.value(innerIndexName) to values.value(innerValueName))
            }
        }
        return SmtValue.Array(
            sort,
            outerDefault,
            groups.map { (outerKey, innerEntries) ->
                outerKey to SmtValue.Array(innerSort, elementDefault, innerEntries)
            },
        )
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
        val expected = when (operator) {
            "store" -> {
                val base = values.value(arguments[0]) as SmtValue.Array
                base.copy(entries = base.entries + (values.value(arguments[1]) to values.value(arguments[2])))
            }
            "ite" -> values.value(arguments[if (values.boolean(arguments[0])) 1 else 2])
            "alias" -> values.value(arguments[0])
            else -> error("unsupported array operator '$operator'")
        }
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
private val ATOM_FALSE = SExpr.Atom("false")
private val ATOM_DECLARE_CONST = SExpr.Atom("declare-const")

private fun form1(head: SExpr, first: SExpr): SExpr.SList = SExpr.SList(listOf(head, first))
private fun form2(head: SExpr, first: SExpr, second: SExpr): SExpr.SList = SExpr.SList(listOf(head, first, second))
private fun form3(head: SExpr, first: SExpr, second: SExpr, third: SExpr): SExpr.SList =
    SExpr.SList(listOf(head, first, second, third))
private fun assertion(expression: SExpr): SExpr.SList = form1(ATOM_ASSERT, expression)
private fun sortSyntax(sort: SmtSort): SExpr = SExprReader(sort.toSmtLib()).readAll().single()

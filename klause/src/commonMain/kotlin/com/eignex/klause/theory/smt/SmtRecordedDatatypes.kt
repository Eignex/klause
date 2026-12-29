package com.eignex.klause.theory.smt

import com.eignex.util.collections.MutableIntObjectMap

// The datatype terms of a recording session in the order they were built, and what the session was asked about them.
//
// A sort whose constructors all lack fields is an enumeration, and its terms are numbers. A term of any other sort is
// a node, which knows its constructor and the fields that some term stands for. Only a node that is compared or tested
// has a number: nodes with equal numbers are equal, and the number tells the constructor.
//
// Fields can share a sort, so whatever is worked out over the fields of a sort is kept: walking them each time takes
// exponential work. Every sort worked out runs [checkpoint].
internal class SmtRecordedDatatypes(private val checkpoint: () -> Unit) {
    class Comparison(val left: SmtDatatypeNode, val right: SmtDatatypeNode, val truth: SmtTerm)

    private data class CountKey(val sort: SmtTermSort.Datatype, val limit: Int, val freeCount: Int)

    // The [result] is [whenTrue] or [whenFalse].
    class Choice(val result: SmtTerm, val condition: SmtTerm, val whenTrue: SmtTerm, val whenFalse: SmtTerm)

    // [holds] is the truth of `number >= first number of the band`.
    class Threshold(val layout: SmtDatatypeLayout, val number: SmtTerm, val band: Int, val holds: SmtTerm)

    val nodes = ArrayList<SmtDatatypeNode>()

    // The nodes that were compared by number, with the truth of the comparison.
    val comparisons = ArrayList<Comparison>()

    // The pairs of nodes that an assertion makes equal, and the groups whose numbers one makes different.
    val stated = ArrayList<Pair<SmtDatatypeNode, SmtDatatypeNode>>()
    val distinct = ArrayList<List<SmtDatatypeNode>>()

    val choices = ArrayList<Choice>()
    val thresholds = ArrayList<Threshold>()

    // Every number that has a column, with the node it was made for.
    val numbers = ArrayList<Pair<SmtDatatypeNode, SmtTerm>>()

    private val layouts = HashMap<SmtTermSort, SmtDatatypeLayout>()
    private val nodeByTerm = MutableIntObjectMap<SmtDatatypeNode>()
    private val built = HashMap<List<Any>, SmtTerm>()
    private val compared = HashMap<Pair<Int, Int>, SmtTerm>()
    private val counts = HashMap<CountKey, Int>()
    private val finite = HashMap<SmtTermSort.Datatype, Boolean>()

    val isDeclared: Boolean get() = layouts.isNotEmpty()

    // Takes the sorts of one declaration, which can only hold each other as fields.
    fun declare(declarations: List<SmtDatatypeDeclaration>) {
        val bySort = declarations.associateBy { it.sort }
        val reached = declarations.associate { declaration ->
            val sorts = HashSet<SmtTermSort.Datatype>()
            val pending = arrayListOf(declaration)
            while (pending.isNotEmpty()) {
                for (constructor in pending.removeAt(pending.lastIndex).constructors) {
                    for (field in constructor.fields) {
                        val held = bySort[field.sort] ?: continue
                        if (sorts.add(held.sort)) pending += held
                    }
                }
            }
            declaration.sort to sorts
        }
        for (declaration in declarations) {
            val group = reached.getValue(declaration.sort).filterTo(HashSet()) { sort ->
                declaration.sort in reached.getValue(sort)
            }
            layouts[declaration.sort] = SmtDatatypeLayout(declaration, group)
        }
    }

    fun layoutOf(sort: SmtTermSort): SmtDatatypeLayout = layouts[sort] ?: error("undeclared datatype sort $sort")

    // The node of a term, or null for a term of any sort whose values are numbers, words, Booleans or arrays.
    fun nodeOrNull(term: SmtTerm): SmtDatatypeNode? = nodeByTerm[term.id]

    fun nodeOf(term: SmtTerm): SmtDatatypeNode =
        requireNotNull(nodeByTerm[term.id]) { "${term.sort} term is no recorded constructor term" }

    fun add(term: SmtTerm, layout: SmtDatatypeLayout, constructor: Int): SmtDatatypeNode {
        val node = SmtDatatypeNode(term, layout, if (layout.constructors.size == 1) 0 else constructor)
        nodes.add(node)
        nodeByTerm.put(term.id, node)
        return node
    }

    // The term that [parts] built before, or a new one.
    fun shared(parts: List<Any>, build: () -> SmtTerm): SmtTerm = built.getOrPut(parts, build)

    // The truth of the equality of two nodes, for which [compare] answers that of their numbers.
    fun comparison(left: SmtDatatypeNode, right: SmtDatatypeNode, compare: () -> SmtTerm): SmtTerm {
        val first = minOf(left.term.id, right.term.id)
        val second = maxOf(left.term.id, right.term.id)
        return compared.getOrPut(first to second) { compare().also { comparisons.add(Comparison(left, right, it)) } }
    }

    fun stateEqual(left: SmtTerm, right: SmtTerm) {
        stated.add(nodeOf(left) to nodeOf(right))
    }

    // The number of values of [sort] up to [limit], where a free sort counts [freeCount] of them.
    fun valueCount(sort: SmtTermSort, limit: Int, freeCount: Int): Int = when (sort) {
        SmtTermSort.Bool -> minOf(2, limit)
        SmtTermSort.Int, SmtTermSort.Real -> limit
        is SmtTermSort.BitVector -> if (sort.width < Int.SIZE_BITS - 1) minOf(1 shl sort.width, limit) else limit
        is SmtTermSort.Array -> {
            val base = valueCount(sort.element, limit, freeCount)
            var count = 1L
            if (base > 1) {
                repeat(valueCount(sort.index, limit, freeCount)) { if (count < limit) count *= base }
            }
            minOf(count, limit.toLong()).toInt()
        }
        is SmtTermSort.Uninterpreted -> minOf(freeCount, limit)
        is SmtTermSort.Datatype -> counts.getOrPut(CountKey(sort, limit, freeCount)) {
            checkpoint()
            val layout = layoutOf(sort)
            if (layout.isRecursive) limit else layout.constructors.fold(0L) { sum, constructor ->
                val values = constructor.fields.fold(1L) { product, field ->
                    minOf(product * valueCount(field.sort, limit, freeCount), limit.toLong())
                }
                minOf(sum + values, limit.toLong())
            }.toInt()
        }
    }

    fun isFinite(sort: SmtTermSort): Boolean = when (sort) {
        SmtTermSort.Bool, is SmtTermSort.BitVector -> true
        is SmtTermSort.Array -> isFinite(sort.index) && isFinite(sort.element)
        is SmtTermSort.Datatype -> finite.getOrPut(sort) {
            checkpoint()
            val layout = layoutOf(sort)
            !layout.isRecursive &&
                layout.constructors.all { constructor -> constructor.fields.all { isFinite(it.sort) } }
        }
        else -> false
    }

    // The value of every node at one point of the recorded problem, by the node that stands for it. [numberAt] reads
    // the number of a node, and [valueOf] any term but a node. Nodes with the same constructor and equal fields have
    // one value, also when nothing compared them, unless a field is an array: those are compared by their numbers.
    fun values(numberAt: (SmtTerm) -> Long, valueOf: (SmtTerm) -> Any): Map<SmtDatatypeNode, SmtDatatypeValue> {
        val byKey = HashMap<Any, SmtDatatypeValue>()
        val values = LinkedHashMap<SmtDatatypeNode, SmtDatatypeValue>()
        for (node in nodes) {
            if (node.resolved() !== node) continue
            val number = node.number?.let(numberAt)
            val constructor = when {
                node.constructor >= 0 -> node.constructor
                number != null -> node.layout.constructorAt(number)
                else -> node.fields.keys.firstOrNull { it.constructor >= 0 }?.constructor ?: 0
            }
            val key: Any = when {
                node.layout.constructors[constructor].fields.isEmpty() -> node.layout.sort to constructor
                number != null -> node.component to number
                else -> node
            }
            val value = byKey.getOrPut(key) { SmtDatatypeValue(node.layout, constructor) }
            for (index in value.fields.indices) {
                val held = node.fields[SmtDatatypePosition(constructor, index)]
                if (value.fields[index] == null) value.fields[index] = held
            }
            values[node] = value
        }
        val shared = shareEqual(byKey.values, values, valueOf)
        return values.mapValues { (_, value) -> shared[value] ?: value }
    }

    // One value for all that are built alike, from the innermost ones outwards.
    private fun shareEqual(
        values: Collection<SmtDatatypeValue>,
        byNode: Map<SmtDatatypeNode, SmtDatatypeValue>,
        valueOf: (SmtTerm) -> Any,
    ): Map<SmtDatatypeValue, SmtDatatypeValue> {
        fun heldBy(value: SmtDatatypeValue): List<SmtDatatypeValue> =
            value.fields.mapNotNull { field -> field?.let(::nodeOrNull)?.let { byNode.getValue(it.resolved()) } }
        val shared = HashMap<SmtDatatypeValue, SmtDatatypeValue>()
        val byParts = HashMap<List<Any>, SmtDatatypeValue>()
        val opened = HashSet<SmtDatatypeValue>()
        for (start in values) {
            val pending = arrayListOf(start)
            while (pending.isNotEmpty()) {
                val value = pending.last()
                if (opened.add(value)) {
                    pending += heldBy(value).filter { it !in opened }
                    continue
                }
                pending.removeAt(pending.lastIndex)
                if (value in shared) continue
                shared[value] = value
                val fields = value.fields.filterNotNull()
                if (fields.size < value.fields.size || fields.any { it.sort is SmtTermSort.Array }) continue
                val parts = fields.map { field ->
                    val node = nodeOrNull(field)
                    if (node == null) valueOf(field) else byNode.getValue(node.resolved()).let { shared[it] ?: it }
                }
                shared[value] = byParts.getOrPut(listOf(value.layout.sort, value.constructor, parts)) { value }
            }
        }
        return shared
    }

    fun clear() {
        nodes.clear()
        comparisons.clear()
        stated.clear()
        distinct.clear()
        choices.clear()
        thresholds.clear()
        numbers.clear()
        layouts.clear()
        nodeByTerm.clear()
        built.clear()
        compared.clear()
        counts.clear()
        finite.clear()
    }
}

// A datatype with the numbers of its values. The constructors without fields come first and have one number each. Every
// other constructor has a band of numbers, whose size depends on the terms: first the constructors that hold no value
// of the [group], then those that do. The [group] is this sort and those it holds and is held by, or empty.
internal class SmtDatatypeLayout(
    private val declaration: SmtDatatypeDeclaration,
    val group: Set<SmtTermSort.Datatype>,
) {
    val sort: SmtTermSort.Datatype get() = declaration.sort
    val constructors: List<SmtDatatypeConstructor> get() = declaration.constructors
    val isRecursive: Boolean get() = group.isNotEmpty()

    private val constants = constructors.indices.filter { constructors[it].fields.isEmpty() }
    val bands: List<Int> = (constructors.indices - constants.toSet()).sortedBy(::holdsGroup)
    val constantCount: Int get() = constants.size
    val isEnumeration: Boolean get() = bands.isEmpty()

    // The first number of each band, once the terms are known.
    val starts = LongArray(bands.size)

    // Whether a value can have a higher number than every value of the sort inside it.
    val growsWithNumber: Boolean = group.size == 1 && bands.count(::holdsGroup) == 1

    // The number of a constructor without fields, or -1 for any other.
    fun numberOf(constructor: Int): Int = constants.indexOf(constructor)

    // The constructor without fields that has the number zero.
    val firstConstant: Int get() = constants[0]

    fun constructorAt(number: Long): Int =
        if (number < constants.size) constants[number.toInt()] else bands[starts.indexOfLast { it <= number }]

    private fun holdsGroup(constructor: Int): Boolean = constructors[constructor].fields.any { it.sort in group }
}

// A field of one of the constructors.
internal data class SmtDatatypePosition(val constructor: Int, val field: Int)

// A term of a datatype whose constructors have fields. The caller that states the theory gives equal terms one node.
internal class SmtDatatypeNode(
    val term: SmtTerm,
    val layout: SmtDatatypeLayout,
    // The constructor that the term has in every model, or -1.
    var constructor: Int,
) {
    // The terms that stand for its fields, those of a constructor it may not have included.
    val fields = LinkedHashMap<SmtDatatypePosition, SmtTerm>()

    // The fields that the script selects itself, whatever the constructor is.
    val selected = LinkedHashSet<SmtDatatypePosition>()

    // The truth of each constructor and of each band but the first being reached, where something asked for it.
    val testers = LinkedHashMap<Int, SmtTerm>()
    val reached = HashMap<Int, SmtTerm>()

    var number: SmtTerm? = null

    // Whether it is built from constants only.
    var isGround = false

    // The same for nodes whose numbers were compared, directly or through others.
    var component: SmtDatatypeNode = this

    private var same: SmtDatatypeNode? = null

    // Whether a term stands for every field.
    val isComplete: Boolean
        get() = constructor >= 0 &&
            layout.constructors[constructor].fields.indices.all { SmtDatatypePosition(constructor, it) in fields }

    // Whether its fields decide what it equals. Arrays are compared through a number of what holds them, so that one
    // number stands for all equal values.
    val comparesByFields: Boolean
        get() = isComplete && layout.constructors[constructor].fields.none { it.sort is SmtTermSort.Array }

    fun ownFields(): List<SmtTerm> =
        layout.constructors[constructor].fields.indices.map { fields.getValue(SmtDatatypePosition(constructor, it)) }

    // The node that stands for every term equal to this one.
    fun resolved(): SmtDatatypeNode {
        var node = this
        while (true) node = node.same ?: break
        if (node !== this && same !== node) same = node
        return node
    }

    fun joins(target: SmtDatatypeNode) {
        same = target
    }
}

// What a node is in a model. A field that no term stands for is null, and then any value will do that keeps this one
// different from the others.
internal class SmtDatatypeValue(val layout: SmtDatatypeLayout, val constructor: Int) {
    val fields = arrayOfNulls<SmtTerm>(layout.constructors[constructor].fields.size)
}

package com.eignex.klause.theory.smt

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

// The array terms of a recording session in the order they were built, and what the session was asked about them. An
// array owns no column: it is known by what it is made of and by the elements that are read from it.
@InternalKlauseApi
class SmtRecordedArrays {
    @InternalKlauseApi
    class Equality(val left: SmtArrayNode, val right: SmtArrayNode, val truth: SmtTerm)

    val nodes = ArrayList<SmtArrayNode>()

    // The reads of the script whose element is not an array.
    val reads = ArrayList<SmtArraySelectEntry>()

    // Each pair of arrays that was compared, with the truth of the comparison.
    val equalities = ArrayList<Equality>()

    // The pairs of arrays that an assertion makes equal.
    val stated = ArrayList<Pair<SmtArrayNode, SmtArrayNode>>()

    private val nodeByTerm = MutableIntObjectMap<SmtArrayNode>()
    private val built = HashMap<List<Any>, SmtTerm>()
    private val compared = HashMap<Pair<Int, Int>, SmtTerm>()

    fun nodeOf(term: SmtTerm): SmtArrayNode =
        requireNotNull(nodeByTerm[term.id]) { "${term.sort} term is no recorded array" }

    fun add(term: SmtTerm, form: SmtArrayNode.Form): SmtTerm {
        val node = SmtArrayNode(term, form)
        nodes.add(node)
        nodeByTerm.put(term.id, node)
        return term
    }

    // The term that [parts] built before, or a new one.
    fun shared(parts: List<Any>, build: () -> SmtTerm): SmtTerm = built.getOrPut(parts, build)

    // The truth of `left = right`, for which [declare] answers a new Boolean the first time.
    fun equality(left: SmtTerm, right: SmtTerm, declare: () -> SmtTerm): SmtTerm =
        compared.getOrPut(minOf(left.id, right.id) to maxOf(left.id, right.id)) {
            declare().also { equalities.add(Equality(nodeOf(left), nodeOf(right), it)) }
        }

    fun stateEqual(left: SmtTerm, right: SmtTerm) {
        stated.add(nodeOf(left) to nodeOf(right))
    }

    // What the declared arrays hold, and the arrays among [terms], and in turn those that serve as an index or an
    // element of one. [holds] tells the conditions of the model, and [valueOf] the value of any term but an array.
    fun contents(
        terms: List<SmtTerm>,
        holds: (SmtTerm) -> Boolean,
        valueOf: (SmtTerm) -> Any,
    ): List<SmtArrayContent> {
        val places = places(valueOf)
        val contents = ArrayList<SmtArrayContent>()
        val seen = IntHashSet()
        val pending = ArrayDeque(terms)
        for (node in nodes) if (node.isDeclared) pending.addLast(node.term)
        while (pending.isNotEmpty()) {
            val term = pending.removeLast()
            if (term.sort !is SmtTermSort.Array || !seen.add(term.id)) continue
            val content = contentOf(term, holds, places)
            contents.add(content)
            for (read in content.reads) {
                pending.addLast(read.index)
                pending.addLast(read.value)
            }
            content.elsewhere?.let(pending::addLast)
        }
        return contents
    }

    // The arrays that are one array in the model by the array of its reads. Two arrays that one array has at equal
    // indices are only made to agree where both are read, so each of them holds the reads of the other as well.
    private fun places(valueOf: (SmtTerm) -> Any): Map<SmtArrayNode, List<SmtArrayNode>> {
        val first = HashMap<SmtArrayNode, SmtArrayNode>()
        val byIndex = HashMap<Pair<SmtArrayNode, Any>, SmtArrayNode>()
        val places = HashMap<SmtArrayNode, ArrayList<SmtArrayNode>>()
        for (node in nodes) {
            val origin = node.origin ?: continue
            if (origin.index.sort is SmtTermSort.Array) continue
            val array = first[origin.array] ?: origin.array
            val one = byIndex.getOrPut(array to valueOf(origin.index)) { node }
            first[node] = one
            places[node] = places.getOrPut(one) { ArrayList() }.also { it.add(node) }
        }
        return places
    }

    private fun contentOf(
        term: SmtTerm,
        holds: (SmtTerm) -> Boolean,
        places: Map<SmtArrayNode, List<SmtArrayNode>>,
    ): SmtArrayContent {
        val latest = ArrayList<SmtArrayRead>()
        var node = nodeOf(term).resolved()
        while (true) {
            when (val form = node.form) {
                is SmtArrayNode.Stored -> {
                    latest.add(SmtArrayRead(form.index, form.value))
                    node = form.base.resolved()
                }
                is SmtArrayNode.Chosen ->
                    node = (if (holds(form.condition)) form.whenTrue else form.whenFalse).resolved()
                is SmtArrayNode.Constant -> return SmtArrayContent(term, latest.asReversed(), form.element)
                else -> {
                    val same = places[node] ?: listOf(node)
                    val reads = same.flatMap { it.reads.values } + latest.asReversed()
                    return SmtArrayContent(term, reads, same.firstNotNullOfOrNull { it.elsewhere })
                }
            }
        }
    }

    fun clear() {
        nodes.clear()
        reads.clear()
        equalities.clear()
        stated.clear()
        nodeByTerm.clear()
        built.clear()
        compared.clear()
    }
}

// An array term of a recording session. The caller that states the theory of arrays gives equal arrays one node and
// notes which elements it reads.
@InternalKlauseApi
class SmtArrayNode(val term: SmtTerm, var form: Form) {
    @InternalKlauseApi
    sealed interface Form

    @InternalKlauseApi
    data object Free : Form

    @InternalKlauseApi
    class Stored(val base: SmtArrayNode, val index: SmtTerm, val value: SmtTerm) : Form

    @InternalKlauseApi
    class Chosen(val condition: SmtTerm, val whenTrue: SmtArrayNode, val whenFalse: SmtArrayNode) : Form

    // Holds [element] at every index.
    @InternalKlauseApi
    class Constant(val element: SmtTerm) : Form

    // The element that [array] has at [index], which is an array itself.
    @InternalKlauseApi
    class Selected(val array: SmtArrayNode, val index: SmtTerm) : Form

    // Another term for [target].
    @InternalKlauseApi
    class Same(val target: SmtArrayNode) : Form

    // The index at which [array] holds this array.
    @InternalKlauseApi
    class Origin(val array: SmtArrayNode, val index: SmtTerm)

    val isDeclared: Boolean = form === Free

    // Of a free array that a read of another free array introduced.
    var origin: Origin? = null

    // Of a free array: the element at each index it is read at, by the value of the index.
    val reads = LinkedHashMap<Any, SmtArrayRead>()

    // Of a free array: the element at every index that no term stands for, or null when any element will do.
    var elsewhere: SmtTerm? = null

    // The node that stands for every term equal to this one.
    fun resolved(): SmtArrayNode {
        var node = this
        while (true) node = (node.form as? Same)?.target ?: break
        if ((form as? Same)?.target !== node && node !== this) form = Same(node)
        return node
    }

    fun forEachPart(action: (SmtTerm) -> Unit) {
        when (val form = form) {
            is Stored -> {
                action(form.index)
                action(form.value)
            }
            is Chosen -> action(form.condition)
            is Constant -> action(form.element)
            is Selected -> action(form.index)
            is Same, Free -> Unit
        }
        for (read in reads.values) {
            action(read.index)
            action(read.value)
        }
        elsewhere?.let(action)
    }
}

@InternalKlauseApi
class SmtArrayRead(val index: SmtTerm, val value: SmtTerm)

// What an array holds in a model: the [reads] in the order they apply, and [elsewhere] at every other index. A null
// [elsewhere] stands for the default element of the sort.
@InternalKlauseApi
class SmtArrayContent(val array: SmtTerm, val reads: List<SmtArrayRead>, val elsewhere: SmtTerm?)

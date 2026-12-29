package com.eignex.klause.formats.smtlib

import com.eignex.klause.theory.smt.SmtDatatypeLayout
import com.eignex.klause.theory.smt.SmtDatatypeValue
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.IdentityKey
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo

// The ground values of the datatype terms of a recorded model. A field that no term stands for is open, and one open
// field of each value takes what no other value with the same constructor holds there, so that values the model keeps
// apart are different terms. The sort of that field has a value for each of them, and it is no sort that the datatype
// is inside of where another field will do. Otherwise the field is deeper than every value before it by more than the
// values around those can add, so nothing that is built from them meets it.
internal class SmtRecordedDatatypeValues(
    // By representative.
    private val classes: Map<Int, SmtDatatypeValue>,
    private val datatypes: SmtDatatypes,
    private val values: SmtModelValues,
    private val representative: (SmtTerm) -> Int,
    private val sourceSort: (SmtTermSort) -> SmtSort,
    private val defaultOf: (SmtSort) -> SmtValue,
    private val termValue: (SmtTerm) -> SmtValue,
) {
    // A value of the datatype built around one of the sort of its [field].
    private class Wrapping(val instance: SmtDatatypeInstance, val constructor: Int, val field: Int)

    private val returningLayouts by lazy {
        classes.values.map { it.layout }.distinct().filter { it.returning.isNotEmpty() }
    }
    private val built = HashMap<Int, SmtValue>()
    private val begun = HashSet<SmtTermSort>()

    // The values of the open fields, by representative and field.
    private val chosen = HashMap<Pair<Int, Int>, SmtValue>()
    private val defaults = HashMap<SmtSort, SmtValue>()
    private val depths = HashMap<IdentityKey, Int>()

    fun of(representative: Int): SmtValue {
        val layout = classes.getValue(representative).layout
        if (layout.sort !in begun) build(groupOf(layout))
        return built[representative] ?: throw SmtSourceCheckingUnavailable()
    }

    // The sort of a layout, and the others with values in the model that it is inside of and that are inside it.
    private fun groupOf(layout: SmtDatatypeLayout): Set<SmtTermSort> {
        if (layout.returning.isEmpty()) return setOf(layout.sort)
        val sort = sourceSort(layout.sort) as SmtSort.Uninterpreted
        val names = datatypes.group(sort)
        val group = hashSetOf<SmtTermSort>(layout.sort)
        for (other in returningLayouts) {
            val otherSort = sourceSort(other.sort) as SmtSort.Uninterpreted
            if (smtSymbol(otherSort.name) !in names) continue
            if (datatypes.canHold(sort, otherSort) && datatypes.canHold(otherSort, sort)) group += other.sort
        }
        return group
    }

    // Builds every value of the sorts of a [group]. The values of other sorts inside them do not depend on these.
    private fun build(group: Set<SmtTermSort>) {
        begun += group
        val order = innermostFirst(group)
        val deepened = chooseFields(order)
        val levels = HashMap<Int, Int>()
        val waiting = ArrayList<Int>()
        for (member in order) {
            val held = heldIn(member, group)
            levels[member] = 1 + (held.maxOfOrNull { levels.getValue(it) } ?: 0)
            if (member in deepened || held.any { it !in built }) waiting += member
            else built[member] = application(member)
        }
        if (waiting.isEmpty()) return
        val settled = order.filter { it in built }.map(built::getValue) + group.map(::defaultFor) +
            waiting.flatMap(::settledFields)
        val height = levels.values.max()
        val deepest = HashMap<SmtTermSort, SmtValue>()
        var depth = settled.maxOf { depthOf(it) } + 1
        for (member in waiting) {
            val field = deepened[member]
            if (field != null) {
                val sort = fieldSort(member, field)
                val value = deepen(sort, deepest[sort] ?: defaultFor(sort), depth)
                deepest[sort] = value
                chosen[member to field] = value
                depth = depthOf(value) + height + 1
            }
            built[member] = application(member)
        }
    }

    // Chooses the open field of each value that sets it apart. Answers those fields that can lead back to the sort of
    // the value, and gives any other a value.
    private fun chooseFields(members: List<Int>): Map<Int, Int> {
        val deepened = HashMap<Int, Int>()
        val alike = members.groupBy { classes.getValue(it).let { value -> value.layout.sort to value.constructor } }
        for (others in alike.values) {
            val fields = classes.getValue(others[0]).fields.indices
            val large = fields.filter { hasValues(fieldSort(others[0], it), others.size) }
                .sortedBy { returns(others[0], it) }
            val openIn = LinkedHashMap<Int, ArrayList<Int>>()
            for (member in others) {
                val field = large.firstOrNull { classes.getValue(member).fields[it] == null } ?: continue
                if (returns(member, field)) deepened[member] = field
                else openIn.getOrPut(field) { ArrayList() } += member
            }
            for ((field, open) in openIn) chooseUnused(field, open, others)
        }
        return deepened
    }

    // Gives the [field] of the [open] values what none of the [others] holds there.
    private fun chooseUnused(field: Int, open: List<Int>, others: List<Int>) {
        val sort = fieldSort(open[0], field)
        val used = (others - open.toSet()).mapTo(ArrayList()) { fieldValue(it, field) }
        val unused = SmtDatatypeTermGenerator(datatypes, others.size, values).values(sourceSort(sort)).filter { value ->
            used.none { values.equivalent(it, value) }
        }
        if (unused.size < open.size) throw SmtSourceCheckingUnavailable()
        for ((index, member) in open.withIndex()) chosen[member to field] = unused[index]
    }

    private fun hasValues(sort: SmtTermSort, count: Int): Boolean {
        val limit = bigIntOf(count.toLong())
        val size = SmtDatatypeCardinalities(datatypes, limit) { values.checkpoint() }.of(sourceSort(sort))
        return size == null || size >= limit
    }

    private fun fieldSort(member: Int, field: Int): SmtTermSort =
        classes.getValue(member).let { it.layout.constructors[it.constructor].fields[field].sort }

    private fun fieldValue(member: Int, field: Int): SmtValue {
        val term = classes.getValue(member).fields[field]
            ?: return chosen[member to field] ?: defaultFor(fieldSort(member, field))
        if (term.sort is SmtTermSort.Datatype) built[representative(term)]?.let { return it }
        return termValue(term)
    }

    private fun returns(member: Int, field: Int): Boolean =
        fieldSort(member, field) in classes.getValue(member).layout.returning

    // What the fields hold as far as the values of the group have no part in it.
    private fun settledFields(member: Int): List<SmtValue> = classes.getValue(member).fields.indices.map { field ->
        if (returns(member, field)) defaultFor(fieldSort(member, field)) else fieldValue(member, field)
    }

    private fun application(member: Int): SmtValue {
        val value = classes.getValue(member)
        val instance = checkNotNull(datatypes.instance(sourceSort(value.layout.sort)))
        return SmtValue.Application(
            datatypes.constructorName(instance, value.constructor),
            value.fields.indices.map { fieldValue(member, it) },
        )
    }

    private fun defaultFor(sort: SmtTermSort): SmtValue = defaultOfSource(sourceSort(sort))

    private fun defaultOfSource(sort: SmtSort): SmtValue = defaults.getOrPut(sort) { defaultOf(sort) }

    private fun heldIn(member: Int, group: Set<SmtTermSort>): List<Int> =
        classes.getValue(member).fields.mapNotNull { term -> term?.takeIf { it.sort in group }?.let(representative) }

    private fun innermostFirst(group: Set<SmtTermSort>): List<Int> {
        val order = LinkedHashSet<Int>()
        val opened = HashSet<Int>()
        for ((start, value) in classes) {
            if (value.layout.sort !in group) continue
            val pending = arrayListOf(start)
            while (pending.isNotEmpty()) {
                val member = pending.last()
                if (member in order || !opened.add(member)) {
                    order += member
                    pending.removeAt(pending.lastIndex)
                    continue
                }
                for (held in heldIn(member, group)) {
                    if (held in order) continue
                    if (held in opened) throw SmtSourceCheckingUnavailable()
                    pending += held
                }
            }
        }
        return order.toList()
    }

    // Wraps [start], a value of [sort], in further values until it has the [depth].
    private fun deepen(sort: SmtTermSort, start: SmtValue, depth: Int): SmtValue {
        val wrappings = wayBack(sourceSort(sort))
        var value = start
        while (depthOf(value) < depth) {
            for (wrapping in wrappings.asReversed()) value = wrap(wrapping, value)
        }
        return value
    }

    private fun wrap(wrapping: Wrapping, inner: SmtValue): SmtValue {
        val fields = wrapping.instance.constructors[wrapping.constructor].fields
        return SmtValue.Application(
            datatypes.constructorName(wrapping.instance, wrapping.constructor),
            fields.indices.map { if (it == wrapping.field) inner else defaultOfSource(fields[it].sort) },
        )
    }

    // The shortest way from a sort through fields back to the same sort.
    private fun wayBack(start: SmtSort): List<Wrapping> {
        val ways = HashMap<SmtSort, List<Wrapping>>()
        val pending = ArrayDeque<SmtSort>()
        pending.addLast(start)
        while (pending.isNotEmpty()) {
            val sort = pending.removeFirst()
            val instance = checkNotNull(datatypes.instance(sort))
            val returning = datatypes.returning(instance)
            for ((index, constructor) in instance.constructors.withIndex()) {
                for ((position, field) in constructor.fields.withIndex()) {
                    if (field.sort !in returning || field.sort in ways) continue
                    val way = ways[sort].orEmpty() + Wrapping(instance, index, position)
                    if (field.sort == start) return way
                    ways[field.sort] = way
                    pending.addLast(field.sort)
                }
            }
        }
        error("$start does not hold itself")
    }

    private fun depthOf(value: SmtValue): Int {
        val pending = arrayListOf(value)
        while (pending.isNotEmpty()) {
            val next = pending.last()
            val unknown = next.parts().filter { it.hasParts && IdentityKey(it) !in depths }
            if (unknown.isNotEmpty()) {
                pending += unknown
                continue
            }
            pending.removeAt(pending.lastIndex)
            val inside = next.parts().maxOfOrNull { depths[IdentityKey(it)] ?: 0 } ?: 0
            depths[IdentityKey(next)] = if (next is SmtValue.Application) 1 + inside else inside
        }
        return depths.getValue(IdentityKey(value))
    }

    private val SmtValue.hasParts: Boolean get() = this is SmtValue.Application || this is SmtValue.Array
}

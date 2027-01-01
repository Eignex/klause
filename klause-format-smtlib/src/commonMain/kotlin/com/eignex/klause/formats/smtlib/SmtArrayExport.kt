package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.theory.smt.SmtArrayNode
import com.eignex.klause.theory.smt.SmtArrayRead
import com.eignex.klause.theory.smt.SmtDatatypeNode
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList

// States for a recording session what its search would find about arrays, in terms of the elements that are read:
//  - A read passes through stores, choices and constant arrays down to an array that is free, whose elements at equal
//    indices are equal.
//  - Two compared arrays that are built from one array differ from it only at the indices of the stores between, so
//    they are compared there.
//  - Any other two arrays that may be equal agree at every index that is read or stored in one of the arrays connected
//    to them this way, and two that may differ do so at an index of their own.
//  - A comparison with a constant array also covers the indices that no term stands for. Such an index exists when the
//    sort has more values than the connected arrays have indices. When a finite sort has no more, all its values are
//    made indices instead.
// Arrays that the script makes equal are one array wherever one of them is free.
internal class SmtArrayExport(
    private val session: SmtTermSession,
    private val facts: SmtRootFacts,
    private val equalities: SmtStatedEqualities,
    private val choice: (SmtTerm, SmtTerm, SmtTerm) -> SmtTerm,
    private val control: ExecutionControl,
) {
    // Where a read stops: at a known [element], or at a [node] whose element at the index [key] depends on the model.
    private class Place(val node: SmtArrayNode, val key: Any, val element: SmtTerm?)

    // The nearest node that every read of an array passes through, and the number of those above that one.
    private class Dominator(val node: SmtArrayNode?, val depth: Int)

    // Two arrays that are equal unless [exempt] holds.
    private class Agreement(val left: SmtArrayNode, val right: SmtArrayNode, val exempt: SmtTerm?) {
        // The indices of its component below this position are stated, and so are the [stated] ones.
        var next = 0
        val stated = HashSet<Any>()
        var coversOthers = false
    }

    // Arrays that agreements connect, with every index at which one of them is read or stored.
    private class Component(val sort: SmtTermSort.Array) {
        val keys = ArrayList<Any>()
        val indices = LinkedHashMap<Any, SmtTerm>()
        val agreements = ArrayList<Agreement>()
        var holdsConstant = false

        // Whether every value of the index sort is an index.
        var isCovered = false

        // Whether a statement relies on a value of the index sort that is no index.
        var needsOther = false
        var isWaiting = false
        private var parent: Component? = null

        fun root(): Component {
            var root = this
            while (true) root = root.parent ?: break
            if (root !== this) parent = root
            return root
        }

        fun absorb(other: Component) {
            for ((key, index) in other.indices) add(key, index)
            for (agreement in other.agreements) {
                for (position in 0 until agreement.next) agreement.stated.add(other.keys[position])
                agreement.next = 0
            }
            agreements += other.agreements
            holdsConstant = holdsConstant || other.holdsConstant
            isCovered = isCovered || other.isCovered
            needsOther = needsOther || other.needsOther
            other.parent = this
        }

        fun add(key: Any, index: SmtTerm): Boolean {
            if (key in indices) return false
            indices[key] = index
            keys += key
            return true
        }
    }

    private val arrays = session.recordedArrays
    private val datatypes = session.recordedDatatypes

    // The terms that stand for elements and indices the script has no term for.
    val introduced = ArrayList<SmtTerm>()

    private val settledReads = HashSet<Int>()
    private val rootPairs = LinkedHashSet<Pair<SmtArrayNode, SmtArrayNode>>()
    private var mergedPairs = 0
    private var bindsSelected = false

    private val elements = HashMap<Pair<SmtArrayNode, Any>, SmtTerm>()
    private val storeKeys = HashMap<SmtArrayNode, Any>()
    private val constantStoreRuns = HashMap<SmtArrayNode, StoreRunSlot?>()
    private val sortValues = HashMap<SmtTermSort, List<SmtTerm>>()
    private val sortDepths = HashMap<SmtTermSort, Int>()
    private val dominators = HashMap<SmtArrayNode, Dominator>()
    private val truths = HashMap<Pair<SmtArrayNode, SmtArrayNode>, SmtTerm>()

    private val components = HashMap<SmtArrayNode, Component>()
    private val waiting = ArrayDeque<Component>()
    private val withConstant = ArrayList<Component>()
    private val agreed = HashSet<Triple<SmtArrayNode, SmtArrayNode, Any?>>()

    // The free arrays whose elements are compared as soon as they are read, since that can take further reads: those
    // whose index is an array, and those whose elements are arrays of which one is in a component.
    private val compared = HashMap<SmtArrayNode, SmtCongruentSelections>()
    private val unread = ArrayDeque<Pair<SmtArrayNode, SmtArrayRead>>()

    // The reads of one array, or of those it holds, whose elements were stated to be equal at equal indices. Each is
    // compared with one of the [cells] for every value of the index, or with every other one where there are none.
    private class Congruence(val cells: List<SmtSelection>, val pairs: SmtCongruentSelections) {
        val stated = HashSet<SmtArrayRead>()
    }

    private val congruences = HashMap<SmtArrayNode, Congruence>()

    // Makes arrays that the script states to be equal one array, and gives reads of one element one value. Answers
    // whether that made further terms equal.
    fun mergeEqual(): Boolean {
        var changed = false
        while (mergedPairs < arrays.stated.size) {
            val (left, right) = arrays.stated[mergedPairs++]
            if (equate(left, right)) changed = true
        }
        for (equality in arrays.equalities) {
            step()
            if (facts.truthOf(equality.truth) == true && equate(equality.left, equality.right)) changed = true
        }
        return mergeReads() || changed
    }

    fun equate(left: SmtTerm, right: SmtTerm): Boolean = equate(arrays.nodeOf(left), arrays.nodeOf(right))

    private fun equate(left: SmtArrayNode, right: SmtArrayNode): Boolean {
        step()
        val first = left.resolved()
        val second = right.resolved()
        if (first === second) return false
        val isFirstFree = first.form === SmtArrayNode.Free
        val isSecondFree = second.form === SmtArrayNode.Free
        val (alias, target) = when {
            isFirstFree && isSecondFree -> if (first.term.id < second.term.id) second to first else first to second
            isSecondFree && !reaches(first, second) -> second to first
            isFirstFree && !reaches(second, first) -> first to second
            else -> {
                rootPairs.add(first to second)
                return false
            }
        }
        alias.form = SmtArrayNode.Same(target)
        return true
    }

    // Whether a read of [start] can pass through [target], which then cannot stand for [start].
    private fun reaches(start: SmtArrayNode, target: SmtArrayNode): Boolean {
        val seen = HashSet<SmtArrayNode>()
        val pending = arrayListOf(start)
        while (pending.isNotEmpty()) {
            step()
            val node = pending.removeAt(pending.lastIndex).resolved()
            if (node === target) return true
            if (!seen.add(node)) continue
            when (val form = node.form) {
                is SmtArrayNode.Stored -> {
                    pending += form.base
                    if (form.value.sort is SmtTermSort.Array) pending += arrays.nodeOf(form.value)
                }
                is SmtArrayNode.Chosen -> {
                    pending += form.whenTrue
                    pending += form.whenFalse
                }
                is SmtArrayNode.Constant ->
                    if (form.element.sort is SmtTermSort.Array) pending += arrays.nodeOf(form.element)
                is SmtArrayNode.Selected -> pending += form.array
                is SmtArrayNode.Same, SmtArrayNode.Free -> Unit
            }
        }
        return false
    }

    private fun mergeReads(): Boolean {
        var changed = false
        val first = HashMap<Pair<SmtArrayNode, Any>, SmtTerm>()
        for (read in arrays.reads) {
            val place = placeOf(arrays.nodeOf(read.array), read.index)
            val known = place.element ?: first.getOrPut(place.node to place.key) { read.result }
            if (facts.valueOf(known) == facts.valueOf(read.result) || !settledReads.add(read.result.id)) continue
            if (equalities.merge(known, read.result)) changed = true
        }
        val firstArrays = HashMap<Pair<SmtArrayNode, Any>, SmtArrayNode>()
        for (node in arrays.nodes) {
            val form = node.form as? SmtArrayNode.Selected ?: continue
            val place = placeOf(form.array, form.index)
            val known = place.element?.let(arrays::nodeOf)
                ?: firstArrays.getOrPut(place.node to place.key) { node }
            val target = known.resolved()
            if (target === node) continue
            node.form = SmtArrayNode.Same(target)
            changed = true
        }
        return changed
    }

    // States the reads and comparisons of the script. The differences between terms have to be known by then.
    fun stateSource() {
        bindsSelected = true
        for (position in arrays.nodes.indices) plain(arrays.nodes[position])
        for (position in arrays.equalities.indices) {
            if (session.isRootUnsat()) return
            val equality = arrays.equalities[position]
            stateTruth(plain(equality.left), plain(equality.right), equality.truth)
        }
        for ((left, right) in rootPairs) equalities.stateEqual(left.term, right.term, emptyList())
        for (read in arrays.reads) {
            if (session.isRootUnsat()) return
            if (read.result.id !in settledReads) readInto(arrays.nodeOf(read.array), read.index, read.result)
        }
    }

    // States what the reads and comparisons so far entail for the elements.
    fun stateElements() {
        settle()
        while (!session.isRootUnsat()) {
            val component = withConstant.map { it.root() }.filter { root ->
                !root.isCovered && root.agreements.any { !it.coversOthers }
            }.maxByOrNull { depthOf(it.sort) } ?: break
            coverOthers(component)
            settle()
        }
    }

    // Rejects a comparison that relied on an index without a term, when the indices stated later took all of them.
    fun requireOpenIndices() {
        for (component in withConstant.map { it.root() }) {
            val size = component.indices.size
            if (component.needsOther && minimumCount(component.sort.index, size + 1) <= size) rejectConstant(component)
        }
        for (node in arrays.nodes) node.resolved()
    }

    // The truth of `left = right` for two arrays.
    fun equal(left: SmtTerm, right: SmtTerm): SmtTerm {
        val first = plain(arrays.nodeOf(left))
        val second = plain(arrays.nodeOf(right))
        if (first === second) return session.boolConst(true)
        if (facts.differ(first, second)) return session.boolConst(false)
        truths[first to second]?.let { return it }
        val shared = sharedBy(first, second)
        val truth = if (shared == null) session.declareConst(".equal", SmtTermSort.Bool)
        else session.and(comparisons(first, second, shared))
        remember(first, second, truth)
        if (shared == null) define(first, second, truth)
        return truth
    }

    // States that two arrays are equal unless one of [alternatives] holds.
    fun stateEqual(left: SmtTerm, right: SmtTerm, alternatives: List<SmtTerm>) {
        val first = plain(arrays.nodeOf(left))
        val second = plain(arrays.nodeOf(right))
        if (first === second) return
        val exempt = if (alternatives.isEmpty()) null else session.or(alternatives)
        val shared = sharedBy(first, second)
        if (shared == null) return connect(first, second, exempt)
        for (index in storesAbove(shared, first, second)) {
            equalities.stateEqual(read(first, index), read(second, index), listOfNotNull(exempt))
        }
    }

    private fun remember(left: SmtArrayNode, right: SmtArrayNode, truth: SmtTerm) {
        truths[left to right] = truth
        truths[right to left] = truth
    }

    // Defines [truth], which the script holds, as that of `left = right`.
    private fun stateTruth(left: SmtArrayNode, right: SmtArrayNode, truth: SmtTerm) {
        val known = if (left === right) session.boolConst(true) else truths[left to right]
        if (known != null) return equalities.stateEqual(known, truth, emptyList())
        remember(left, right, truth)
        val shared = sharedBy(left, right) ?: return define(left, right, truth)
        val comparisons = comparisons(left, right, shared)
        for (comparison in comparisons) session.assertRootClause(listOf(session.not(truth), comparison))
        session.assertRootClause(comparisons.map(session::not) + truth)
    }

    private fun comparisons(left: SmtArrayNode, right: SmtArrayNode, shared: SmtArrayNode): List<SmtTerm> =
        storesAbove(shared, left, right).map { index -> equalities.equal(read(left, index), read(right, index)) }

    private fun define(left: SmtArrayNode, right: SmtArrayNode, truth: SmtTerm) {
        val known = facts.truthOf(truth)
        if (known != false) connect(left, right, if (known == true) null else session.not(truth))
        if (known == true) return
        var first = left.term
        var second = right.term
        while (true) {
            val sort = first.sort as? SmtTermSort.Array ?: break
            val index = session.declareConst(".index", sort.index).also(introduced::add)
            val element = read(arrays.nodeOf(first), index)
            second = read(arrays.nodeOf(second), index)
            first = element
        }
        session.assertRootClause(listOf(truth, session.not(equalities.equal(first, second))))
    }

    // The node that a read of [node] starts at: behind the terms it equals and the choices that are settled.
    private fun plain(node: SmtArrayNode): SmtArrayNode {
        var plain = node.resolved()
        while (true) {
            step()
            val form = plain.form
            plain = when {
                form is SmtArrayNode.Chosen -> when (facts.truthOf(form.condition)) {
                    true -> form.whenTrue.resolved()
                    false -> form.whenFalse.resolved()
                    null -> return plain
                }
                form is SmtArrayNode.Selected && bindsSelected -> {
                    val element = arrays.nodeOf(read(form.array, form.index)).resolved()
                    plain.form = SmtArrayNode.Same(element)
                    element
                }
                else -> return plain
            }
        }
    }

    private fun keyOf(index: SmtTerm?): Any = if (index == null) OtherIndex else facts.valueOf(index)

    // The value of the index of a store. Until all equal terms are merged it can still change.
    private fun keyOf(node: SmtArrayNode, form: SmtArrayNode.Stored): Any =
        if (bindsSelected) storeKeys.getOrPut(node) { facts.valueOf(form.index) } else facts.valueOf(form.index)

    // Follows a read at [index] as far as no model can turn it. A null [index] is one that no term stands for.
    private fun placeOf(start: SmtArrayNode, index: SmtTerm?, key: Any = keyOf(index)): Place {
        var node = plain(start)
        val constantQuery = bindsSelected && (index == null || isDisjointConstant(key))
        while (true) {
            step()
            when (val form = node.form) {
                is SmtArrayNode.Constant -> return Place(node, key, form.element)
                is SmtArrayNode.Stored -> {
                    if (constantQuery) {
                        val slot = constantStoreRunOf(node)
                        if (slot != null) {
                            if (index == null) {
                                node = plain(slot.run.base)
                                continue
                            }
                            val hit = slot.run.lookup(slot.depth, key)
                            if (hit != null) return Place(node, key, hit)
                            node = plain(slot.run.base)
                            continue
                        }
                    }
                    if (index != null) {
                        val stored = keyOf(node, form)
                        if (stored == key) return Place(node, key, form.value)
                        if (!facts.differ(stored, key)) return Place(node, key, null)
                    }
                    node = plain(form.base)
                }
                else -> return Place(node, key, null)
            }
        }
    }

    // Scalar/word constants compare by exact equality: equal keys match and distinct keys always differ.
    private fun isDisjointConstant(key: Any): Boolean = key !is SmtDatatypeNode && facts.isConstant(key)

    private fun constantStoreRunOf(start: SmtArrayNode): StoreRunSlot? {
        if (start in constantStoreRuns) return constantStoreRuns[start]
        val chain = ArrayList<SmtArrayNode>()
        var cursor = start
        while (cursor !in constantStoreRuns) {
            step()
            val form = cursor.form as? SmtArrayNode.Stored ?: break
            if (!isDisjointConstant(keyOf(cursor, form))) break
            chain.add(cursor)
            cursor = form.base.resolved()
        }
        if (chain.isEmpty()) {
            constantStoreRuns[start] = null
            return null
        }
        for (i in chain.lastIndex downTo 0) {
            step()
            val current = chain[i]
            val form = current.form as SmtArrayNode.Stored
            val key = keyOf(current, form)
            val pred = form.base.resolved()
            val predSlot = constantStoreRuns[pred]
            if (predSlot != null && predSlot.depth == predSlot.run.size) {
                val depth = predSlot.run.add(key, form.value)
                constantStoreRuns[current] = StoreRunSlot(predSlot.run, depth)
                continue
            }
            val predForm = pred.form as? SmtArrayNode.Stored
            if (predForm != null && pred in constantStoreRuns && predSlot == null &&
                isDisjointConstant(keyOf(pred, predForm))
            ) {
                val run = ConstantStoreRun(predForm.base.resolved())
                val firstDepth = run.add(keyOf(pred, predForm), predForm.value)
                constantStoreRuns[pred] = StoreRunSlot(run, firstDepth)
                val secondDepth = run.add(key, form.value)
                constantStoreRuns[current] = StoreRunSlot(run, secondDepth)
                continue
            }
            if (i > 0) {
                val run = ConstantStoreRun(pred)
                val depth = run.add(key, form.value)
                constantStoreRuns[current] = StoreRunSlot(run, depth)
                continue
            }
            constantStoreRuns[current] = null
        }
        return constantStoreRuns[start]
    }

    private class WriteHistory(private val firstDepth: Int, private val firstValue: SmtTerm) {
        private var moreDepths: IntArrayList? = null
        private var moreValues: ArrayList<SmtTerm>? = null

        fun append(depth: Int, value: SmtTerm) {
            val depths = moreDepths ?: IntArrayList(2).also { moreDepths = it }
            val values = moreValues ?: ArrayList<SmtTerm>(2).also { moreValues = it }
            depths.add(depth)
            values.add(value)
        }

        fun latestAtOrBefore(depth: Int): SmtTerm? {
            if (depth < firstDepth) return null
            val depths = moreDepths ?: return firstValue
            val values = moreValues ?: return firstValue
            if (depth < depths[0]) return firstValue
            val last = depths.size - 1
            if (depth >= depths[last]) return values[last]
            var lo = 0
            var hi = last
            while (lo < hi) {
                val mid = (lo + hi + 1) ushr 1
                if (depths[mid] <= depth) lo = mid else hi = mid - 1
            }
            return values[lo]
        }
    }

    private class ConstantStoreRun(val base: SmtArrayNode) {
        var size = 0
        private val writes = HashMap<Any, WriteHistory>()

        fun add(key: Any, value: SmtTerm): Int {
            val depth = ++size
            val existing = writes[key]
            if (existing == null) writes[key] = WriteHistory(depth, value) else existing.append(depth, value)
            return depth
        }

        fun lookup(depth: Int, key: Any): SmtTerm? = writes[key]?.latestAtOrBefore(depth)
    }

    private class StoreRunSlot(val run: ConstantStoreRun, val depth: Int)

    private fun knownElement(place: Place): SmtTerm? = place.element ?: when {
        place.node.form !== SmtArrayNode.Free -> elements[place.node to place.key]
        place.key === OtherIndex -> place.node.elsewhere
        else -> place.node.reads[place.key]?.value
    }

    // The element of [array] at [index], without recursion over its stores and choices.
    private fun read(array: SmtArrayNode, index: SmtTerm?): SmtTerm {
        val key = keyOf(index)
        val pending = arrayListOf(array)
        while (true) {
            val place = placeOf(pending.last(), index, key)
            val element = knownElement(place) ?: when (val form = place.node.form) {
                is SmtArrayNode.Stored -> elementOrPend(form.base, index, key, pending)?.let { rest ->
                    pick(equalities.equal(form.index, checkNotNull(index)), form.value, rest)
                }
                is SmtArrayNode.Chosen -> elementOrPend(form.whenTrue, index, key, pending)?.let { whenTrue ->
                    elementOrPend(form.whenFalse, index, key, pending)?.let { whenFalse ->
                        pick(form.condition, whenTrue, whenFalse)
                    }
                }
                else -> readFree(place, index, null)
            } ?: continue
            if (place.node.form !== SmtArrayNode.Free) elements[place.node to place.key] = element
            pending.removeAt(pending.lastIndex)
            if (pending.isEmpty()) return element
        }
    }

    private fun elementOrPend(
        array: SmtArrayNode,
        index: SmtTerm?,
        key: Any,
        pending: MutableList<SmtArrayNode>,
    ): SmtTerm? {
        val known = knownElement(placeOf(array, index, key))
        if (known == null) pending += array
        return known
    }

    private fun pick(condition: SmtTerm, whenTrue: SmtTerm, whenFalse: SmtTerm): SmtTerm {
        if (facts.valueOf(whenTrue) == facts.valueOf(whenFalse)) return whenTrue
        return when (facts.truthOf(condition)) {
            true -> whenTrue
            false -> whenFalse
            null -> choice(condition, whenTrue, whenFalse)
        }
    }

    // Makes [target] the element of [array] at [index], which takes no term for the last choice of the read.
    private fun readInto(array: SmtArrayNode, index: SmtTerm, target: SmtTerm) {
        val place = placeOf(array, index)
        val known = knownElement(place)
        if (known != null) return equalities.stateEqual(known, target, emptyList())
        when (val form = place.node.form) {
            is SmtArrayNode.Stored ->
                pickInto(equalities.equal(form.index, index), form.value, read(form.base, index), target)
            is SmtArrayNode.Chosen ->
                pickInto(form.condition, read(form.whenTrue, index), read(form.whenFalse, index), target)
            else -> {
                readFree(place, index, target)
                return
            }
        }
        elements[place.node to place.key] = target
    }

    private fun pickInto(condition: SmtTerm, whenTrue: SmtTerm, whenFalse: SmtTerm, target: SmtTerm) {
        if (facts.valueOf(whenTrue) == facts.valueOf(whenFalse)) {
            return equalities.stateEqual(whenTrue, target, emptyList())
        }
        equalities.stateEqual(whenTrue, target, listOf(session.not(condition)))
        equalities.stateEqual(whenFalse, target, listOf(condition))
    }

    // The first read of a free array at an index, whose element is [target] or a term of its own.
    private fun readFree(place: Place, index: SmtTerm?, target: SmtTerm?): SmtTerm {
        val array = place.node
        val sort = array.term.sort as SmtTermSort.Array
        val element = target ?: session.declareConst(".element", sort.element)
        introduced += element
        if (index == null) {
            array.elsewhere = element
            return element
        }
        if (sort.element is SmtTermSort.Array) arrays.nodeOf(element).origin = SmtArrayNode.Origin(array, index)
        val read = SmtArrayRead(index, element)
        array.reads[place.key] = read
        if (array in compared) unread.addLast(array to read) else if (sort.index is SmtTermSort.Array) compare(array)
        components[array]?.let { addIndex(it.root(), place.key, index) }
        return element
    }

    // Has the elements of [array] compared, and those of the arrays that hold it, as equal elements of those have equal
    // elements themselves.
    private fun compare(array: SmtArrayNode) {
        var next: SmtArrayNode? = array
        while (next != null && next !in compared) {
            compared[next] = SmtCongruentSelections(arity = 1, facts, equalities, ::step)
            for (read in next.reads.values) unread.addLast(next to read)
            next = next.origin?.array
        }
    }

    // Has two arrays agree at every index of their component unless [exempt] holds.
    private fun connect(left: SmtArrayNode, right: SmtArrayNode, exempt: SmtTerm?) {
        if (!agreed.add(Triple(left, right, exempt?.let(facts::valueOf)))) return
        val component = unite(componentOf(left), componentOf(right))
        component.agreements += Agreement(left, right, exempt)
        await(component)
    }

    // The component of [start], which takes in every array that a read of it can pass through.
    private fun componentOf(start: SmtArrayNode): Component {
        var component = Component(start.term.sort as SmtTermSort.Array)
        val pending = arrayListOf(start)
        while (pending.isNotEmpty()) {
            step()
            val node = plain(pending.removeAt(pending.lastIndex))
            val known = components[node]
            if (known != null) {
                component = unite(known.root(), component)
                continue
            }
            val form = node.form
            if (form is SmtArrayNode.Constant) {
                if (!component.holdsConstant) withConstant += component
                component.holdsConstant = true
                continue
            }
            components[node] = component
            when (form) {
                is SmtArrayNode.Stored -> {
                    addIndex(component, keyOf(node, form), form.index)
                    pending += form.base
                }
                is SmtArrayNode.Chosen -> {
                    pending += form.whenTrue
                    pending += form.whenFalse
                }
                else -> {
                    for ((key, read) in node.reads) addIndex(component, key, read.index)
                    node.origin?.let { compare(it.array) }
                }
            }
        }
        return component
    }

    private fun unite(left: Component, right: Component): Component {
        if (left === right) return left
        val (small, large) = if (left.indices.size < right.indices.size) left to right else right to left
        large.absorb(small)
        await(large)
        return large
    }

    private fun addIndex(component: Component, key: Any, index: SmtTerm) {
        if (component.add(key, index)) await(component)
    }

    private fun await(component: Component) {
        if (component.isWaiting || component.agreements.isEmpty()) return
        component.isWaiting = true
        waiting.addLast(component)
    }

    // States the elements that connected arrays share until no statement takes a further read.
    private fun settle() {
        while (!session.isRootUnsat()) {
            step()
            val component = waiting.removeFirstOrNull()
            if (component != null) {
                component.isWaiting = false
                if (component.root() === component) stateAgreements(component)
                continue
            }
            val (array, read) = unread.removeFirstOrNull() ?: return
            compared.getValue(array).add(SmtSelection(listOf(read.index), read.value, facts))
        }
    }

    private fun stateAgreements(component: Component) {
        var position = 0
        while (position < component.agreements.size) {
            val agreement = component.agreements[position++]
            val alternatives = listOfNotNull(agreement.exempt)
            while (agreement.next < component.keys.size) {
                step()
                val key = component.keys[agreement.next++]
                if (key in agreement.stated || alternatives.any { facts.truthOf(it) == true }) continue
                val index = component.indices.getValue(key)
                equalities.stateEqual(read(agreement.left, index), read(agreement.right, index), alternatives)
                // The component that took this one in waits for its turn.
                if (component.root() !== component || session.isRootUnsat()) return
            }
        }
    }

    // Has the agreements of a component with a constant array cover the indices that no term stands for.
    private fun coverOthers(component: Component) {
        val sort = component.sort.index
        val size = component.indices.size
        if (minimumCount(sort, size + 1) > size) {
            component.needsOther = true
            for (agreement in component.agreements.toList()) {
                if (agreement.coversOthers) continue
                agreement.coversOthers = true
                val alternatives = listOfNotNull(agreement.exempt)
                equalities.stateEqual(read(agreement.left, null), read(agreement.right, null), alternatives)
            }
        } else if (datatypes.isFinite(sort)) {
            component.isCovered = true
            for (value in valuesOf(sort)) addIndex(component.root(), facts.valueOf(value), value)
        } else {
            rejectConstant(component)
        }
    }

    // The script can hold a sort of open size to the values of its terms, and then this comparison may cover them all.
    private fun rejectConstant(component: Component): Nothing =
        smtUnsupported("a constant array over ${component.sort.index} is compared, and the size of that sort is open")

    // The number of values that [sort] is sure to have, up to [limit].
    private fun minimumCount(sort: SmtTermSort, limit: Int): Int = datatypes.valueCount(sort, limit, freeCount = 1)

    // Every value of a finite sort that has no more of them than a component has indices.
    private fun valuesOf(sort: SmtTermSort): List<SmtTerm> = sortValues.getOrPut(sort) { listValues(sort) }

    private fun listValues(sort: SmtTermSort): List<SmtTerm> = when (sort) {
        SmtTermSort.Bool -> listOf(session.boolConst(false), session.boolConst(true))
        is SmtTermSort.BitVector -> List(1 shl sort.width) { value ->
            step()
            session.bvConst(value.toString(2).padStart(sort.width, '0'))
        }
        is SmtTermSort.Array -> {
            val elements = valuesOf(sort.element)
            var values = elements.map { session.constantArray(sort, it) }
            for (index in valuesOf(sort.index).drop(1)) {
                values = values.flatMap { array ->
                    elements.map { element ->
                        step()
                        session.store(array, index, element)
                    }
                }
            }
            values
        }
        is SmtTermSort.Datatype -> datatypes.layoutOf(sort).constructors.withIndex().flatMap { (index, constructor) ->
            var fields = listOf(emptyList<SmtTerm>())
            for (field in constructor.fields) {
                val values = valuesOf(field.sort)
                fields = fields.flatMap { held ->
                    values.map { value ->
                        step()
                        held + value
                    }
                }
            }
            fields.map { session.construct(sort, index, it) }
        }
        else -> error("$sort has no finite list of values")
    }

    private fun depthOf(sort: SmtTermSort): Int = when (sort) {
        is SmtTermSort.Array -> 1 + maxOf(depthOf(sort.index), depthOf(sort.element))
        is SmtTermSort.Datatype -> sortDepths.getOrPut(sort) {
            step()
            datatypes.layoutOf(sort).takeIf { !it.isRecursive }?.constructors.orEmpty()
                .maxOfOrNull { constructor -> constructor.fields.maxOfOrNull { depthOf(it.sort) } ?: 0 } ?: 0
        }
        else -> 0
    }

    // States that the elements of a free array at equal indices are equal, and answers whether there were further
    // reads. An array that another one holds is read by its own index together with those that lead to it, so arrays at
    // different places are never read alike.
    fun stateCongruence(): Boolean {
        val reads = HashMap<SmtArrayNode, MutableList<SmtArrayRead>>()
        val selections = LinkedHashMap<SmtArrayNode, ArrayList<SmtSelection>>()
        for (node in arrays.nodes) {
            val sort = node.term.sort as SmtTermSort.Array
            val isStated = node in compared || sort.element is SmtTermSort.Array
            if (node.form !== SmtArrayNode.Free || node.reads.isEmpty() || isStated) continue
            val path = ArrayDeque<SmtTerm>()
            var root = node
            while (true) {
                val origin = root.origin?.takeIf { it.array !in compared } ?: break
                path.addFirst(origin.index)
                root = origin.array
            }
            val stated = congruences[root]?.stated.orEmpty()
            val further = node.reads.values.filter { it !in stated }
            if (further.isEmpty()) continue
            reads.getOrPut(root) { ArrayList() } += further
            val group = selections.getOrPut(root) { ArrayList() }
            for (read in further) group += SmtSelection(path + read.index, read.value, facts)
        }
        for ((array, group) in selections) {
            if (session.isRootUnsat()) return true
            val isFirst = array !in congruences
            val congruence = congruences.getOrPut(array) { congruenceOf(array, group) }
            congruence.stated += reads.getValue(array)
            for (selection in group) {
                when {
                    congruence.cells.isEmpty() -> congruence.pairs.add(selection)
                    // Every constant is one of the first cells.
                    isFirst && facts.isConstant(selection.values[0]) -> Unit
                    else -> for (cell in congruence.cells) {
                        step()
                        equalities.stateCongruent(cell, selection)
                    }
                }
            }
        }
        return selections.isNotEmpty()
    }

    // An array has one element for every value of its index when those are fewer than the open reads.
    private fun congruenceOf(array: SmtArrayNode, selections: List<SmtSelection>): Congruence {
        val arity = selections[0].arguments.size
        val sort = array.term.sort as SmtTermSort.Array
        val count = finiteCount(sort.index)
        val hasCells = arity == 1 && count != null &&
            selections.count { !facts.isConstant(it.values[0]) } > count
        val cells = if (hasCells) valuesOf(sort.index) else emptyList()
        return Congruence(
            cells.map { index ->
                val known = array.reads[facts.valueOf(index)]?.value
                SmtSelection(listOf(index), known ?: declareCell(sort.element), facts)
            },
            SmtCongruentSelections(arity, facts, equalities, ::step),
        )
    }

    private fun finiteCount(sort: SmtTermSort): Int? = when {
        sort == SmtTermSort.Bool -> 2
        sort is SmtTermSort.BitVector && sort.width < Int.SIZE_BITS - 1 -> 1 shl sort.width
        sort is SmtTermSort.Datatype -> datatypes.layoutOf(sort).takeIf { it.isEnumeration }?.constantCount
        else -> null
    }

    private fun declareCell(sort: SmtTermSort): SmtTerm =
        session.declareConst(".cell", sort).also(introduced::add)

    private fun step() = control.polynomialSourceCheckpoint(1)

    // Stands for every index that no term stands for.
    private data object OtherIndex

    // The nearest node that every read of either array passes through, or null when there is none.
    private fun sharedBy(left: SmtArrayNode, right: SmtArrayNode): SmtArrayNode? {
        rank(left)
        rank(right)
        return nearestShared(left, right)
    }

    private fun nearestShared(left: SmtArrayNode, right: SmtArrayNode): SmtArrayNode? {
        var first = left
        var second = right
        while (first !== second) {
            step()
            val aboveFirst = dominators.getValue(first)
            val aboveSecond = dominators.getValue(second)
            if (aboveFirst.depth >= aboveSecond.depth) first = aboveFirst.node ?: return null
            else second = aboveSecond.node ?: return null
        }
        return first
    }

    private fun rank(start: SmtArrayNode) {
        val pending = arrayListOf(start)
        while (pending.isNotEmpty()) {
            step()
            val node = pending.last()
            if (node in dominators) {
                pending.removeAt(pending.lastIndex)
                continue
            }
            val next = when (val form = node.form) {
                is SmtArrayNode.Stored -> listOf(plain(form.base))
                is SmtArrayNode.Chosen -> listOf(plain(form.whenTrue), plain(form.whenFalse))
                else -> emptyList()
            }
            val unranked = next.filter { it !in dominators }
            if (unranked.isNotEmpty()) {
                pending += unranked
                continue
            }
            val nearest = if (next.isEmpty()) null else nearestShared(next.first(), next.last())
            dominators[node] = Dominator(nearest, if (nearest == null) 0 else dominators.getValue(nearest).depth + 1)
        }
    }

    // The indices of the stores that reads of the two arrays can pass before they reach [shared].
    private fun storesAbove(shared: SmtArrayNode, left: SmtArrayNode, right: SmtArrayNode): List<SmtTerm> {
        val indices = LinkedHashMap<Any, SmtTerm>()
        val seen = HashSet<SmtArrayNode>()
        val pending = arrayListOf(left, right)
        while (pending.isNotEmpty()) {
            step()
            // The shared node can be a choice that was settled after the nodes were ranked.
            val node = pending.removeAt(pending.lastIndex).resolved()
            if (node === shared || !seen.add(node)) continue
            when (val form = node.form) {
                is SmtArrayNode.Stored -> {
                    indices.getOrPut(keyOf(node, form)) { form.index }
                    pending += form.base
                }
                is SmtArrayNode.Chosen -> {
                    val truth = facts.truthOf(form.condition)
                    if (truth != false) pending += form.whenTrue
                    if (truth != true) pending += form.whenFalse
                }
                else -> error("a read passes by the node that every read passes through")
            }
        }
        return indices.values.toList()
    }
}

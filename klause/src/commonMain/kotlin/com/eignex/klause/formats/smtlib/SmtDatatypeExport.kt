package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.theory.smt.SmtDatatypeLayout
import com.eignex.klause.theory.smt.SmtDatatypeNode
import com.eignex.klause.theory.smt.SmtDatatypePosition
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf

// States for a recording session what its search would find about datatypes. Terms that the script makes equal are one
// node. Others are compared by numbers that stand for their values and lie in the band of their constructor, so a
// value has exactly one constructor without a statement about it. What is stated for the terms:
//  - Two nodes that comparisons connect have equal fields when their numbers are equal, also those that a selector of
//    another constructor reads.
//  - Two nodes that may not count as different while they are equal differ in a field when their numbers differ and
//    their constructors do not. Nothing is needed when one of them has a field that no term stands for and whose sort
//    has as many values as there are nodes, since that field can hold a value of its own.
//  - A node is above the nodes in its fields where a path through fields and connected nodes can lead back to it.
internal class SmtDatatypeExport(
    private val session: SmtTermSession,
    private val recorder: ProblemRecorder,
    private val facts: SmtRootFacts,
    private val equalities: SmtStatedEqualities,
    private val control: ExecutionControl,
) {
    // Two nodes whose values differ when their numbers do, with the constructors for which that is stated. A flag
    // stands for two fields being different of which one is held by other nodes only.
    private class Separation(val left: SmtDatatypeNode, val right: SmtDatatypeNode) {
        val stated = HashMap<Int, Map<Int, SmtTerm>>()
        val compared = HashSet<Triple<SmtDatatypePosition, SmtDatatypeNode, SmtDatatypeNode>>()
    }

    // Nodes that comparisons connect, directly or through others.
    private class Component(node: SmtDatatypeNode) {
        val nodes = arrayListOf(node)
        private var parent: Component? = null

        fun root(): Component {
            var root = this
            while (true) root = root.parent ?: break
            if (root !== this) parent = root
            return root
        }

        fun absorb(other: Component) {
            nodes += other.nodes
            other.parent = this
        }
    }

    private val datatypes = session.recordedDatatypes

    private var mergedPairs = 0
    private var statedChoices = 0
    private val components = LinkedHashMap<SmtDatatypeNode, Component>()
    private val separations = LinkedHashMap<Pair<SmtDatatypeNode, SmtDatatypeNode>, Separation>()
    private val agreed = HashSet<Triple<SmtDatatypeNode, SmtDatatypeNode, SmtDatatypePosition>>()

    // The values that a selector of another constructor reads from the constructors without fields.
    private val cells = ArrayList<SmtTerm>()

    val isEmpty: Boolean get() = datatypes.nodes.isEmpty()

    // The terms that stand for fields.
    val introduced: List<SmtTerm> get() = cells + datatypes.nodes.flatMap { it.fields.values }

    // Makes nodes that the script states to be equal one node, and answers whether that made further terms equal.
    fun mergeEqual(): Boolean {
        var changed = false
        while (mergedPairs < datatypes.stated.size) {
            val (left, right) = datatypes.stated[mergedPairs++]
            if (equate(left, right)) changed = true
        }
        for (comparison in datatypes.comparisons) {
            step()
            if (facts.truthOf(comparison.truth) == true && equate(comparison.left, comparison.right)) changed = true
        }
        for (choice in datatypes.choices) {
            step()
            val chosen = when (facts.truthOf(choice.condition)) {
                true -> choice.whenTrue
                false -> choice.whenFalse
                null -> choice.whenTrue.takeIf { facts.valueOf(it) == facts.valueOf(choice.whenFalse) } ?: continue
            }
            if (equate(choice.result, chosen)) changed = true
        }
        for (position in datatypes.nodes.indices) {
            val node = datatypes.nodes[position]
            if (node.resolved() === node && settleConstructor(node)) changed = true
        }
        return mergeBuilt() || changed
    }

    fun equate(left: SmtTerm, right: SmtTerm): Boolean = equate(datatypes.nodeOf(left), datatypes.nodeOf(right))

    private fun equate(left: SmtDatatypeNode, right: SmtDatatypeNode): Boolean {
        var changed = false
        val pending = arrayListOf(left to right)
        while (pending.isNotEmpty() && !session.isRootUnsat()) {
            step()
            val pair = pending.removeAt(pending.lastIndex)
            val first = pair.first.resolved()
            val second = pair.second.resolved()
            if (first === second) continue
            changed = true
            val (target, joined) = if (first.term.id < second.term.id) first to second else second to first
            if (target.constructor < 0) target.constructor = joined.constructor
            if (joined.constructor >= 0 && joined.constructor != target.constructor) {
                refute()
                break
            }
            joined.joins(target)
            target.isGround = target.isGround || joined.isGround
            target.selected += joined.selected
            for ((position, field) in joined.fields) {
                val held = target.fields.getOrPut(position) { field }
                val node = datatypes.nodeOrNull(field)
                if (node == null) equalities.merge(held, field) else pending += datatypes.nodeOf(held) to node
            }
            for ((constructor, tester) in joined.testers) {
                equalities.merge(target.testers.getOrPut(constructor) { tester }, tester)
            }
            val number = target.number
            if (number == null) target.number = joined.number
            else joined.number?.let { equalities.merge(number, it) }
            settleTesters(target)
        }
        return changed
    }

    // Learns the constructor of a node from the tests that the script settles.
    private fun settleConstructor(node: SmtDatatypeNode): Boolean {
        if (node.constructor >= 0) return false
        val possible = possibleConstructors(node)
        if (possible.isEmpty()) refute()
        val constructor = possible.singleOrNull() ?: return false
        if (node.layout.numberOf(constructor) >= 0) {
            return equate(node, datatypes.nodeOf(session.construct(node.layout.sort, constructor)))
        }
        node.constructor = constructor
        settleTesters(node)
        return true
    }

    private fun settleTesters(node: SmtDatatypeNode) {
        if (node.constructor < 0) return
        for ((constructor, tester) in node.testers) {
            session.assertRootClause(listOf(if (constructor == node.constructor) tester else session.not(tester)))
        }
    }

    private fun possibleConstructors(node: SmtDatatypeNode): List<Int> {
        if (node.constructor >= 0) return listOf(node.constructor)
        node.testers.entries.firstOrNull { facts.truthOf(it.value) == true }?.let { return listOf(it.key) }
        return node.layout.constructors.indices.filter { constructor ->
            node.testers[constructor]?.let(facts::truthOf) != false
        }
    }

    // Nodes with one constructor and equal fields are equal.
    private fun mergeBuilt(): Boolean {
        var changed = false
        val first = HashMap<List<Any>, SmtDatatypeNode>()
        for (position in datatypes.nodes.indices) {
            step()
            val node = datatypes.nodes[position]
            if (node.resolved() !== node || !node.isComplete) continue
            val parts = listOf(node.layout.sort, node.constructor, node.ownFields().map(facts::valueOf))
            if (equate(first.getOrPut(parts) { node }, node)) changed = true
        }
        return changed
    }

    // No value is inside itself.
    fun refuteCycles() {
        val opened = HashSet<SmtDatatypeNode>()
        val closed = HashSet<SmtDatatypeNode>()
        for (start in datatypes.nodes) {
            val pending = arrayListOf(start.resolved())
            while (pending.isNotEmpty()) {
                step()
                val node = pending.last()
                if (node in closed || !opened.add(node)) {
                    closed += node
                    pending.removeAt(pending.lastIndex)
                    continue
                }
                if (node.constructor < 0) continue
                for (index in node.layout.constructors[node.constructor].fields.indices) {
                    val field = node.fields[SmtDatatypePosition(node.constructor, index)] ?: continue
                    val held = datatypes.nodeOrNull(field)?.resolved() ?: continue
                    if (held in closed) continue
                    if (held in opened) return refute()
                    pending += held
                }
            }
        }
    }

    // States the comparisons and selections of the script. The differences between terms have to be known by then.
    fun stateSource() {
        for (comparison in datatypes.comparisons) {
            step()
            val left = comparison.left.resolved()
            val right = comparison.right.resolved()
            when {
                left === right -> session.assertRootClause(listOf(comparison.truth))
                facts.truthOf(comparison.truth) == null && facts.differ(left, right) ->
                    session.assertRootClause(listOf(session.not(comparison.truth)))
                else -> relate(left, right)
            }
        }
        for (group in datatypes.distinct) {
            for (first in group.indices) {
                for (second in first + 1 until group.size) {
                    step()
                    if (group[first].resolved() === group[second].resolved()) return refute()
                    separate(group[first].resolved(), group[second].resolved())
                }
            }
        }
        val selections = LinkedHashMap<Pair<SmtTermSort, SmtDatatypePosition>, ArrayList<SmtDatatypeNode>>()
        for (node in datatypes.nodes) {
            if (node.resolved() !== node) continue
            for (position in node.selected) {
                if (possibleConstructors(node).all { it == position.constructor }) continue
                selections.getOrPut(node.layout.sort to position) { ArrayList() } += node
            }
        }
        for ((key, holders) in selections) stateSelections(key.second, holders)
    }

    // States that a selector reads equal fields from equal values of the other constructors. Nodes that may have
    // another constructor with fields are related, and then they agree in all that they hold.
    private fun stateSelections(position: SmtDatatypePosition, holders: List<SmtDatatypeNode>) {
        val layout = holders[0].layout
        val related = HashSet<Pair<SmtDatatypeNode, SmtDatatypeNode>>()
        for ((index, right) in holders.withIndex()) {
            for (left in holders.subList(0, index)) {
                step()
                if (facts.differ(left, right)) continue
                val isPossible = layout.bands.any { constructor ->
                    constructor != position.constructor && canBe(left, constructor) && canBe(right, constructor)
                }
                if (!isPossible) continue
                relate(left, right)
                related += left to right
            }
        }
        for (constructor in layout.constructors.indices) {
            if (layout.numberOf(constructor) < 0) continue
            stateConstantSelections(position, constructor, holders.filter { canBe(it, constructor) }, related)
        }
    }

    // The same for one constructor without fields, whose field gets a term of its own when that takes fewer
    // statements than every pair of [holders].
    private fun stateConstantSelections(
        position: SmtDatatypePosition,
        constructor: Int,
        holders: List<SmtDatatypeNode>,
        related: Set<Pair<SmtDatatypeNode, SmtDatatypeNode>>,
    ) {
        fun isOther(node: SmtDatatypeNode): SmtTerm = session.not(session.datatypeTester(node, constructor))
        val constant = holders.firstOrNull { it.constructor == constructor }
        val pairs = holders.size.toLong() * (holders.size - 1) / 2
        if (constant == null && pairs <= holders.size) {
            for ((index, right) in holders.withIndex()) {
                for (left in holders.subList(0, index)) {
                    if (left to right in related) continue
                    val fields = left.fields.getValue(position) to right.fields.getValue(position)
                    equalities.stateEqual(fields.first, fields.second, listOf(isOther(left), isOther(right)))
                }
            }
            return
        }
        val field = holders[0].layout.constructors[position.constructor].fields[position.field]
        val cell = constant?.fields?.getValue(position)
            ?: session.declareConst(".cell", field.sort).also(cells::add)
        for (node in holders) {
            step()
            if (node !== constant) equalities.stateEqual(node.fields.getValue(position), cell, listOf(isOther(node)))
        }
    }

    // The truth of `left = right` for two terms that are nodes.
    fun equal(left: SmtTerm, right: SmtTerm): SmtTerm {
        val first = datatypes.nodeOf(left).resolved()
        val second = datatypes.nodeOf(right).resolved()
        if (first === second) return session.boolConst(true)
        if (facts.differ(first, second)) return session.boolConst(false)
        val comparisons = ArrayList<SmtTerm>()
        forEachDifference(first, second, compareFields = { a, b -> comparisons += equalities.equal(a, b) }) { a, b ->
            relate(a, b)
            comparisons += numbersEqual(a, b)
        }
        return session.and(comparisons)
    }

    // States that two terms are equal unless one of [alternatives] holds.
    fun stateEqual(left: SmtTerm, right: SmtTerm, alternatives: List<SmtTerm>) {
        val first = datatypes.nodeOf(left).resolved()
        val second = datatypes.nodeOf(right).resolved()
        if (facts.differ(first, second)) return session.assertRootClause(alternatives)
        forEachDifference(first, second, { a, b -> equalities.stateEqual(a, b, alternatives) }) { a, b ->
            connect(a, b)
            equalities.stateEqual(session.datatypeNumber(a), session.datatypeNumber(b), alternatives)
        }
    }

    // Takes two nodes apart into the pairs of terms that decide whether they are equal.
    private inline fun forEachDifference(
        left: SmtDatatypeNode,
        right: SmtDatatypeNode,
        compareFields: (SmtTerm, SmtTerm) -> Unit,
        compareNodes: (SmtDatatypeNode, SmtDatatypeNode) -> Unit,
    ) {
        val pending = arrayListOf(left to right)
        val seen = HashSet<Pair<SmtDatatypeNode, SmtDatatypeNode>>()
        while (pending.isNotEmpty()) {
            step()
            val pair = pending.removeAt(pending.lastIndex)
            val (first, second) = pair
            if (first === second || !seen.add(pair)) continue
            if (!first.comparesByFields || !second.comparesByFields || first.constructor != second.constructor) {
                compareNodes(first, second)
                continue
            }
            for ((firstField, secondField) in first.ownFields().zip(second.ownFields())) {
                val node = datatypes.nodeOrNull(firstField)
                if (node == null) compareFields(firstField, secondField)
                else pending += node.resolved() to datatypes.nodeOf(secondField).resolved()
            }
        }
    }

    private fun numbersEqual(left: SmtDatatypeNode, right: SmtDatatypeNode): SmtTerm =
        equalities.equal(session.datatypeNumber(left), session.datatypeNumber(right))

    private fun canBe(node: SmtDatatypeNode, constructor: Int): Boolean =
        if (node.constructor >= 0) node.constructor == constructor
        else node.testers[constructor]?.let(facts::truthOf) != false

    // Has the numbers of two nodes be equal exactly when their values are.
    private fun relate(left: SmtDatatypeNode, right: SmtDatatypeNode) {
        connect(left, right)
        separate(left, right)
    }

    private fun separate(left: SmtDatatypeNode, right: SmtDatatypeNode) {
        val pair = if (left.term.id < right.term.id) left to right else right to left
        separations.getOrPut(pair) { Separation(pair.first, pair.second) }
    }

    // Has two nodes agree in their fields when they are equal. A constructor without fields has nothing to agree in.
    private fun connect(left: SmtDatatypeNode, right: SmtDatatypeNode) {
        if (isConstant(left) || isConstant(right)) return
        val first = componentOf(left)
        val second = componentOf(right)
        if (first === second) return
        if (first.nodes.size < second.nodes.size) second.absorb(first) else first.absorb(second)
    }

    private fun isConstant(node: SmtDatatypeNode): Boolean =
        node.constructor >= 0 && node.layout.numberOf(node.constructor) >= 0

    private fun componentOf(node: SmtDatatypeNode): Component = components.getOrPut(node) { Component(node) }.root()

    private fun componentRoots(): List<Component> = components.values.filter { it.root() === it }

    // States what the comparisons so far entail for the fields, and answers whether it stated anything.
    fun stateFields(): Boolean {
        var changed = false
        while (!session.isRootUnsat()) {
            val choices = stateChoices()
            val agreements = stateAgreements()
            val differences = stateDifferences()
            if (!choices && !agreements && !differences) break
            changed = true
        }
        return changed
    }

    private fun stateChoices(): Boolean {
        val start = statedChoices
        while (statedChoices < datatypes.choices.size && !session.isRootUnsat()) {
            step()
            val choice = datatypes.choices[statedChoices++]
            equalities.stateEqual(choice.result, choice.whenTrue, listOf(session.not(choice.condition)))
            equalities.stateEqual(choice.result, choice.whenFalse, listOf(choice.condition))
        }
        return statedChoices > start
    }

    private fun stateAgreements(): Boolean {
        var changed = false
        for (component in componentRoots()) {
            val holders = LinkedHashMap<SmtDatatypePosition, ArrayList<SmtDatatypeNode>>()
            for (node in component.nodes) {
                for (position in node.fields.keys) holders.getOrPut(position) { ArrayList() } += node
            }
            for ((position, nodes) in holders) {
                for ((index, right) in nodes.withIndex()) {
                    for (left in nodes.subList(0, index)) {
                        step()
                        if (!mustAgree(left, right, position) || !agreed.add(Triple(left, right, position))) continue
                        if (session.isRootUnsat()) return true
                        stateAgreement(left, right, position)
                        changed = true
                    }
                }
            }
        }
        return changed
    }

    // Whether anything reads the field from both nodes when they are equal.
    private fun mustAgree(left: SmtDatatypeNode, right: SmtDatatypeNode, position: SmtDatatypePosition): Boolean =
        position == HEIGHT || (canBe(left, position.constructor) && canBe(right, position.constructor)) ||
            (position in left.selected && position in right.selected)

    private fun stateAgreement(left: SmtDatatypeNode, right: SmtDatatypeNode, position: SmtDatatypePosition) {
        val first = left.fields.getValue(position)
        val second = right.fields.getValue(position)
        if (facts.valueOf(first) == facts.valueOf(second) || facts.differ(left, right)) return
        if (facts.differ(facts.valueOf(first), facts.valueOf(second))) {
            session.assertPermanentLinearRelation(
                session.datatypeNumber(left), LinearOp.NE, session.datatypeNumber(right),
            )
        } else {
            equalities.stateEqual(first, second, listOf(session.not(numbersEqual(left, right))))
        }
    }

    private fun stateDifferences(): Boolean {
        var changed = false
        val counts = HashMap<Pair<SmtTermSort, Int>, Int>()
        for (node in datatypes.nodes) {
            if (node.resolved() !== node) continue
            for (constructor in node.layout.bands) {
                if (canBe(node, constructor)) {
                    counts[node.layout.sort to constructor] = (counts[node.layout.sort to constructor] ?: 0) + 1
                }
            }
        }
        // Comparing the fields can relate further nodes, which then have their turn in the next round.
        for (separation in separations.values.toList()) {
            for (constructor in separation.left.layout.bands) {
                step()
                if (session.isRootUnsat()) return true
                if (!canBe(separation.left, constructor) || !canBe(separation.right, constructor)) continue
                val count = counts.getValue(separation.left.layout.sort to constructor)
                val flags = separation.stated[constructor]
                if (flags == null) {
                    if (stateDifference(separation, constructor, count)) changed = true
                } else {
                    for ((field, flag) in flags) {
                        val position = SmtDatatypePosition(constructor, field)
                        // Terms stated since then can leave the field without a value of its own.
                        if (!hasValues(separation.left.layout.constructors[constructor].fields[field].sort, count)) {
                            session.datatypeField(separation.left, position)
                            session.datatypeField(separation.right, position)
                        }
                        if (stateSeparated(separation, position, flag)) changed = true
                    }
                }
            }
        }
        return changed
    }

    // Whether [count] terms can all have different values. A free sort has as many as the script needs.
    private fun hasValues(sort: SmtTermSort, count: Int): Boolean =
        datatypes.valueCount(sort, count, freeCount = count) >= count

    // States that two nodes with this constructor and different numbers have a field that differs, unless a field that
    // is free in one of them can take care of that. There are [count] nodes that may have the constructor.
    private fun stateDifference(separation: Separation, constructor: Int, count: Int): Boolean {
        val left = separation.left
        val right = separation.right
        val fields = left.layout.constructors[constructor].fields
        val large = fields.indices.filter { hasValues(fields[it].sort, count) }
        for (index in large) {
            val position = SmtDatatypePosition(constructor, index)
            if (holdersOf(left, position).isEmpty() || holdersOf(right, position).isEmpty()) return false
        }
        separation.stated[constructor] = emptyMap()
        if (facts.contentsDiffer(left, right)) return true
        val alternatives = ArrayList<SmtTerm>()
        val flags = LinkedHashMap<Int, SmtTerm>()
        for (index in fields.indices) {
            val position = SmtDatatypePosition(constructor, index)
            if (index in large && (position !in left.fields || position !in right.fields)) {
                flags[index] = session.declareConst(".differ", SmtTermSort.Bool)
            } else {
                val equal = equalities.equal(
                    session.datatypeField(left, position), session.datatypeField(right, position),
                )
                if (facts.truthOf(equal) == false) return true
                alternatives += session.not(equal)
            }
        }
        separation.stated[constructor] = flags
        for ((index, flag) in flags) stateSeparated(separation, SmtDatatypePosition(constructor, index), flag)
        alternatives += flags.values
        alternatives += numbersEqual(left, right)
        for (node in listOf(left, right)) alternatives += session.not(session.datatypeTester(node, constructor))
        session.assertRootClause(alternatives)
        return true
    }

    // The nodes whose field is that of [node] when they equal it: itself, or the others that it is connected to.
    private fun holdersOf(node: SmtDatatypeNode, position: SmtDatatypePosition): List<SmtDatatypeNode> {
        if (position in node.fields) return listOf(node)
        return components[node]?.root()?.nodes.orEmpty().filter { holder ->
            position in holder.fields && canBe(holder, position.constructor) && !facts.differ(node, holder)
        }
    }

    // States that [flag] tells the fields of two nodes apart, whichever nodes hold them.
    private fun stateSeparated(separation: Separation, position: SmtDatatypePosition, flag: SmtTerm): Boolean {
        var changed = false
        for (first in holdersOf(separation.left, position)) {
            for (second in holdersOf(separation.right, position)) {
                step()
                if (!separation.compared.add(Triple(position, first, second))) continue
                changed = true
                val equal = equalities.equal(first.fields.getValue(position), second.fields.getValue(position))
                val clause = arrayListOf(session.not(flag), session.not(equal))
                if (first !== separation.left) clause += session.not(numbersEqual(separation.left, first))
                if (second !== separation.right) clause += session.not(numbersEqual(separation.right, second))
                session.assertRootClause(clause)
            }
        }
        return changed
    }

    // States that a value is above those inside it, for the nodes that can lie on a cycle. Its number says so when
    // only one constructor holds values of its own sort, and a height of its own does for any other sort.
    fun stateHeights() {
        val edges = cyclicEdges()
        if (edges.isEmpty()) return
        val ranked = edges.flatMapTo(LinkedHashSet()) { listOf(it.first, it.third) }
            .filter { !it.layout.growsWithNumber }
        for (node in ranked) {
            node.fields[HEIGHT] = session.declareBoundedIntConst(
                lower = BIG_ZERO, upper = bigIntOf(ranked.size - 1L),
            )
        }
        if (ranked.isNotEmpty()) stateAgreements()
        for ((node, position, held) in edges) {
            if (session.isRootUnsat()) return
            val (lower, upper) = if (node.layout.growsWithNumber) {
                session.datatypeNumber(held) to session.datatypeNumber(node)
            } else {
                held.fields.getValue(HEIGHT) to node.fields.getValue(HEIGHT)
            }
            if (node.constructor >= 0) {
                session.assertPermanentLinearRelation(lower, LinearOp.LE, upper, strict = true)
            } else {
                val isOther = session.not(session.datatypeTester(node, position.constructor))
                session.assertRootClause(listOf(isOther, session.lt(lower, upper)))
            }
        }
    }

    // The nodes with a field that can lead back to their sort and the node that stands for it, without those that no
    // cycle through fields and connected nodes can pass.
    private fun cyclicEdges(): List<Triple<SmtDatatypeNode, SmtDatatypePosition, SmtDatatypeNode>> {
        var edges = ArrayList<Triple<SmtDatatypeNode, SmtDatatypePosition, SmtDatatypeNode>>()
        for (node in datatypes.nodes) {
            if (node.resolved() !== node) continue
            for ((position, field) in node.fields) {
                step()
                val held = datatypes.nodeOrNull(field)?.resolved() ?: continue
                if (held.layout.sort in node.layout.returning && canBe(node, position.constructor)) {
                    edges.add(Triple(node, position, held))
                }
            }
        }
        fun placeOf(node: SmtDatatypeNode): Any = components[node]?.root() ?: node
        while (true) {
            val holding = edges.mapTo(HashSet()) { placeOf(it.first) }
            val held = edges.mapTo(HashSet()) { placeOf(it.third) }
            val kept = edges.filterTo(ArrayList()) { edge ->
                step()
                placeOf(edge.first) in held && placeOf(edge.third) in holding
            }
            if (kept.size == edges.size) return edges
            edges = kept
        }
    }

    // Lays out the bands and bounds every number by those of the constructors it can stand for.
    fun stateNumbers() {
        val counted = datatypes.nodes.filter { it.resolved() === it && it.number != null }.groupBy { it.layout }
        val numbers = HashMap<Pair<SmtDatatypeLayout, Int>, LongRange>()
        for ((layout, nodes) in counted) {
            var next = 0L
            for (constructor in layout.constructors.indices) {
                if (layout.numberOf(constructor) >= 0) numbers[layout to constructor] = next..next++
            }
            for ((band, constructor) in layout.bands.withIndex()) {
                layout.starts[band] = next
                next += nodes.count { canBe(it, constructor) }
                numbers[layout to constructor] = layout.starts[band] until next
            }
            for (node in nodes) node.component = components[node]?.root()?.nodes?.first() ?: node
        }
        for ((node, number) in datatypes.numbers) {
            step()
            val possible = possibleConstructors(node.resolved()).map { numbers.getValue(node.layout to it) }
            if (possible.isEmpty()) return refute()
            recorder.setBounds(columnOf(number), possible.minOf { it.first }, possible.maxOf { it.last })
        }
        for (threshold in datatypes.thresholds) {
            val columns = session.recordedForm(threshold.number).columns
            val start = BigFraction.of(threshold.layout.starts[threshold.band], 1L)
            val literal = session.boolLiteralOf(threshold.holds)
            recorder.row(literal, columns, listOf(BigFraction.ONE), LinearOp.GE, start)
        }
        for (node in datatypes.nodes) node.resolved()
    }

    private fun columnOf(number: SmtTerm): Int = Term.intVar(session.recordedForm(number).columns.single())

    private fun refute() = session.assertRootClause(emptyList())

    private fun step() = control.polynomialSourceCheckpoint(1)

    private companion object {
        // The height of a node is held like a field, as equal nodes agree in it.
        val HEIGHT = SmtDatatypePosition(-1, -1)
    }
}

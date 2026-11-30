package com.eignex.klause.propagation.difference

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.arithmetic.difference.DifferenceLongHeap
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.subExactOrNull

private const val UNREACHABLE = Long.MAX_VALUE

internal class DiffnCutoffProof(
    private val model: DiffnCutoffModel,
    private val sourceRows: List<DifferenceEdge>,
) {
    private class Limit(val column: Int, val lower: Boolean, val value: Long)

    private class Edge(val from: Int, val to: Int, val weight: Long, val guard: Int, val limit: Limit?)

    private class Direction(val from: Int, val to: Int, val weight: Long)

    class Search {
        var reason: IntArray? = null
        private lateinit var steps: Iterator<Int>
        private var pendingWork = 0

        fun start(steps: Iterator<Int>) {
            this.steps = steps
        }

        fun advance(state: PropagationState): IntArray? {
            while (pendingWork > 0 || steps.hasNext()) {
                if (pendingWork == 0) pendingWork = steps.next()
                while (pendingWork > 0) {
                    state.checkFiniteWork()
                    pendingWork--
                }
            }
            return reason
        }
    }

    val columns: IntArray = IntHashSet().apply {
        add(DifferenceFragment.ZERO)
        for (column in model.endpoints) add(column)
        for (row in sourceRows) {
            add(row.source)
            add(row.target)
        }
    }.toIntArray().also { it.sort() }

    val watched = model.columns
    val definitions = model.definitions
    val objectives: Set<Int> get() = model.scores.keys

    private fun vertex(column: Int): Int = columns.binarySearchInt(column)

    fun start(state: PropagationState, objective: Int, cutoff: Long, guards: IntArray): Search {
        val search = Search()
        search.start(sequence {
            val table = buildTable(state, guards) ?: return@sequence
            val recipes = model.scores[objective].orEmpty()
            val material = Reason(state, table, Limit(objective, false, cutoff))
            val base = rejectedScore(state, table, recipes, cutoff, order = null)
            if (base != null) {
                if (material.score(base, null)) search.reason = material.literals()
                return@sequence
            }
            for (pair in model.pairs()) {
                yield(1)
                if (!applicable(state, pair)) continue
                val orders = pair.orders.map { Direction(vertex(it.from), vertex(it.to), it.weight) }
                val refutations = refute(state, table, recipes, cutoff, orders) ?: continue
                if (material.pair(pair, orders, refutations)) search.reason = material.literals()
                return@sequence
            }
        }.iterator())
        return search
    }

    private fun applicable(state: PropagationState, pair: DiffnCutoffPair): Boolean =
        pair.nonnegative.all { state.intDomains[it].min >= 0L } &&
            pair.positive.all { state.intDomains[it].min >= 1L }

    private suspend fun SequenceScope<Int>.buildTable(
        state: PropagationState,
        guards: IntArray,
    ): Table? {
        val table = Table(columns.size)
        for ((index, row) in sourceRows.withIndex()) {
            yield(1)
            if (row.domainBound) continue
            val guard = guards[index]
            if (guard != DifferenceEdge.ALWAYS && !state.litTrue(guard)) continue
            if (!table.add(Edge(vertex(row.source), vertex(row.target), row.bound, guard, null))) return null
        }
        val zero = vertex(DifferenceFragment.ZERO)
        for ((index, column) in columns.withIndex()) {
            yield(1)
            if (index == zero) continue
            val domain = state.intDomains[column]
            val lower = subExactOrNull(0L, domain.min) ?: return null
            if (!table.add(Edge(zero, index, domain.max, DifferenceEdge.ALWAYS, Limit(column, false, domain.max))) ||
                !table.add(Edge(index, zero, lower, DifferenceEdge.ALWAYS, Limit(column, true, domain.min)))) return null
        }
        for ((column, spans) in model.spans) {
            val domain = state.intDomains[column]
            for (span in spans) {
                yield(1)
                val upper = subExactOrNull(domain.max, span.offset) ?: return null
                val lower = subExactOrNull(span.offset, domain.min) ?: return null
                val start = vertex(span.start)
                val finish = vertex(span.finish)
                if (!table.add(Edge(start, finish, upper, DifferenceEdge.ALWAYS, Limit(column, false, domain.max))) ||
                    !table.add(Edge(finish, start, lower, DifferenceEdge.ALWAYS, Limit(column, true, domain.min)))) return null
            }
        }
        return if (with(table) { prepare() }) table else null
    }

    private suspend fun SequenceScope<Int>.refute(
        state: PropagationState,
        table: Table,
        recipes: List<DiffnCutoffScore>,
        cutoff: Long,
        orders: List<Direction>,
    ): List<ScoreSupport?>? {
        val result = ArrayList<ScoreSupport?>(orders.size)
        for (order in orders) {
            yield(1)
            if (!table.fits(order.weight)) return null
            with(table) { measure(order.to) }
            if (table.negative(order)) {
                result.add(null)
                continue
            }
            val floor = rejectedScore(state, table, recipes, cutoff, order) ?: return null
            result.add(floor)
        }
        return result
    }

    private class Support(val value: DiffnCutoffValue, val minimum: Long, val difference: Boolean)

    private class ScoreSupport(val selected: List<Support>)

    private suspend fun SequenceScope<Int>.rejectedScore(
        state: PropagationState,
        table: Table,
        recipes: List<DiffnCutoffScore>,
        cutoff: Long,
        order: Direction?,
    ): ScoreSupport? {
        for (recipe in recipes) {
            val floor = evaluateScore(state, table, recipe, order) ?: continue
            if (floor <= cutoff) continue
            val support = ArrayList<Support>(recipe.terms.size)
            val certified = evaluateScore(state, table, recipe, order) { value, minimum, difference ->
                support.add(Support(value, minimum, difference))
            }
            if (certified != null && certified > cutoff) return ScoreSupport(support)
        }
        return null
    }

    private suspend fun SequenceScope<Int>.evaluateScore(
        state: PropagationState,
        table: Table,
        recipe: DiffnCutoffScore,
        order: Direction?,
        record: ((DiffnCutoffValue, Long, Boolean) -> Unit)? = null,
    ): Long? {
        var floor = recipe.constant
        for (term in recipe.terms) {
            var best: DiffnCutoffValue? = null
            var minimum = Long.MIN_VALUE
            var difference = false
            for (argument in term.arguments) {
                yield(1)
                val column = argument.column
                if (column >= 0) {
                    val lower = state.intDomains[column].min
                    if (best == null || lower > minimum) {
                        minimum = lower
                        best = argument
                        difference = false
                    }
                }
                val span = argument.span ?: continue
                val end = vertex(span.finish)
                with(table) { measure(end) }
                val path = table.distance(end, vertex(span.start), order)
                if (path == UNREACHABLE) continue
                val bound = subExactOrNull(span.offset, path) ?: continue
                if (best == null || bound > minimum) {
                    minimum = bound
                    best = argument
                    difference = true
                }
            }
            val chosen = best ?: return null
            val product = mulExactOrNull(minimum, term.coefficient) ?: return null
            floor = addExactOrNull(floor, product) ?: return null
            record?.invoke(chosen, minimum, difference)
        }
        return floor
    }

    private inner class Reason(private val state: PropagationState, private val table: Table, cutoff: Limit) {
        private val limits = LinkedHashSet<LimitKey>()
        private val guards = IntHashSet()

        init { include(cutoff) }

        private fun include(limit: Limit) {
            limits.add(LimitKey(limit.column, limit.lower, limit.value))
        }

        private fun include(index: Int) {
            val edge = table.edges[index]
            if (edge.guard != DifferenceEdge.ALWAYS) guards.add(Lit.negate(edge.guard))
            edge.limit?.let(::include)
        }

        fun score(score: ScoreSupport, order: Direction?): Boolean {
            for (support in score.selected) {
                val value = support.value
                if (!support.difference) {
                    include(Limit(value.column, true, support.minimum))
                    continue
                }
                val span = checkNotNull(value.span)
                val from = vertex(span.finish)
                val to = vertex(span.start)
                if (order != null && table.via(from, to, order) < table.distance(from, to)) {
                    if (!table.path(from, order.from, ::include) || !table.path(order.to, to, ::include)) return false
                } else if (!table.path(from, to, ::include)) return false
            }
            return true
        }

        fun pair(pair: DiffnCutoffPair, orders: List<Direction>, refutations: List<ScoreSupport?>): Boolean {
            for (column in pair.nonnegative) include(Limit(column, true, 0L))
            for (column in pair.positive) include(Limit(column, true, 1L))
            for ((index, order) in orders.withIndex()) {
                val proof = refutations[index]
                if (proof == null) {
                    if (!table.path(order.to, order.from, ::include)) return false
                } else if (!score(proof, order)) return false
            }
            return true
        }

        fun literals(): IntArray {
            val trail = state.undoTop
            val level = state.currentLevel
            for (limit in limits) {
                val literal = state.boundLiteral(limit.column, limit.lower, limit.value, trail, level)
                if (literal != Lit.NONE) guards.add(literal)
            }
            return guards.toIntArray()
        }
    }

    private data class LimitKey(val column: Int, val lower: Boolean, val value: Long)

    private class Table(private val n: Int) {
        private class Row(val distances: LongArray, val predecessor: IntArray)

        val edges = ArrayList<Edge>()
        private val adjacency = arrayOfNulls<IntArrayList>(n)
        private val potential = LongArray(n)
        private val rows = arrayOfNulls<Row>(n)
        private val room = Long.MAX_VALUE / (8L * n)
        private val heap = DifferenceLongHeap(n)
        private var heapWork = 0
        private val meter = ExecutionControl(accounting = WorkMeter { heapWork += it.toInt() })

        fun fits(weight: Long): Boolean = weight >= -room && weight <= room

        fun add(edge: Edge): Boolean {
            if (!fits(edge.weight)) return false
            val outgoing = adjacency[edge.from] ?: IntArrayList().also { adjacency[edge.from] = it }
            outgoing.add(edges.size)
            edges.add(edge)
            return true
        }

        // The auxiliary graph is built from zero at each new search. Its reduced weights never inherit
        // historical potentials from the separately updated native difference system.
        suspend fun SequenceScope<Int>.prepare(): Boolean {
            repeat(n) {
                var changed = false
                for (edge in edges) {
                    yield(1)
                    val next = addExactOrNull(potential[edge.from], edge.weight) ?: return false
                    if (next >= potential[edge.to]) continue
                    potential[edge.to] = next
                    changed = true
                }
                if (!changed) return true
            }
            return false
        }

        suspend fun SequenceScope<Int>.measure(source: Int) {
            if (rows[source] != null) return
            val distances = LongArray(n) { UNREACHABLE }
            val predecessor = IntArray(n) { -1 }
            val settled = BooleanArray(n)
            distances[source] = 0L
            heap.push(source, 0L)
            while (!heap.isEmpty()) {
                heapWork = 0
                val from = heap.pop(meter)
                yield(1 + heapWork)
                settled[from] = true
                val outgoing = adjacency[from] ?: continue
                for (i in 0 until outgoing.size) {
                    yield(1)
                    val id = outgoing[i]
                    val edge = edges[id]
                    val to = edge.to
                    if (settled[to]) continue
                    val reduced = potential[from] + edge.weight - potential[to]
                    val next = distances[from] + reduced
                    if (next >= distances[to]) continue
                    distances[to] = next
                    predecessor[to] = id
                    heapWork = 0
                    heap.push(to, next, meter)
                    if (heapWork > 0) yield(heapWork)
                }
            }
            for (to in distances.indices) {
                yield(1)
                if (distances[to] != UNREACHABLE) distances[to] += potential[to] - potential[source]
            }
            rows[source] = Row(distances, predecessor)
        }

        fun distance(from: Int, to: Int): Long = checkNotNull(rows[from]).distances[to]

        fun distance(from: Int, to: Int, order: Direction?): Long =
            if (order == null) distance(from, to) else minOf(distance(from, to), via(from, to, order))

        fun via(from: Int, to: Int, order: Direction): Long {
            val left = distance(from, order.from)
            val right = distance(order.to, to)
            return if (left == UNREACHABLE || right == UNREACHABLE) UNREACHABLE else left + order.weight + right
        }

        fun negative(order: Direction): Boolean {
            val reverse = distance(order.to, order.from)
            return reverse != UNREACHABLE && reverse + order.weight < 0L
        }

        fun path(from: Int, to: Int, use: (Int) -> Unit): Boolean {
            val row = checkNotNull(rows[from])
            var at = to
            var cost = 0L
            var steps = 0
            while (at != from && steps < n) {
                val index = row.predecessor[at]
                if (index < 0) return false
                val edge = edges[index]
                if (edge.to != at) return false
                use(index)
                cost += edge.weight
                at = edge.from
                steps++
            }
            return at == from && cost == row.distances[to]
        }
    }
}

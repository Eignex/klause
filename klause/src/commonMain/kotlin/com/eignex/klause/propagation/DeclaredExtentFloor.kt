package com.eignex.klause.propagation

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.arithmetic.difference.DifferenceGraph
import com.eignex.klause.arithmetic.difference.DifferencePathCompletion
import com.eignex.klause.arithmetic.difference.DifferencePathEdges
import com.eignex.klause.arithmetic.difference.DifferencePathScratch
import com.eignex.klause.arithmetic.difference.Potentials
import com.eignex.klause.arithmetic.difference.differenceShortestPathPreparation
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.difference.DifferenceExtentLink
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.subExactOrNull

internal class DeclaredExtentFloor(val variable: Int, val lower: Long, val premises: IntArray)

internal class DeclaredExtentFloorPreparation(
    private val problem: Problem,
    private val system: DifferenceSystem,
    private val extents: List<DifferenceExtentLink>,
) {
    private class Term(val minimum: Long, val extents: List<DifferenceExtentLink>, val premises: Set<Int>)

    private class Form(val source: DisjunctiveExtentSource, val score: Int, val scale: Long, val baseline: Long)

    private val proved = LinkedHashMap<Int, DeclaredExtentFloor>()
    private val maxima = HashMap<Int, MutableList<IndexedValue<ArrayMinMax>>>()
    private val clauses = ArrayList<IndexedValue<Clause>>()
    private val extentsByDimension = HashMap<Int, MutableList<DifferenceExtentLink>>()
    private val terms = HashMap<Int, Term>()

    fun bounds(): List<DeclaredExtentFloor> = proved.values.toList()

    fun prepare(sources: Sequence<DisjunctiveExtentSource>): Sequence<Unit> = sequence {
        val forms = ArrayList<DisjunctiveExtentSource>()
        for (source in sources) {
            if (acceptSource(source)) forms.add(source)
        }
        if (forms.isEmpty()) return@sequence
        val guardLiterals = IntHashSet()
        for ((index, edge) in system.edges.withIndex()) {
            if (edge.guard != DifferenceEdge.ALWAYS) guardLiterals.add(edge.guard)
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (guardLiterals.size == 0) return@sequence
        var visited = 0
        for ((id, factor) in problem.factors.withIndex()) {
            when (factor) {
                is ArrayMinMax -> if (factor.max) {
                    maxima.getOrPut(factor.result) { ArrayList() }.add(IndexedValue(id, factor))
                }
                is Clause -> {
                    var linked = factor.literals.isNotEmpty()
                    for (literal in factor.literals) {
                        if (literal !in guardLiterals) linked = false
                        if (++visited % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
                    }
                    if (linked) clauses.add(IndexedValue(id, factor))
                }
            }
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (clauses.isEmpty()) return@sequence
        for ((index, link) in extents.withIndex()) {
            extentsByDimension.getOrPut(link.dimension) { ArrayList() }.add(link)
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        val paths = DeclaredExtentPaths(system, extents)
        yieldAll(paths.prepareGraph())
        if (!paths.ready) return@sequence
        yieldAll(paths.prepareDirectDistances())
        val clauseLiterals = HashSet<Int>()
        for ((_, clause) in clauses) for (literal in clause.literals) {
            clauseLiterals.add(literal)
            yield(Unit)
        }
        val byGuard = HashMap<Int, MutableList<DifferenceEdge>>()
        for ((index, edge) in system.edges.withIndex()) {
            if (edge.guard in clauseLiterals) byGuard.getOrPut(edge.guard) { ArrayList() }.add(edge)
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        val prepared = ArrayList<Form>()
        for (source in forms) {
            prepareForm(source, paths)?.let { prepared.add(it) }
        }
        if (prepared.isEmpty()) return@sequence
        for ((id, clause) in clauses) yieldAll(evaluateClause(id, clause, paths, prepared, byGuard))
    }

    private suspend fun SequenceScope<Unit>.acceptSource(source: DisjunctiveExtentSource): Boolean {
        var negative = 0
        var positive = false
        for (position in source.variables.indices) {
            val coefficient = source.coefficient(position)
            if (coefficient == Long.MIN_VALUE) return false
            if (coefficient < 0L) {
                if (++negative > 1 || problem.intDomainOrNull(source.variables[position]) == null) return false
            }
            if (coefficient > 0L) {
                if (problem.intDomainOrNull(source.variables[position]) == null) return false
                positive = true
            }
            if ((position + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        return negative == 1 && positive
    }

    private suspend fun SequenceScope<Unit>.prepareForm(
        source: DisjunctiveExtentSource,
        paths: DeclaredExtentPaths,
    ): Form? {
        var score = -1
        var scale = 0L
        var hasExtents = false
        for ((position, variable) in source.variables.withIndex()) {
            val coefficient = source.coefficient(position)
            if (coefficient < 0L) {
                score = variable
                scale = -coefficient
            } else if (coefficient > 0L) {
                val term = terms[variable] ?: makeTerm(variable).also { terms[variable] = it }
                hasExtents = hasExtents || term.extents.isNotEmpty()
            }
            yield(Unit)
        }
        if (!hasExtents) return null
        val baseline = estimate(source, paths, null) ?: return null
        return Form(source, score, scale, baseline)
    }

    private fun evaluateClause(
        id: Int,
        clause: Clause,
        paths: DeclaredExtentPaths,
        forms: List<Form>,
        byGuard: Map<Int, List<DifferenceEdge>>,
    ): Sequence<Unit> = sequence {
        val guaranteed = LongArray(forms.size) { Long.MAX_VALUE }
        val conditional = LongArray(forms.size)
        for (literal in clause.literals) {
            for ((index, form) in forms.withIndex()) {
                conditional[index] = form.baseline
                if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            }
            for (edge in byGuard[literal].orEmpty()) {
                yieldAll(paths.conditionOn(edge))
                for ((index, form) in forms.withIndex()) {
                    if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
                    val bound = estimate(form.source, paths, edge) ?: continue
                    conditional[index] = maxOf(conditional[index], bound)
                }
                yield(Unit)
            }
            for (index in guaranteed.indices) {
                guaranteed[index] = minOf(guaranteed[index], conditional[index])
                if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            }
        }
        for ((index, form) in forms.withIndex()) {
            yieldAll(prove(form, guaranteed[index], id))
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
    }

    private fun prove(form: Form, guaranteed: Long, clause: Int): Sequence<Unit> = sequence {
        val difference = subExactOrNull(guaranteed, form.source.bound) ?: return@sequence
        val quotient = difference / form.scale
        val lower = if (difference % form.scale > 0L) quotient + 1L else quotient
        val prior = proved[form.score]?.lower ?: checkNotNull(problem.intDomainOrNull(form.score)).min
        if (lower <= prior) return@sequence
        val premises = LinkedHashSet<Int>()
        premises.add(form.source.factor)
        premises.add(clause)
        for (premise in form.source.premises) {
            premises.add(premise)
            yield(Unit)
        }
        for ((position, variable) in form.source.variables.withIndex()) {
            if (form.source.coefficient(position) > 0L) {
                for (premise in terms.getValue(variable).premises) {
                    premises.add(premise)
                    yield(Unit)
                }
            }
            if ((position + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        proved[form.score] = DeclaredExtentFloor(form.score, lower, premises.toIntArray())
    }

    private suspend fun SequenceScope<Unit>.makeTerm(variable: Int): Term {
        val links = ArrayList<DifferenceExtentLink>()
        val premises = LinkedHashSet<Int>()
        yieldAll(collectExtents(variable, links, premises))
        return Term(checkNotNull(problem.intDomainOrNull(variable)).min, links, premises)
    }

    private fun collectExtents(
        variable: Int,
        output: MutableList<DifferenceExtentLink>,
        premises: MutableSet<Int>,
    ): Sequence<Unit> = sequence {
        val pending = ArrayDeque<Int>()
        val seen = HashSet<Int>()
        pending.addLast(variable)
        var pops = 0
        while (pending.isNotEmpty()) {
            val next = pending.removeFirst()
            if (++pops % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            if (!seen.add(next)) continue
            for (link in extentsByDimension[next].orEmpty()) {
                output.add(link)
                premises.add(link.definingFactor)
                if (link.offsetFactor >= 0) premises.add(link.offsetFactor)
                yield(Unit)
            }
            for ((id, max) in maxima[next].orEmpty()) {
                premises.add(id)
                for (source in max.xs) {
                    pending.addLast(source)
                    yield(Unit)
                }
            }
        }
    }

    private suspend fun SequenceScope<Unit>.estimate(
        source: DisjunctiveExtentSource,
        paths: DeclaredExtentPaths,
        edge: DifferenceEdge?,
    ): Long? {
        var sum = 0L
        var visits = 0
        for ((position, variable) in source.variables.withIndex()) {
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            val coefficient = source.coefficient(position)
            if (coefficient <= 0L) continue
            val term = terms.getValue(variable)
            var minimum = term.minimum
            for (extent in term.extents) {
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
                val distance = paths.extentDistance(extent, edge) ?: continue
                val implied = subExactOrNull(extent.offset, distance) ?: continue
                minimum = maxOf(minimum, implied)
            }
            val contribution = mulExactOrNull(coefficient, minimum) ?: return null
            sum = addExactOrNull(sum, contribution) ?: return null
        }
        return sum
    }
}

private class DeclaredExtentPaths(
    private val system: DifferenceSystem,
    private val extents: List<DifferenceExtentLink>,
) {
    private val nodes = MutableIntIntMap()
    private var vertices = 1
    private lateinit var origins: IntArray
    private lateinit var finishes: IntArray
    private val baseline = HashMap<DifferenceExtentLink, Long>()
    private lateinit var forward: DifferencePathScratch
    private lateinit var reverse: DifferencePathScratch
    private lateinit var forwardEdges: DifferencePathEdges
    private lateinit var reverseEdges: DifferencePathEdges
    private var potential: LongArray? = null
    private var measuredFrom = -1
    private var measuredTo = -1
    val ready get() = potential != null

    private fun vertex(column: Int): Int =
        if (column == DifferenceFragment.ZERO) 0 else nodes.getOrDefault(column, -1).also { check(it >= 0) }

    private fun register(column: Int) {
        if (column != DifferenceFragment.ZERO && !nodes.containsKey(column)) nodes.put(column, vertices++)
    }

    fun prepareGraph(): Sequence<Unit> = sequence {
        val unconditional = ArrayList<DifferenceEdge>()
        for ((index, edge) in system.edges.withIndex()) {
            register(edge.source)
            register(edge.target)
            if (edge.guard == DifferenceEdge.ALWAYS && index !in system.indexGuards) unconditional.add(edge)
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        val originNodes = IntHashSet()
        val finishNodes = IntHashSet()
        for ((index, extent) in extents.withIndex()) {
            register(extent.origin)
            register(extent.finish)
            originNodes.add(vertex(extent.origin))
            finishNodes.add(vertex(extent.finish))
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        origins = originNodes.toIntArray()
        finishes = finishNodes.toIntArray()
        forward = DifferencePathScratch(vertices)
        reverse = DifferencePathScratch(vertices)
        val graph = DifferenceGraph(vertices)
        val from = IntArray(unconditional.size)
        val to = IntArray(unconditional.size)
        val weight = LongArray(unconditional.size)
        val forwardStart = IntArray(vertices + 1)
        val reverseStart = IntArray(vertices + 1)
        for ((id, edge) in unconditional.withIndex()) {
            val tail = vertex(edge.source)
            val head = vertex(edge.target)
            from[id] = tail
            to[id] = head
            weight[id] = edge.bound
            forwardStart[tail + 1]++
            reverseStart[head + 1]++
            graph.addEdge(tail, head, edge.bound)
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        for (result in graph.potentialPreparation(PROPAGATION_PREPARATION_BATCH_SIZE)) {
            when (result) {
                null -> yield(Unit)
                is Potentials.Found -> potential = result.values
                else -> return@sequence
            }
        }
        for (node in 1..vertices) {
            forwardStart[node] += forwardStart[node - 1]
            reverseStart[node] += reverseStart[node - 1]
            if (node % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        val forwardFill = forwardStart.copyOf()
        val reverseFill = reverseStart.copyOf()
        val forwardOrder = IntArray(unconditional.size)
        val reverseOrder = IntArray(unconditional.size)
        for (id in from.indices) {
            forwardOrder[forwardFill[from[id]]++] = id
            reverseOrder[reverseFill[to[id]]++] = id
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        forwardEdges = DifferencePathEdges(from, to, weight, forwardStart, forwardOrder)
        reverseEdges = DifferencePathEdges(to, from, weight, reverseStart, reverseOrder)
    }

    fun prepareDirectDistances(): Sequence<Unit> = sequence {
        val byFinish = LinkedHashMap<Int, MutableList<DifferenceExtentLink>>()
        for ((index, extent) in extents.withIndex()) {
            byFinish.getOrPut(extent.finish) { ArrayList() }.add(extent)
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        for ((finish, links) in byFinish) {
            val from = vertex(finish)
            val targets = IntArray(links.size)
            for ((index, link) in links.withIndex()) {
                targets[index] = vertex(link.origin)
                if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            }
            yieldAll(measure(forwardEdges, from, targets, forward, false))
            for (link in links) {
                val to = vertex(link.origin)
                baseline[link] = rawDistance(forward, to, from, to)
                yield(Unit)
            }
        }
    }

    fun conditionOn(choice: DifferenceEdge): Sequence<Unit> = sequence {
        val from = vertex(choice.target)
        if (from != measuredFrom) {
            yieldAll(measure(forwardEdges, from, origins, forward, false))
            measuredFrom = from
        }
        val to = vertex(choice.source)
        if (to != measuredTo) {
            yieldAll(measure(reverseEdges, to, finishes, reverse, true))
            measuredTo = to
        }
    }

    private fun measure(
        edges: DifferencePathEdges,
        origin: Int,
        targets: IntArray,
        scratch: DifferencePathScratch,
        reversed: Boolean,
    ): Sequence<Unit> = differenceShortestPathPreparation(
        edges, checkNotNull(potential), origin, targets, scratch, reversed, PROPAGATION_PREPARATION_BATCH_SIZE,
    )

    private fun rawDistance(scratch: DifferencePathScratch, node: Int, from: Int, to: Int): Long {
        if (scratch.completion != DifferencePathCompletion.Completed || !scratch.settled(node)) return NONE
        val values = checkNotNull(potential)
        val first = subExactOrNull(scratch.distance[node], values[from]) ?: return NONE
        return addExactOrNull(first, values[to]) ?: NONE
    }

    fun extentDistance(extent: DifferenceExtentLink, choice: DifferenceEdge?): Long? {
        val direct = baseline[extent] ?: NONE
        if (choice == null) return direct.takeIf { it != NONE }
        val finish = vertex(extent.finish)
        val origin = vertex(extent.origin)
        val before = rawDistance(reverse, finish, finish, measuredTo)
        val after = rawDistance(forward, origin, measuredFrom, origin)
        if (before == NONE || after == NONE) return direct.takeIf { it != NONE }
        val through = addExactOrNull(before, choice.bound)?.let { addExactOrNull(it, after) } ?: NONE
        return minOf(direct, through).takeIf { it != NONE }
    }

    private companion object {
        const val NONE = Long.MAX_VALUE
    }
}

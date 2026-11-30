package com.eignex.klause.propagation.difference

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.DiffnEndBounds
import com.eignex.klause.propagation.DiffnEnds
import com.eignex.klause.propagation.PROPAGATION_PREPARATION_BATCH_SIZE
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.subExactOrNull

internal data class DiffnCutoffSpan(
    val start: Int,
    val finish: Int,
    val offset: Long,
    val factor: Int,
    val offsetFactor: Int = -1,
)

internal class DiffnCutoffValue(val column: Int, val span: DiffnCutoffSpan? = null)

internal class DiffnCutoffTerm(val coefficient: Long, val arguments: List<DiffnCutoffValue>)

internal class DiffnCutoffScore(
    val column: Int,
    val constant: Long,
    val terms: List<DiffnCutoffTerm>,
    val definitions: IntArray,
)

internal class DiffnCutoffOrder(val from: Int, val to: Int, val weight: Long)

internal class DiffnCutoffAxis(
    val start: Int,
    val finish: Int,
    val offset: Long,
    val dimension: Int,
    val definitions: IntArray,
)

internal class DiffnCutoffBox(val x: DiffnCutoffAxis, val y: DiffnCutoffAxis)

internal class DiffnCutoffGroup(val factor: Int, val boxes: List<DiffnCutoffBox>, val nonStrict: Boolean)

internal class DiffnCutoffPair(
    val orders: List<DiffnCutoffOrder>,
    val nonnegative: IntArray,
    val positive: IntArray,
)

internal class DiffnCutoffModel(
    val scores: Map<Int, List<DiffnCutoffScore>>,
    val groups: List<DiffnCutoffGroup>,
    val spans: Map<Int, List<DiffnCutoffSpan>>,
) {
    val definitions = IntHashSet().apply {
        for (recipes in scores.values) for (score in recipes) {
            for (factor in score.definitions) add(factor)
            for (term in score.terms) for (argument in term.arguments) {
                argument.span?.let { add(it.factor) }
            }
        }
        for (group in groups) {
            add(group.factor)
            for (box in group.boxes) {
                for (factor in box.x.definitions) add(factor)
                for (factor in box.y.definitions) add(factor)
            }
        }
        for (aliases in spans.values) for (span in aliases) {
            add(span.factor)
            if (span.offsetFactor >= 0) add(span.offsetFactor)
        }
    }.toIntArray()

    val columns = IntHashSet().apply {
        for (column in scores.keys) add(column)
        for (recipes in scores.values) for (score in recipes) for (term in score.terms) {
            for (argument in term.arguments) {
                if (argument.column >= 0) add(argument.column)
                argument.span?.let { add(it.start); add(it.finish) }
            }
        }
        for (group in groups) for (box in group.boxes) {
            add(box.x.dimension)
            add(box.y.dimension)
            add(box.x.start)
            add(box.x.finish)
            add(box.y.start)
            add(box.y.finish)
        }
        for ((column, aliases) in spans) {
            add(column)
            for (span in aliases) { add(span.start); add(span.finish) }
        }
    }.toIntArray()

    val endpoints = IntHashSet().apply {
        for (recipes in scores.values) for (score in recipes) for (term in score.terms) {
            for (argument in term.arguments) argument.span?.let { add(it.start); add(it.finish) }
        }
        for (group in groups) for (box in group.boxes) {
            add(box.x.start)
            add(box.x.finish)
            add(box.y.start)
            add(box.y.finish)
        }
        for (aliases in spans.values) for (span in aliases) { add(span.start); add(span.finish) }
    }.toIntArray()

    fun pairs() = sequence {
        for (group in groups) for ((i, a) in group.boxes.withIndex()) {
            for (j in i + 1 until group.boxes.size) {
                val b = group.boxes[j]
                val dimensions = intArrayOf(a.x.dimension, a.y.dimension, b.x.dimension, b.y.dimension)
                yield(DiffnCutoffPair(
                    listOf(
                        DiffnCutoffOrder(b.x.start, a.x.finish, -a.x.offset),
                        DiffnCutoffOrder(a.x.start, b.x.finish, -b.x.offset),
                        DiffnCutoffOrder(b.y.start, a.y.finish, -a.y.offset),
                        DiffnCutoffOrder(a.y.start, b.y.finish, -b.y.offset),
                    ),
                    if (group.nonStrict) intArrayOf() else dimensions,
                    if (group.nonStrict) dimensions else intArrayOf(),
                ))
            }
        }
    }
}

internal class DiffnCutoffPreparation {
    private class Equation(val factor: Int, val row: Linear)

    private class Enclosure(val first: Int, val second: Int, val absolute: Int, val definitions: IntArray)

    var model: DiffnCutoffModel? = null
        private set

    fun prepare(problem: Problem, rectangles: List<IndexedValue<Diffn>>, ends: (Diffn) -> DiffnEnds?): Sequence<Unit> = sequence {
        if (rectangles.isEmpty()) return@sequence
        val maxima = LinkedHashMap<Int, IndexedValue<ArrayMinMax>>()
        val absolutes = ArrayList<IndexedValue<Abs>>()
        val equations = ArrayList<Equation>()
        val spans = LinkedHashMap<Int, MutableList<DiffnCutoffSpan>>()
        for ((id, factor) in problem.factors.withIndex()) {
            when (factor) {
                is ArrayMinMax -> if (factor.max && factor.boolVars.isEmpty()) maxima.putIfAbsent(factor.result, IndexedValue(id, factor))
                is Abs -> absolutes.add(IndexedValue(id, factor))
                is Linear -> if (factor.op == LinearOp.EQ && factor.integerConstants != null && factor.boolVars.isEmpty()) {
                    equations.add(Equation(id, factor))
                    collectSpans(id, factor, spans)
                }
            }
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (maxima.isEmpty()) return@sequence
        val enclosures = absolutedMaxima(maxima, absolutes, spans)
        val maximaSpans = maxima.values.flatMap { it.value.xs.toList() }.flatMap { spans[it].orEmpty() }
        val scores = LinkedHashMap<Int, MutableList<DiffnCutoffScore>>()
        val used = IntHashSet()
        var visits = 0
        for (equation in equations) {
            val row = equation.row
            if (row.vars.any { it in maxima }) for (index in row.vars.indices) {
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
                val score = recognize(equation, index, maxima, enclosures, spans, maximaSpans) ?: continue
                for (term in score.terms) for (value in term.arguments) {
                    if (value.column >= 0) used.add(value.column)
                }
                scores.getOrPut(score.column) { ArrayList() }.add(score)
            }
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (scores.isEmpty()) return@sequence
        val groups = ArrayList<DiffnCutoffGroup>()
        for ((factor, diffn) in rectangles) {
            val linked = ends(diffn) ?: continue
            val boxes = ArrayList<DiffnCutoffBox>()
            for (i in 0 until diffn.n) {
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
                val x = axis(diffn.xs[i], diffn.widthVars?.get(i), linked.x[i]) ?: continue
                val y = axis(diffn.ys[i], diffn.heightVars?.get(i), linked.y[i]) ?: continue
                boxes.add(DiffnCutoffBox(x, y))
                used.add(x.dimension)
                used.add(y.dimension)
                for (axis in listOf(x, y)) {
                    val span = DiffnCutoffSpan(axis.start, axis.finish, axis.offset, axis.definitions[0],
                        axis.definitions.getOrElse(1) { -1 })
                    val aliases = spans.getOrPut(axis.dimension) { ArrayList() }
                    if (span !in aliases) aliases.add(span)
                }
            }
            if (boxes.size >= 2) groups.add(DiffnCutoffGroup(factor, boxes, diffn.nonStrict))
        }
        if (groups.isEmpty()) return@sequence
        model = DiffnCutoffModel(scores, groups, spans.filterKeys { it in used })
    }

    private fun collectSpans(id: Int, row: Linear, out: MutableMap<Int, MutableList<DiffnCutoffSpan>>) {
        if (row.vars.size != 3) return
        val constants = checkNotNull(row.integerConstants)
        val signs = LongArray(3) { constants.coefficients.at(it) }
        if (signs.any { it != 1L && it != -1L }) return
        for (i in signs.indices) {
            val a = (i + 1) % 3
            val b = (i + 2) % 3
            if (signs[a] == signs[b]) continue
            val start = if (signs[a] == signs[i]) a else b
            val finish = if (start == a) b else a
            val offset = mulExactOrNull(signs[i], constants.bound) ?: continue
            out.getOrPut(row.vars[i]) { ArrayList() }.add(DiffnCutoffSpan(row.vars[start], row.vars[finish], offset, id))
        }
    }

    private fun absolutedMaxima(
        maxima: Map<Int, IndexedValue<ArrayMinMax>>,
        absolutes: List<IndexedValue<Abs>>,
        spans: Map<Int, List<DiffnCutoffSpan>>,
    ): List<Enclosure> = buildList {
        for ((id, absolute) in absolutes) for (difference in spans[absolute.operand].orEmpty()) {
            if (difference.offset != 0L || difference.start !in maxima || difference.finish !in maxima) continue
            if (absolute.result == difference.start || absolute.result == difference.finish) continue
            add(Enclosure(difference.start, difference.finish, absolute.result, intArrayOf(id, difference.factor)))
        }
    }

    private fun recognize(
        equation: Equation,
        at: Int,
        maxima: Map<Int, IndexedValue<ArrayMinMax>>,
        enclosures: List<Enclosure>,
        spans: Map<Int, List<DiffnCutoffSpan>>,
        maximaSpans: List<DiffnCutoffSpan>,
    ): DiffnCutoffScore? {
        val row = equation.row
        val column = row.vars[at]
        if (column in maxima) return null
        val constants = checkNotNull(row.integerConstants)
        val sign = constants.coefficients.at(at)
        if (sign != 1L && sign != -1L) return null
        val terms = LinkedHashMap<Int, Long>()
        for (i in row.vars.indices) {
            if (i == at) continue
            val value = mulExactOrNull(-sign, constants.coefficients.at(i)) ?: return null
            if (value != 0L) terms[row.vars[i]] = value
        }
        val weights = ArrayList<DiffnCutoffTerm>()
        val definitions = IntHashSet().apply { add(equation.factor) }
        for (enclosure in enclosures) {
            val k = terms[enclosure.absolute] ?: continue
            if (k <= 0 || terms[enclosure.first] != k || terms[enclosure.second] != k) continue
            val coefficient = addExactOrNull(k, k) ?: return null
            val first = maxima.getValue(enclosure.first)
            val second = maxima.getValue(enclosure.second)
            val arguments = maximumArguments(first, spans) + maximumArguments(second, spans)
            weights.add(DiffnCutoffTerm(coefficient, arguments))
            for (definition in enclosure.definitions) definitions.add(definition)
            definitions.add(first.index)
            definitions.add(second.index)
            terms.remove(enclosure.absolute)
            terms.remove(enclosure.first)
            terms.remove(enclosure.second)
        }
        for ((variable, value) in terms.toList()) {
            if (value <= 0L) continue
            val maximum = maxima[variable] ?: continue
            weights.add(DiffnCutoffTerm(value, maximumArguments(maximum, spans)))
            definitions.add(maximum.index)
            terms.remove(variable)
        }
        if (weights.isEmpty()) return null
        for ((variable, value) in terms.toList()) {
            if (value >= 0L) continue
            val coefficient = subExactOrNull(0L, value) ?: return null
            val distance = maximaSpans.firstOrNull { it.start == variable && (terms[it.finish] ?: 0L) >= coefficient }
                ?: return null
            weights.add(DiffnCutoffTerm(coefficient, listOf(DiffnCutoffValue(-1, distance.copy(offset = 0L)))))
            terms.remove(variable)
            val remaining = terms.getValue(distance.finish) - coefficient
            if (remaining == 0L) terms.remove(distance.finish) else terms[distance.finish] = remaining
        }
        for ((variable, value) in terms) if (value > 0L) {
            weights.add(DiffnCutoffTerm(value, valueArguments(variable, spans)))
        }
        if (weights.none { term -> term.arguments.any { it.span != null } }) return null
        val offset = mulExactOrNull(sign, constants.bound) ?: return null
        return DiffnCutoffScore(column, offset, weights, definitions.toIntArray())
    }

    private fun maximumArguments(
        maximum: IndexedValue<ArrayMinMax>,
        spans: Map<Int, List<DiffnCutoffSpan>>,
    ): List<DiffnCutoffValue> =
        listOf(DiffnCutoffValue(maximum.value.result)) + maximum.value.xs.flatMap { valueArguments(it, spans) }

    private fun valueArguments(variable: Int, spans: Map<Int, List<DiffnCutoffSpan>>): List<DiffnCutoffValue> =
        listOf(DiffnCutoffValue(variable)) + spans[variable].orEmpty().map { DiffnCutoffValue(-1, it) }

    private fun axis(start: Int, dimension: Int?, bounds: DiffnEndBounds?): DiffnCutoffAxis? {
        val linked = bounds?.linked ?: return null
        if (dimension == null) return null
        val offset = addExactOrNull(linked.cellOffset, 1L) ?: return null
        val definitions = if (linked.offsetFactor < 0) intArrayOf(linked.sumFactor) else intArrayOf(linked.sumFactor, linked.offsetFactor)
        return DiffnCutoffAxis(start, linked.variable, offset, dimension, definitions)
    }
}

package com.eignex.klause.localsearch.tour

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.toLongExact

internal fun recognizeAnchoredTour(
    problem: Problem,
    objectiveColumn: Int,
    stop: ExecutionControl,
): AnchoredTour? {
    val inverses = ArrayList<Inverse>()
    for (factor in problem.factors) {
        stop.charge(1)
        if (stop()) return null
        if (factor is Inverse) inverses += factor
    }
    if (inverses.size < 2) return null
    val relations = TourRelations(problem, stop)
    if (stop()) return null
    for (inverse in inverses) {
        for (links in inverse.orientations()) {
            stop.charge(1)
            if (stop()) return null
            val size = links.forward.size
            if (size < 3 || links.sourceOffset != links.targetOffset ||
                relations.fixed(links.forward.last()) != links.targetOffset.toLong() ||
                relations.fixed(links.reverse.first()) != links.sourceOffset.toLong() + size - 1
            ) continue
            val ranks = inverses.asSequence().filter { it !== inverse }.flatMap { it.orientations().asSequence() }
                .takeWhile { !stop() }
                .firstOrNull { relations.anchors(links, it) } ?: continue
            val times = relations.incomingTimes(links, objectiveColumn) ?: continue
            val timing = relations.timing(links, times) ?: continue
            return AnchoredTour(
                links.forward, links.reverse, ranks.forward, ranks.reverse, times,
                links.sourceOffset, ranks.targetOffset, timing,
            )
        }
    }
    return null
}

private data class InverseView(
    val forward: IntArray,
    val reverse: IntArray,
    val sourceOffset: Int,
    val targetOffset: Int,
)

private fun Inverse.orientations(): List<InverseView> = listOf(
    InverseView(f, g, fOffset, gOffset),
    InverseView(g, f, gOffset, fOffset),
)

private class TourRelations(private val problem: Problem, private val stop: ExecutionControl) {
    private val elements = HashMap<Int, MutableList<Element>>()
    private val linear = HashMap<Int, MutableList<Linear>>()
    private val divisions = HashMap<Int, MutableList<DivMod>>()
    private val sourceRows = ArrayList<Linear>()
    private val guards = HashMap<Int, MutableList<Linear>>()
    private val clauses = ArrayList<Clause>()
    private val comparisons = ArrayList<ComparisonClause>()

    init {
        indexFactors@ for (factor in problem.factors) {
            stop.charge(1)
            if (stop()) break
            when (factor) {
                is Element -> if (!factor.isReal) elements.getOrPut(factor.idx, ::ArrayList).add(factor)
                is Linear -> when {
                    factor.isPlainIntegerRow -> {
                        sourceRows += factor
                        for (variable in factor.vars) {
                            if (!visit()) break@indexFactors
                            linear.getOrPut(variable, ::ArrayList).add(factor)
                        }
                    }
                    factor.isReifiedIntegerRow -> guards.getOrPut(factor.activatorBoolVar, ::ArrayList).add(factor)
                }
                is DivMod -> if (!factor.isWide) divisions.getOrPut(factor.dividend, ::ArrayList).add(factor)
                is Clause -> if (factor.literals.size == 2) clauses.add(factor)
                is ComparisonClause -> if (factor.vars.size == 2) comparisons.add(factor)
            }
        }
    }

    fun fixed(column: Int): Long? = problem.intBounds.let { bounds ->
        if (bounds.hasLower(column) && bounds.hasUpper(column) && bounds.lower(column) == bounds.upper(column)) {
            bounds.lower(column)
        } else null
    }

    fun anchors(links: InverseView, ranks: InverseView): Boolean {
        if (!visit()) return false
        if (links.forward.size != ranks.forward.size || links.sourceOffset != ranks.sourceOffset) return false
        val first = ranks.targetOffset.toLong()
        val last = first + ranks.forward.lastIndex
        if (fixed(ranks.forward.first()) != first || fixed(ranks.forward.last()) != last) return false
        for (vertex in 1..links.forward.lastIndex) {
            stop.charge(1)
            if (stop()) return false
            val position = ranks.forward[vertex]
            if (!linkedPosition(links, ranks, vertex, position)) return false
        }
        return true
    }

    private fun linkedPosition(links: InverseView, ranks: InverseView, vertex: Int, position: Int): Boolean {
        for (element in elements[links.reverse[vertex]].orEmpty()) {
            if (!visit()) return false
            if (!element.selects(ranks.forward, links.sourceOffset)) continue
            if (fixed(position)?.let { fixed(element.result) == it - 1 } == true) return true
            for (row in linear[position].orEmpty()) {
                if (!visit()) return false
                if (row.matches(LinearOp.EQ, 1, position to 1L, element.result to -1L) ||
                    row.matches(LinearOp.EQ, -1, position to -1L, element.result to 1L)
                ) return true
            }
        }
        return false
    }

    fun incomingTimes(links: InverseView, objectiveColumn: Int): IntArray? =
        elements[links.reverse[1]].orEmpty().firstNotNullOfOrNull { element ->
            if (!visit()) return null
            if (!element.arrIsVars || element.indexOffset != links.sourceOffset ||
                element.arr.size != links.forward.size || element.arr.last() != objectiveColumn.toLong() ||
                fixed(element.arr.first().toInt()) != 0L ||
                !element.arr.all {
                    visit() && problem.intBounds.hasLower(it.toInt()) && problem.intBounds.lower(it.toInt()) >= 0
                }
            ) null else IntArray(element.arr.size) { element.arr[it].toInt() }
        }

    fun timing(links: InverseView, times: IntArray): TourTiming? {
        val rows = ArrayList<TravelRow>()
        for (vertex in 1..times.lastIndex) {
            stop.charge(1)
            if (stop()) return null
            rows += travelRow(links, times, vertex) ?: return null
        }
        val first = rows.first()
        if (rows.any {
                it.bucketWidth != first.bucketWidth || it.bucketCount != first.bucketCount ||
                    !it.durations.contentEquals(first.durations)
            }
        ) return null
        val bounds = problem.intBounds
        for (vertex in 0 until times.lastIndex) {
            val column = times[vertex]
            // The flattened table index alone would allow a quotient to spill into the next vertex's row.
            if (!bounds.hasUpper(column) || bounds.upper(column) / first.bucketWidth >= first.bucketCount) return null
        }
        val durations = first.durations.copyOf(times.size)
        val vertexOf = times.withIndex().associate { (vertex, column) -> column to vertex }
        val precedence = ArrayList<TourPrecedence>()
        for (row in sourceRows) {
            if (!visit()) return null
            precedence(row, vertexOf, durations)?.let(precedence::add)
        }
        val forbidden = forbiddenStarts(vertexOf)
        if (stop()) return null
        return TourTiming(
            durations, first.bucketWidth, first.bucketCount,
            Array(times.size) { if (it == 0) LongArray(0) else rows[it - 1].travel },
            Array(times.size) { forbidden[it].orEmpty() },
            precedence,
        )
    }

    private fun travelRow(links: InverseView, times: IntArray, vertex: Int): TravelRow? {
        val previous = links.reverse[vertex]
        val time = elements[previous].orEmpty().singleOrNull {
            if (!visit()) return null
            it.selects(times, links.sourceOffset)
        } ?: return null
        val divisor = divisions[time.result].orEmpty().singleOrNull() ?: return null
        val width = divisor.constantDivisor?.let { runCatching { it.toLongExact() }.getOrNull() }
            ?: divisor.divisor?.let(::fixed) ?: return null
        if (width <= 0) return null
        val durationRows = elements[previous].orEmpty().filter {
            if (!visit()) return null
            !it.arrIsVars && it.indexOffset == links.sourceOffset && it.arr.size in times.lastIndex..times.size
        }
        for (index in linear[divisor.quotient].orEmpty()) {
            if (!visit()) return null
            if (index.vars.size != 3) continue
            val stride = index.coefficient(previous)?.takeIf { it in 1..Int.MAX_VALUE.toLong() }?.toInt() ?: continue
            val column = index.vars.singleOrNull { it != previous && it != divisor.quotient } ?: continue
            for (travel in elements[column].orEmpty()) {
                if (!visit()) return null
                val rhs = links.sourceOffset.toLong() * stride - travel.indexOffset
                if (travel.arrIsVars || travel.arr.size.toLong() != times.size.toLong() * stride ||
                    !index.matches(LinearOp.EQ, rhs, previous to stride.toLong(), divisor.quotient to 1L, column to -1L)
                ) continue
                for (duration in durationRows) {
                    if (!visit()) return null
                    if (linear[times[vertex]].orEmpty().none {
                            if (!visit()) return null
                            it.matches(
                                LinearOp.LE, 0, times[vertex] to -1L, duration.result to 1L,
                                time.result to 1L, travel.result to 1L,
                            )
                        }
                    ) continue
                    if (!nonnegative(duration.arr) || !nonnegative(travel.arr)) return null
                    return TravelRow(width, stride, duration.arr, travel.arr)
                }
            }
        }
        return null
    }

    private fun precedence(row: Linear, vertexOf: Map<Int, Int>, duration: LongArray): TourPrecedence? {
        if (row.op != LinearOp.LE || row.vars.size != 2) return null
        val before = row.vars.singleOrNull { row.coefficient(it) == 1L }?.let(vertexOf::get) ?: return null
        val after = row.vars.singleOrNull { row.coefficient(it) == -1L }?.let(vertexOf::get) ?: return null
        if (row.integerConstants?.bound != -duration[before]) return null
        return TourPrecedence(before, after)
    }

    private fun forbiddenStarts(vertexOf: Map<Int, Int>): Map<Int, List<LongRange>> {
        val result = HashMap<Int, MutableList<LongRange>>()
        fun record(left: TimeGuard, right: TimeGuard) {
            if (left.column != right.column || left.upper == right.upper) return
            val vertex = vertexOf[left.column] ?: return
            val upper = if (left.upper) left.bound else right.bound
            val lower = if (left.upper) right.bound else left.bound
            if (upper != Long.MAX_VALUE && lower != Long.MIN_VALUE && upper + 1 < lower) {
                result.getOrPut(vertex, ::ArrayList).add((upper + 1)..(lower - 1))
            }
        }
        for (clause in clauses) {
            stop.charge(1)
            if (stop()) break
            val left = guard(clause.literals[0]) ?: continue
            val right = guard(clause.literals[1]) ?: continue
            record(left, right)
        }
        for (clause in comparisons) {
            stop.charge(1)
            if (stop()) break
            val left = timeGuard(clause, 0) ?: continue
            val right = timeGuard(clause, 1) ?: continue
            record(left, right)
        }
        return result
    }

    private fun timeGuard(clause: ComparisonClause, index: Int): TimeGuard? = when (clause.ops[index]) {
        LinearOp.LE -> TimeGuard(clause.vars[index], true, clause.consts[index])
        LinearOp.GE -> TimeGuard(clause.vars[index], false, clause.consts[index])
        else -> null
    }

    private fun guard(literal: Int): TimeGuard? {
        val row = guards[Lit.variable(literal)]?.singleOrNull() ?: return null
        val column = row.vars.singleOrNull() ?: return null
        val c = row.integerConstants ?: return null
        if (row.op != LinearOp.LE && row.op != LinearOp.GE) return null
        val coefficient = c.coeff(0)
        if (coefficient != 1L && coefficient != -1L) return null
        if (coefficient == -1L && c.bound == Long.MIN_VALUE) return null
        val bound = if (coefficient == 1L) c.bound else -c.bound
        val upper = (row.op == LinearOp.LE) == (coefficient == 1L)
        if (Lit.isPositive(literal)) return TimeGuard(column, upper, bound)
        if ((upper && bound == Long.MAX_VALUE) || (!upper && bound == Long.MIN_VALUE)) return null
        return TimeGuard(column, !upper, if (upper) bound + 1 else bound - 1)
    }

    private fun Element.selects(variables: IntArray, offset: Int): Boolean =
        arrIsVars && indexOffset == offset && arr.size == variables.size && variables.indices.all {
            visit() && arr[it] == variables[it].toLong()
        }

    private fun visit(): Boolean {
        stop.charge(1)
        return !stop()
    }

    private fun Linear.coefficient(column: Int): Long? =
        vars.indexOf(column).takeIf { it >= 0 }?.let { integerConstants?.coeff(it) }

    private fun Linear.matches(op: LinearOp, bound: Long, vararg terms: Pair<Int, Long>): Boolean =
        this.op == op && integerConstants?.bound == bound &&
            vars.size == terms.size && terms.all { (column, coefficient) -> coefficient(column) == coefficient }

    private fun nonnegative(values: LongArray): Boolean {
        for (index in values.indices) {
            if ((index and 63) == 0) {
                stop.charge(minOf(64, values.size - index).toLong())
                if (stop()) return false
            }
            if (values[index] < 0) return false
        }
        return true
    }

    private data class TravelRow(
        val bucketWidth: Long,
        val bucketCount: Int,
        val durations: LongArray,
        val travel: LongArray,
    )

    private data class TimeGuard(val column: Int, val upper: Boolean, val bound: Long)
}

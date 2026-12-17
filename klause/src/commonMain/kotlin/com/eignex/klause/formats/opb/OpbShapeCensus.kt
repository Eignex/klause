package com.eignex.klause.formats.opb

import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.portfolio.startupCheckpoint
import com.eignex.util.numbers.BIG_ZERO

private enum class RowShape {
    TRUE, FALSE, LITERAL, CLAUSE, NEGATED_CLAUSE, WEIGHTED, INTERIOR_EQUALITY, WIDE,
}

internal class OpbShapeCensus {
    private val soft = LongArray(RowShape.entries.size)
    private val rawArity = LongArray(9)
    private var top: String = "absent"
    private var declaredTop: Long? = null
    private var headers = 0
    private var earlyRows = 0L
    private val forced = LongArray(RowShape.entries.size)

    fun header(cost: Long?) {
        declaredTop = cost
        headers++
    }

    fun softRow(rawTerms: Int, literals: IntArray, constants: IntegralConstants, op: PbOp, cost: Long) {
        rawArity[minOf(rawTerms, rawArity.lastIndex)]++
        val shape = classify(literals, constants, op)
        soft[shape.ordinal]++
        val currentTop = declaredTop
        if (headers == 0) earlyRows++
        if (currentTop != null && cost >= currentTop) forced[shape.ordinal]++
    }

    fun topRow(literals: IntArray, constants: IntegralConstants, op: PbOp, topCost: Long) {
        val shape = classify(literals, constants, op)
        top = "cost=$topCost terms=${literals.size} shape=$shape"
    }

    fun report(declared: Int) {
        if (soft.all { it == 0L }) return
        val shapes = RowShape.entries.joinToString(",") { "${it.name}:${soft[it.ordinal]}" }
        val dominated = RowShape.entries.joinToString(",") { "${it.name}:${forced[it.ordinal]}" }
        val widths = rawArity.withIndex().joinToString(",") { "${it.index}:${it.value}" }
        startupCheckpoint("opb-soft-shape", "declared=$declared soft=$shapes rawArityLastIsOverflow=$widths top=$top headers=$headers earlyRows=$earlyRows costAtLeastTop=$dominated")
    }

    private fun classify(literals: IntArray, constants: IntegralConstants, op: PbOp): RowShape {
        val words = constants as? IntegerConstants
        if (words == null || !permitsLongPseudoBoolean(words)) {
            if (literals.size > 1) return RowShape.WIDE
            val zero = holds(BIG_ZERO.compareTo(constants.exactBound), op)
            if (literals.isEmpty()) return constant(zero)
            val one = holds(constants.exactCoeff(0).compareTo(constants.exactBound), op)
            return if (zero == one) constant(zero) else RowShape.LITERAL
        }
        var lo = 0L
        var hi = 0L
        var variables = 0
        choices(literals, words) { zero, one ->
            lo += minOf(zero, one)
            hi += maxOf(zero, one)
            if (zero != one) variables++
        }
        val bound = words.bound
        if (variables == 0) return constant(holds(lo.compareTo(bound), op))
        if (variables == 1) {
            val low = holds(lo.compareTo(bound), op)
            val high = holds(hi.compareTo(bound), op)
            return if (low == high) constant(low) else RowShape.LITERAL
        }
        if (op == PbOp.EQ) {
            if (bound < lo || bound > hi) return RowShape.FALSE
            if (bound == lo || bound == hi) return RowShape.NEGATED_CLAUSE
            if (variables <= 8) {
                val weights = LongArray(variables)
                var cursor = 0
                choices(literals, words) { zero, one ->
                    if (zero != one) weights[cursor++] = maxOf(zero, one) - minOf(zero, one)
                }
                if (!reachable(weights, 0, bound - lo)) return RowShape.FALSE
            }
            return RowShape.INTERIOR_EQUALITY
        }
        val threshold = if (op == PbOp.GE) bound - lo else hi - bound
        val span = hi - lo
        if (threshold <= 0L) return RowShape.TRUE
        if (threshold > span) return RowShape.FALSE
        val negatedThreshold = span - threshold + 1L
        var implied = 0
        var negatedImplied = 0
        var rest = 0L
        var negatedRest = 0L
        choices(literals, words) { zero, one ->
            val weight = maxOf(zero, one) - minOf(zero, one)
            if (weight >= threshold) implied++ else rest += weight
            if (weight >= negatedThreshold) negatedImplied++ else negatedRest += weight
        }
        if (rest < threshold) return if (implied == 1) RowShape.LITERAL else RowShape.CLAUSE
        if (negatedRest < negatedThreshold) {
            return if (negatedImplied == 1) RowShape.LITERAL else RowShape.NEGATED_CLAUSE
        }
        return RowShape.WEIGHTED
    }

    private fun reachable(weights: LongArray, index: Int, residual: Long): Boolean =
        if (residual == 0L) true
        else index < weights.size && residual > 0L &&
            (reachable(weights, index + 1, residual) || reachable(weights, index + 1, residual - weights[index]))

    private inline fun choices(literals: IntArray, words: IntegerConstants, visit: (Long, Long) -> Unit) {
        var index = 0
        while (index < literals.size) {
            val variable = Lit.variable(literals[index])
            var zero = 0L
            var one = 0L
            do {
                val weight = words.coeff(index)
                if (Lit.isPositive(literals[index])) one += weight else zero += weight
                index++
            } while (index < literals.size && Lit.variable(literals[index]) == variable)
            visit(zero, one)
        }
    }

    private fun constant(value: Boolean): RowShape = if (value) RowShape.TRUE else RowShape.FALSE

    private fun holds(comparison: Int, op: PbOp): Boolean = when (op) {
        PbOp.GE -> comparison >= 0
        PbOp.LE -> comparison <= 0
        PbOp.EQ -> comparison == 0
    }
}

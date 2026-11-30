package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.difference.DifferenceExtentLink
import com.eignex.util.collections.IntHashSet

internal class DisjunctiveExtentRows {
    private class Difference(val a: Int, val b: Int, val factor: Int)

    private class Rows(val bounds: List<EnclosureSubstitution>, val premises: IntArray)

    private val rowsByFactor = HashMap<Int, Rows>()

    fun prepare(problem: Problem, extents: List<DifferenceExtentLink>): Sequence<Unit> = sequence {
        if (extents.isEmpty()) return@sequence
        val dimensions = IntHashSet()
        for ((index, extent) in extents.withIndex()) {
            dimensions.add(extent.dimension)
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        val maxima = IntHashSet()
        val extentMaxima = IntHashSet()
        val absoluteOperands = IntHashSet()
        val absolutesByResult = HashMap<Int, MutableList<IndexedValue<Abs>>>()
        var visits = 0
        for ((id, factor) in problem.factors.withIndex()) {
            when (factor) {
                is ArrayMinMax -> if (factor.max) {
                    maxima.add(factor.result)
                    for (x in factor.xs) {
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
                        if (x !in dimensions) continue
                        extentMaxima.add(factor.result)
                        break
                    }
                }
                is Abs -> {
                    absoluteOperands.add(factor.operand)
                    absolutesByResult.getOrPut(factor.result) { ArrayList() }.add(IndexedValue(id, factor))
                }
            }
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (extentMaxima.size == 0 || absolutesByResult.isEmpty()) return@sequence
        val differencesByOperand = HashMap<Int, MutableList<Difference>>()
        for ((id, factor) in problem.factors.withIndex()) {
            if (factor is Linear) {
                collectDifferences(id, factor, maxima, extentMaxima, absoluteOperands, differencesByOperand)
            }
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (differencesByOperand.isEmpty()) return@sequence
        for ((id, factor) in problem.factors.withIndex()) {
            if (factor is Linear) collectBounds(id, factor, absolutesByResult, differencesByOperand)
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
    }

    private fun collectDifferences(
        id: Int,
        row: Linear,
        maxima: IntHashSet,
        extentMaxima: IntHashSet,
        absoluteOperands: IntHashSet,
        differencesByOperand: MutableMap<Int, MutableList<Difference>>,
    ) {
        val c = row.integerConstants ?: return
        val vars = row.vars
        if (row.op != LinearOp.EQ || vars.size != 3 || row.boolVars.isNotEmpty() || c.bound != 0L) return
        if (vars.indices.any { c.coefficients.at(it) != 1L && c.coefficients.at(it) != -1L }) return
        for (operand in vars.indices) {
            if (vars[operand] !in absoluteOperands) continue
            val first = (operand + 1) % 3
            val second = (operand + 2) % 3
            val a = vars[first]
            val b = vars[second]
            if (a !in maxima || b !in maxima || (a !in extentMaxima && b !in extentMaxima)) continue
            if (c.coefficients.at(first) == c.coefficients.at(second)) continue
            differencesByOperand.getOrPut(vars[operand]) { ArrayList() }.add(Difference(a, b, id))
        }
    }

    private suspend fun SequenceScope<Unit>.collectBounds(
        id: Int,
        row: Linear,
        absolutesByResult: Map<Int, List<IndexedValue<Abs>>>,
        differencesByOperand: Map<Int, List<Difference>>,
    ) {
        val c = row.integerConstants ?: return
        if (row.boolVars.isNotEmpty() || (row.op != LinearOp.LE && row.op != LinearOp.EQ)) return
        val absolutePositions = ArrayList<Int>()
        var visits = 0
        var canReverse = row.op == LinearOp.EQ && c.bound != Long.MIN_VALUE
        for ((index, v) in row.vars.withIndex()) {
            if (v in absolutesByResult) absolutePositions.add(index)
            if (c.coefficients.at(index) == Long.MIN_VALUE) canReverse = false
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (absolutePositions.isEmpty()) return
        val positions = HashMap<Int, Int>()
        for ((index, v) in row.vars.withIndex()) {
            positions[v] = index
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        val bounds = ArrayList<EnclosureSubstitution>()
        val seen = HashSet<EnclosureSubstitution>()
        val premises = IntHashSet()
        for (absolute in absolutePositions) {
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            val coefficient = c.coefficients.at(absolute)
            if (coefficient == 0L || coefficient > Long.MAX_VALUE / 2L || coefficient < -(Long.MAX_VALUE / 2L)) {
                continue
            }
            val reverse = coefficient < 0L
            if (reverse && !canReverse) continue
            for ((absId, abs) in absolutesByResult.getValue(row.vars[absolute])) {
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
                for (difference in differencesByOperand[abs.operand].orEmpty()) {
                    if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
                    val a = positions[difference.a] ?: continue
                    val b = positions[difference.b] ?: continue
                    if (a == absolute || b == absolute || c.coefficients.at(a) != coefficient ||
                        c.coefficients.at(b) != coefficient
                    ) continue
                    val terms = EnclosureSubstitution(minOf(a, b), maxOf(a, b), absolute, reverse)
                    if (!seen.add(terms)) continue
                    bounds.add(terms)
                    premises.add(absId)
                    premises.add(difference.factor)
                }
            }
        }
        if (bounds.isNotEmpty()) rowsByFactor[id] = Rows(bounds, premises.toIntArray())
    }

    fun sources(problem: Problem): Sequence<DisjunctiveExtentSource> = sequence {
        for ((factor, rows) in rowsByFactor) {
            val row = problem.factors[factor] as Linear
            for (substitution in rows.bounds) {
                yield(DisjunctiveExtentSource(factor, row, substitution, substitution.a, rows.premises))
                yield(DisjunctiveExtentSource(factor, row, substitution, substitution.b, rows.premises))
            }
        }
    }
}

internal data class EnclosureSubstitution(val a: Int, val b: Int, val absolute: Int, val reverse: Boolean)

internal class DisjunctiveExtentSource(
    val factor: Int,
    val row: Linear,
    private val substitution: EnclosureSubstitution,
    private val retainedMaximum: Int,
    val premises: IntArray,
) {
    val variables get() = row.vars
    private val constants = checkNotNull(row.integerConstants)
    val bound: Long get() = if (substitution.reverse) -constants.bound else constants.bound

    fun coefficient(position: Int): Long {
        val original = constants.coefficients.at(position)
        val signed = if (substitution.reverse) -original else original
        return when (position) {
            retainedMaximum -> 2L * signed
            substitution.a, substitution.b, substitution.absolute -> 0L
            else -> signed
        }
    }
}

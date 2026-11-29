package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.propagation.difference.DifferenceExtentLink
import com.eignex.util.collections.IntHashSet

internal class DiffnEnclosureBounds {
    private class AbsoluteDifference(val absolute: Int, val a: Int, val b: Int, val premises: IntArray)

    private class Rows(val propagators: List<LinearPropagator>, val premises: IntArray)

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
        val absolutesByOperand = HashMap<Int, MutableList<IndexedValue<Abs>>>()
        for ((id, factor) in problem.factors.withIndex()) {
            when (factor) {
                is ArrayMinMax -> if (factor.max) {
                    maxima.add(factor.result)
                    if (factor.xs.any { it in dimensions }) extentMaxima.add(factor.result)
                }
                is Abs -> absolutesByOperand.getOrPut(factor.operand) { ArrayList() }.add(IndexedValue(id, factor))
            }
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (extentMaxima.size == 0 || absolutesByOperand.isEmpty()) return@sequence
        val differencesByAbsolute = HashMap<Int, MutableList<AbsoluteDifference>>()
        for ((id, factor) in problem.factors.withIndex()) {
            if (factor is Linear) {
                collectDifferences(id, factor, maxima, extentMaxima, absolutesByOperand, differencesByAbsolute)
            }
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (differencesByAbsolute.isEmpty()) return@sequence
        for ((id, factor) in problem.factors.withIndex()) {
            if (factor is Linear) collectBounds(id, factor, differencesByAbsolute)
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
    }

    private fun collectDifferences(
        id: Int,
        row: Linear,
        maxima: IntHashSet,
        extentMaxima: IntHashSet,
        absolutesByOperand: Map<Int, List<IndexedValue<Abs>>>,
        differencesByAbsolute: MutableMap<Int, MutableList<AbsoluteDifference>>,
    ) {
        val c = row.integerConstants ?: return
        val vars = row.vars
        if (row.op != LinearOp.EQ || vars.size != 3 || row.boolVars.isNotEmpty() || c.bound != 0L) return
        if (vars.indices.any { c.coefficients.at(it) != 1L && c.coefficients.at(it) != -1L }) return
        for (operand in vars.indices) {
            val absolutes = absolutesByOperand[vars[operand]] ?: continue
            val first = (operand + 1) % 3
            val second = (operand + 2) % 3
            val a = vars[first]
            val b = vars[second]
            if (a !in maxima || b !in maxima || (a !in extentMaxima && b !in extentMaxima)) continue
            if (c.coefficients.at(first) == c.coefficients.at(second)) continue
            for ((absId, absolute) in absolutes) {
                if (absolute.result in vars) continue
                differencesByAbsolute.getOrPut(absolute.result) { ArrayList() }
                    .add(AbsoluteDifference(absolute.result, a, b, intArrayOf(id, absId)))
            }
        }
    }

    private fun collectBounds(id: Int, row: Linear, differencesByAbsolute: Map<Int, List<AbsoluteDifference>>) {
        val c = row.integerConstants ?: return
        if (row.boolVars.isNotEmpty() || (row.op != LinearOp.LE && row.op != LinearOp.EQ)) return
        val derived = ArrayList<Linear>()
        val keys = HashSet<StructuralKey>()
        val premises = IntHashSet()
        for (v in row.vars) {
            val differences = differencesByAbsolute[v] ?: continue
            for (difference in differences) {
                for (bound in impliedBounds(row, c, difference)) {
                    if (!keys.add(bound.structuralKey())) continue
                    derived.add(bound)
                    for (fid in difference.premises) premises.add(fid)
                }
            }
        }
        if (derived.isEmpty()) return
        val bounds = derived.map { factor ->
            val constants = checkNotNull(factor.integerConstants)
            LinearPropagator(factor.boolVars, factor.intVars, constants.coeffs, factor.vars, factor.op, constants.bound)
        }
        rowsByFactor[id] = Rows(bounds, premises.toIntArray().also { it.sort() })
    }

    // In a row containing k(a + b + abs(a - b)), each of 2ka and 2kb is a lower bound on the term.
    private fun impliedBounds(row: Linear, c: IntegerConstants, d: AbsoluteDifference): List<Linear> {
        val vars = row.vars
        val ia = vars.indexOf(d.a)
        val ib = vars.indexOf(d.b)
        if (ia < 0 || ib < 0) return emptyList()
        val coefficient = c.coefficients.at(ia)
        if (coefficient != c.coefficients.at(ib) || coefficient != c.coefficients.at(vars.indexOf(d.absolute))) {
            return emptyList()
        }
        val reverse = coefficient < 0L
        if (reverse && row.op != LinearOp.EQ) return emptyList()
        if (reverse && (c.bound == Long.MIN_VALUE || vars.indices.any { c.coefficients.at(it) == Long.MIN_VALUE })) {
            return emptyList()
        }
        val scale = if (reverse) -coefficient else coefficient
        if (scale == 0L || scale > Long.MAX_VALUE / 2L) return emptyList()
        val bound = if (reverse) -c.bound else c.bound
        return listOf(d.a, d.b).map { selected ->
            val coeffs = LongArray(vars.size) { i ->
                when (vars[i]) {
                    selected -> 2L * scale
                    d.a, d.b, d.absolute -> 0L
                    else -> if (reverse) -c.coefficients.at(i) else c.coefficients.at(i)
                }
            }
            Linear(coeffs, vars, LinearOp.LE, bound)
        }
    }

    fun apply(propagators: Array<Propagator>): Sequence<Unit> = sequence {
        for ((index, entry) in rowsByFactor.entries.withIndex()) {
            val (id, rows) = entry
            val original = propagators[id] as? LinearPropagator
            if (original != null) propagators[id] = EnclosurePropagator(original, rows.propagators, rows.premises)
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
    }
}

private class EnclosurePropagator(
    private val original: LinearPropagator,
    private val bounds: List<LinearPropagator>,
    override val premiseFactors: IntArray,
) : CrossFactorPropagator {
    override val premiseIntVars: IntArray get() = original.intVars
    override val initialIntEventWatches: IntArray get() = original.initialIntEventWatches

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.refPayload[factorId] = null
        if (!original.propagate(state, factorId)) return false
        for (row in bounds) {
            state.checkFiniteWork()
            // The base factor's lazy payload describes its original row.
            if (row.propagate(state, -1)) continue
            state.refPayload[factorId] = row
            return false
        }
        return true
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        ((state.refPayload[factorId] as? LinearPropagator) ?: original).conflictReason(state, factorId)

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        original.explain(state, factorId, payload, atTrail, atLevel)
}

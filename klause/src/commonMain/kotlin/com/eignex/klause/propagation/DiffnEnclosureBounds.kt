package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.arithmetic.internals.propagateLinearBounds
import com.eignex.klause.factor.arithmetic.linearConflictReason
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.difference.DifferenceExtentLink
import com.eignex.util.collections.IntHashSet

internal class DiffnEnclosureBounds {
    private class Difference(val a: Int, val b: Int, val factor: Int)

    private class Rows(val bounds: List<EnclosureTerms>, val premises: IntArray)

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
        val bounds = ArrayList<EnclosureTerms>()
        val seen = HashSet<EnclosureTerms>()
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
                    val terms = EnclosureTerms(minOf(a, b), maxOf(a, b), absolute, reverse)
                    if (!seen.add(terms)) continue
                    bounds.add(terms)
                    premises.add(absId)
                    premises.add(difference.factor)
                }
            }
        }
        if (bounds.isNotEmpty()) rowsByFactor[id] = Rows(bounds, premises.toIntArray())
    }

    fun apply(propagators: Array<Propagator>): Sequence<Unit> = sequence {
        for ((index, entry) in rowsByFactor.entries.withIndex()) {
            val (id, rows) = entry
            val original = propagators[id] as? LinearPropagator
            if (original != null) propagators[id] = EnclosurePropagator(original, rows.bounds, rows.premises)
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
    }
}

internal data class EnclosureTerms(val a: Int, val b: Int, val absolute: Int, val reverse: Boolean)

internal class EnclosurePropagator(
    val original: LinearPropagator,
    private val bounds: List<EnclosureTerms>,
    override val premiseFactors: IntArray,
) : CrossFactorPropagator {
    override val premiseIntVars: IntArray get() = original.intVars
    override val initialIntEventWatches: IntArray get() = original.initialIntEventWatches

    private class Work {
        var forward: LongArray? = null
        var reverse: LongArray? = null
        var enclosureConflict = false
        var conflictReason: IntArray? = null
        var pausedGeneration = -1
        var pausedBoundsVersion = 0L
        var pausedUndoSize = 0
        var startBoundsVersion = 0L
        var next = 0

        fun canResume(state: PropagationState): Boolean =
            pausedGeneration == state.propagationGeneration && pausedBoundsVersion == state.intBoundsVersion &&
                pausedUndoSize == state.undoTop

        fun coefficients(source: LongArray, reversed: Boolean): LongArray = if (reversed) {
            reverse ?: LongArray(source.size) { -source[it] }.also { reverse = it }
        } else {
            forward ?: source.copyOf().also { forward = it }
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (!state.objectiveCutoffAsserted) return original.propagate(state, factorId)
        val work = (state.refPayload[factorId] as? Work) ?: Work().also { state.refPayload[factorId] = it }
        val resumed = work.canResume(state)
        work.pausedGeneration = -1
        work.enclosureConflict = false
        work.conflictReason = null
        if (!resumed) {
            work.next = 0
            work.startBoundsVersion = state.intBoundsVersion
            if (!original.propagate(state, factorId)) return false
        }
        try {
            while (work.next < bounds.size) {
                state.checkFiniteWork()
                val terms = bounds[work.next]
                val coefficients = work.coefficients(original.coeffs, terms.reverse)
                val bound = if (terms.reverse) -original.bound else original.bound
                if (!propagateBound(state, work, coefficients, bound, terms, terms.a) ||
                    !propagateBound(state, work, coefficients, bound, terms, terms.b)
                ) return false
                work.next++
            }
        } catch (interrupted: FinitePropagationInterrupted) {
            work.pausedGeneration = state.propagationGeneration
            work.pausedBoundsVersion = state.intBoundsVersion
            work.pausedUndoSize = state.undoTop
            throw interrupted
        }
        // Dirty wakes from an interrupted pass may have merged into its queued continuation.
        if (resumed && work.startBoundsVersion != state.intBoundsVersion) state.propEnq(factorId)
        return true
    }

    // Each substitute remains a lower bound on k(a + b + abs(a - b)). Its antecedents use its
    // coefficients immediately, so the scratch row can be restored without changing a recorded reason.
    private fun propagateBound(
        state: PropagationState,
        work: Work,
        coefficients: LongArray,
        bound: Long,
        terms: EnclosureTerms,
        selected: Int,
    ): Boolean {
        val scale = coefficients[terms.a]
        coefficients[terms.a] = 0L
        coefficients[terms.b] = 0L
        coefficients[terms.absolute] = 0L
        coefficients[selected] = 2L * scale
        return try {
            val feasible = propagateLinearBounds(state, coefficients, original.vars, LinearOp.LE, bound)
            if (!feasible) {
                work.enclosureConflict = true
                work.conflictReason = linearConflictReason(state, coefficients, original.vars, LinearOp.LE, bound)
            }
            feasible
        } finally {
            coefficients[terms.a] = scale
            coefficients[terms.b] = scale
            coefficients[terms.absolute] = scale
        }
    }

    fun failedEnclosure(state: PropagationState, factorId: Int): Boolean =
        (state.refPayload[factorId] as? Work)?.enclosureConflict == true

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        if (failedEnclosure(state, factorId)) (state.refPayload[factorId] as Work).conflictReason
        else original.conflictReason(state, factorId)

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        original.explain(state, factorId, payload, atTrail, atLevel)
}

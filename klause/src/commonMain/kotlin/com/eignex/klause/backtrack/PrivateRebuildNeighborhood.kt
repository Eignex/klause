package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.BoundedVariableElimination
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList

internal class PrivateRebuildNeighborhood private constructor(
    private val source: Problem,
    private val problem: Problem,
    private val protectedColumns: Set<Int>,
    private val sourceIndices: IntArray?,
) {
    val indexedFactors: Int get() = problem.numFactors
    val sourceFactors: Int get() = source.numFactors

    fun eliminate(cancellation: ExecutionControl): Reduction = Reduction(cancellation)

    inner class Reduction internal constructor(cancellation: ExecutionControl) {
        private val matrix = PresolveMatrixCodec.load(
            problem, control = cancellation, foldSingleVar = false, seedUnitClauses = false,
        )
        private val result = matrix?.let {
            BoundedVariableElimination.eliminateOnMatrix(
                it, it.newCursor(), objectiveBoolVars = protectedColumns, control = cancellation,
            )
        }
        val rebuild: SourceRebuilds get() = matrix?.composedRebuilds() ?: SourceRebuilds.NONE
        val infeasible: Boolean get() = matrix?.infeasible == true || result?.infeasible == true

        fun materialize(cancellation: ExecutionControl): Problem? {
            if (cancellation() || infeasible) return null
            val m = matrix ?: return source
            val indices = sourceIndices
                ?: return PresolveMatrixCodec.materialize(m, cancellation).takeUnless { cancellation() }
            val dropped = BooleanArray(source.numFactors)
            val added = ArrayList<Factor>()
            var anyDropped = false
            for (slot in 0 until problem.numFactors) {
                cancellation.charge(2L)
                if (cancellation()) return null
                if (!m.isLive(slot)) {
                    dropped[indices[slot]] = true
                    anyDropped = true
                } else {
                    val factor = m.factorOrNull(slot)
                    if (factor !== problem.factors[slot]) {
                        dropped[indices[slot]] = true
                        anyDropped = true
                        if (factor != null) added.add(factor)
                    }
                }
            }
            for (slot in problem.numFactors until m.slotCount) {
                cancellation.charge(1L)
                if (cancellation()) return null
                if (m.isLive(slot)) m.factorOrNull(slot)?.let(added::add)
            }
            if (!anyDropped && added.isEmpty()) return source
            val out = ArrayList<Factor>(source.numFactors + added.size)
            for (i in source.factors.indices) {
                if (!dropped[i]) out.add(source.factors[i])
            }
            out.addAll(added)
            return source.withFactors(out.toTypedArray()).takeUnless { cancellation() }
        }
    }

    companion object {
        fun prepare(
            source: Problem,
            admission: PrivateRebuildAdmission,
            cancellation: ExecutionControl,
        ): PrivateRebuildNeighborhood? {
            if (cancellation()) return null
            if (admission.candidates != 1) {
                return PrivateRebuildNeighborhood(source, source, admission.protectedColumns, null)
            }
            var pivot = -1
            for (column in 0 until source.numBoolVars) {
                cancellation.charge(1L)
                if (cancellation()) return null
                if (column !in admission.protectedColumns) {
                    pivot = column
                    break
                }
            }
            if (pivot < 0) return null
            val factors = ArrayList<Factor>()
            val indices = IntArrayList()
            for (index in source.factors.indices) {
                val clause = source.factors[index] as Clause
                cancellation.charge(clause.literals.size + 5L)
                if (cancellation()) return null
                if (clause.literals.none { Lit.variable(it) == pivot }) continue
                factors.add(clause)
                indices.add(index)
            }
            if (factors.size == source.numFactors) {
                return PrivateRebuildNeighborhood(source, source, admission.protectedColumns, null)
            }
            cancellation.charge(factors.size * 2L)
            if (cancellation()) return null
            // Outside rows contain no pivot literal, so existential projection commutes with them.
            return PrivateRebuildNeighborhood(source, source.withFactors(factors.toTypedArray()),
                admission.protectedColumns, indices.toIntArray())
        }
    }
}

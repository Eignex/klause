package com.eignex.klause.localsearch

import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.objective.BooleanObjectiveDelta
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl

internal sealed interface IndependentClauseProof {
    data object Declined : IndependentClauseProof
    data object Stopped : IndependentClauseProof

    class Ordered internal constructor(
        private val folds: List<BoolFoldDefinition>,
        private val outputs: Bits,
    ) : IndependentClauseProof {
        fun objective(
            canonical: LinearObjective,
            factors: Int,
            cancellation: ExecutionControl,
        ): FunctionalObjective? {
            // Keep the definition-inference debit and its order ahead of gradient preparation.
            if (cancellation.emptyDefinitionScans(6L * factors)) return null
            for (fold in folds) {
                if (cancellation.definitionStopped()) return null
                for (i in fold.literalValues.indices) if (cancellation.definitionStopped()) return null
            }
            if (cancellation.emptyDefinitionScans(4L * factors + folds.size)) return null

            val weights = canonical.boolWeightValues
            var terms = 0
            for (weight in weights) {
                if (cancellation.objectiveVisitStopped()) return null
                if (weight != 0L) terms++
            }
            var selected = 0
            var selectedInputs = 0L
            for (fold in folds) {
                if (cancellation.objectiveVisitStopped()) return null
                if (!priced(fold, weights)) continue
                selected++
                selectedInputs += fold.literalValues.size
            }
            if (cancellation.objectiveVisitsStopped(terms.toLong()) || selected == 0) return null
            // The cone walk visits each root and both pushes and pops its free inputs.
            if (cancellation.objectiveVisitsStopped(2L * terms + 2L * selectedInputs)) return null

            val retainedSubset = if (selected == folds.size) null else ArrayList<BoolFoldDefinition>(selected)
            val leaves = IntArrayList()
            val seenLeaves = Bits(outputs.size)
            fun keepLeaf(id: Int) {
                if (seenLeaves[id]) return
                seenLeaves.set(id)
                leaves.add(id)
            }
            for (fold in folds) {
                if (cancellation.objectiveVisitStopped()) return null
                if (!priced(fold, weights)) continue
                retainedSubset?.add(fold)
                for (literal in fold.literalValues) {
                    if (cancellation.objectiveVisitStopped()) return null
                    keepLeaf(Lit.variable(literal))
                }
            }

            val delta = BooleanObjectiveDelta.supportsTerms(terms, selected)
            val termIds = if (delta) IntArray(terms) else emptyIntArray()
            val coefficients = if (delta) LongArray(terms) else emptyLongArray()
            var next = 0
            for (id in weights.indices) {
                if (id % INITIALIZATION_BATCH == 0 && cancellation()) return null
                val weight = weights[id]
                if (weight == 0L) continue
                if (cancellation.objectiveVisitStopped()) return null
                if (!outputs[id]) keepLeaf(id)
                if (delta) {
                    termIds[next] = id
                    coefficients[next++] = weight
                }
            }
            val pricedFolds = retainedSubset ?: folds
            val result = FunctionalObjective(
                emptyIntArray(), emptyLongArray(), canonical.constant, true, emptyList(), emptyIntArray(),
                termIds, coefficients, emptyList(), leaves.toIntArray(),
                compactFolds = pricedFolds, booleanTerms = canonical,
                independentClauses = IndependentClauseEvaluation(canonical, pricedFolds, outputs),
            )
            return if (cancellation()) null else result
        }

        private fun priced(fold: BoolFoldDefinition, weights: LongArray): Boolean =
            fold.out < weights.size && weights[fold.out] != 0L
    }

    companion object {
        // The mapped source owns the input folds for the lifetime of the resulting objective.
        fun prove(
            variables: Int,
            folds: List<BoolFoldDefinition>,
            objective: LinearObjective,
            cancellation: ExecutionControl,
        ): IndependentClauseProof {
            if (folds.isEmpty() || variables > 32L * folds.size || objective.boolWeightValues.size > variables ||
                objective.intCoefficientValues.isNotEmpty() || objective.realCoefficientValues.isNotEmpty()
            ) return Declined
            val outputs = Bits(variables)
            for ((index, fold) in folds.withIndex()) {
                if (index % INITIALIZATION_BATCH == 0 && cancellation()) return Stopped
                if (fold.out !in 0 until variables || outputs[fold.out]) return Declined
                outputs.set(fold.out)
            }
            var visited = 0
            for (fold in folds) {
                if (visited++ % INITIALIZATION_BATCH == 0 && cancellation()) return Stopped
                for (literal in fold.literalValues) {
                    if (visited++ % INITIALIZATION_BATCH == 0 && cancellation()) return Stopped
                    val input = Lit.variable(literal)
                    if (input !in 0 until variables || outputs[input]) return Declined
                }
            }
            return if (cancellation()) Stopped else Ordered(folds, outputs)
        }
    }
}

internal class IndependentClauseEvaluation(
    private val canonical: LinearObjective,
    private val pricedFolds: List<BoolFoldDefinition>,
    private val outputs: Bits,
) {
    fun evaluate(boolOf: (Int) -> Boolean): BigInt {
        // Each coordinate contributes at most one signed word, so the sum and every prefix fit in 128 bits.
        val value = Int128()
        value.addLong(canonical.constant)
        val weights = canonical.boolWeightValues
        for (id in weights.indices) {
            val weight = weights[id]
            if (weight != 0L && !outputs[id] && boolOf(id)) value.addLong(weight)
        }
        for (fold in pricedFolds) {
            if (fold.objectiveValue(boolOf) != 0L) value.addLong(weights[fold.out])
        }
        if (value.fitsLong()) return bigIntOf(value.toLong())
        return (bigIntOf(value.hi) shl 64) + bigIntOf(value.lo.toULong())
    }
}

private fun ExecutionControl.objectiveVisitStopped(): Boolean {
    charge(1)
    return this()
}

private fun ExecutionControl.objectiveVisitsStopped(visits: Long): Boolean {
    if (accounting == null && !workScheduled) return this()
    var remaining = visits
    while (remaining > 0) {
        if (objectiveVisitStopped()) return true
        remaining--
    }
    return this()
}

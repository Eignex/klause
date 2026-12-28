package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Difference propagation over integers, with relative branches that add edges to the problem while the search runs.
internal class IntegerDifferencePropagation private constructor(
    private var fragment: DifferenceFragment,
    private var propagation: DifferencePropagation,
    private val relative: RelativeIntegerBranches?,
) {
    val hasRelativeBranches: Boolean get() = relative != null

    fun covers(bound: SourceBoundAtom): Boolean = relative?.covers(bound) == true

    fun nextBranch(context: SearchContext, stop: ExecutionControl): List<SearchDecision>? =
        relative?.nextBranch(context, stop)

    fun propagate(
        boolTrail: IntArrayList,
        bools: IntArray,
        boolLevels: IntArray,
        context: SearchContext,
        stop: ExecutionControl,
        imply: ((Int, SearchExplanation) -> ComponentResult)?,
    ): ComponentResult {
        if (relative != null && relative.fragment !== fragment) {
            val extended = relative.fragment
            propagation = DifferencePropagation.prepare(
                extended, relative.numBools, stop, sourceBools = bools.size, prior = propagation,
            ) ?: return ComponentResult.Indeterminate
            fragment = extended
        }
        return propagation.propagate(boolTrail, bools, boolLevels, context, stop, imply)
    }

    fun sourcePoint(model: Problem, context: SearchContext, stop: ExecutionControl): List<BigFraction>? {
        val bounds = model.intBounds
        return propagation.sourcePoint(
            model.numIntVars,
            lower = { variable ->
                (context.intLowerBound(variable) ?: if (bounds.hasLower(variable)) bounds.lower(variable) else null)
                    ?.let { BigFraction.ofLong(it) }
            },
            upper = { variable ->
                (context.intUpperBound(variable) ?: if (bounds.hasUpper(variable)) bounds.upper(variable) else null)
                    ?.let { BigFraction.ofLong(it) }
            },
            stop,
        )
    }

    fun retract(decisionLevel: Int, newBoolTrailSize: Int) = propagation.retract(decisionLevel, newBoolTrailSize)

    fun close() {
        relative?.close()
    }

    companion object {
        fun prepare(
            fragment: DifferenceFragment,
            numBools: Int,
            entirelyOpen: Boolean,
            stop: ExecutionControl,
        ): IntegerDifferencePropagation? {
            if (!fragment.carriesAPotential()) return null
            val propagation = DifferencePropagation.prepare(fragment, numBools, stop) ?: return null
            if (!entirelyOpen && !propagation.hasGuards) return null
            val relative = if (entirelyOpen && numBools > 0) {
                RelativeIntegerBranches.create(fragment, numBools, stop)
            } else {
                null
            }
            return if (stop()) null else IntegerDifferencePropagation(fragment, propagation, relative)
        }
    }
}

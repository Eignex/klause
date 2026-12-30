package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import com.eignex.util.collections.IntArrayList

/** Lazily built list of structured globals elected for implicit-neighbourhood move proposals. */
class ImplicitSeeding(
    private val problem: Problem,
    private val projection: LocalSearchProblem = LocalSearchProblem(problem),
) {
    private var preparedElected: IntArray? = null

    /** Factors whose structured moves preserve their own feasibility ([Invariant.providesImplicitNeighbourhood]). */
    val electedImplicit: IntArray
        get() = preparedElected ?: electImplicitFactors().also { preparedElected = it }

    private fun electImplicitFactors(): IntArray {
        val out = IntArrayList()
        for (id in 0 until problem.numFactors) {
            if (projection.invariants[id].providesImplicitNeighbourhood) out.add(id)
        }
        return IntArray(out.size) { out[it] }
    }
}

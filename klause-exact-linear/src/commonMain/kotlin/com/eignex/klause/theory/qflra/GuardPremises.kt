package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.litTruth
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// The distinct negated guards of one explanation in citation order. An edge that always holds adds nothing.
internal class GuardPremises {
    private val seen = IntHashSet()
    private val literals = IntArrayList()

    val size: Int get() = literals.size

    fun clear() {
        seen.clear()
        literals.clear()
    }

    fun add(guard: Int) {
        if (guard == RealDifferenceEdge.ALWAYS) return
        val negated = Lit.negate(guard)
        if (seen.add(negated)) literals.add(negated)
    }

    // False when `context` does not hold `guard`, which then cannot be a premise.
    fun addHeld(guard: Int, context: SearchContext): Boolean {
        if (guard == RealDifferenceEdge.ALWAYS) return true
        if (context.litTruth(guard) != true) return false
        add(guard)
        return true
    }

    fun explanation(): SearchExplanation = SearchExplanation(literals.toIntArray())
}

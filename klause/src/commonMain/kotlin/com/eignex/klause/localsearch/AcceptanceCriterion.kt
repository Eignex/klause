package com.eignex.klause.localsearch

/**
 * Decides whether a reached local optimum replaces the incumbent it is compared against in
 * [IteratedLocalSearchRestart].
 */
sealed interface AcceptanceCriterion {
    /** True iff a candidate at [newObjective] should replace the incumbent at [incumbentObjective]. */
    fun accept(newObjective: Double, incumbentObjective: Double): Boolean

    /** Accept only strictly improving candidates. */
    data object Improving : AcceptanceCriterion {
        override fun accept(newObjective: Double, incumbentObjective: Double): Boolean =
            newObjective < incumbentObjective
    }
}

package com.eignex.klause.localsearch

import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList

/**
 * Optimize-phase objective view of a solve: the injected [objective], the shaping [shapingLambda], and the int
 * variables the objective depends on, which structured sources sample from. Per-move delta scoring stays on
 * [LocalSearchState].
 */
class ObjectiveShaping {

    /** Objective of the running minimization, or null outside one. */
    var objective: Objective? = null
        internal set

    /** Pre-feasibility shaping weight on the objective; 0.0 outside minimization and under
     *  [com.eignex.klause.localsearch.CostShaping.FeasibilityFirst]. */
    var shapingLambda: Double = 0.0
        internal set

    internal var feasibilityGated: Boolean = false

    internal var proposalLeafCursor: Int = 0

    private val intVarsCache = ObjectiveVariables()
    private val boolVarsCache = ObjectiveVariables()

    /**
     * Int decision variables the [objective] depends on: nonzero-coefficient vars of a [LinearObjective], leaf vars
     * of a [FunctionalObjective], searched vars that can change an objective known only by its score, else empty.
     * Objective descent concentrates structural moves on them.
     */
    val objectiveIntVars: IntArray
        get() = intVarsCache.of(objective) { obj ->
            when (obj) {
                is LinearObjective -> nonzeroPositions(obj.intCoefficientValues)
                is FunctionalObjective -> obj.leafVars.copyOf()
                is ScoredObjectiveGuide -> obj.intVars
                else -> emptyIntArray()
            }
        }

    // Nonzero-weight Boolean variables of a LinearObjective, cached once per objective so ObjectiveSeed never scans
    // zero-weight columns on every feasible step.
    internal val objectiveBoolVars: IntArray
        get() = boolVarsCache.of(objective) { obj ->
            if (obj is LinearObjective) nonzeroPositions(obj.boolWeightValues) else emptyIntArray()
        }
}

private fun nonzeroPositions(values: LongArray): IntArray {
    val out = IntArrayList()
    for (v in values.indices) if (values[v] != 0L) out.add(v)
    return out.toIntArray()
}

// The variables read off one objective, computed once until the objective changes.
private class ObjectiveVariables {
    private var source: Objective? = null
    private var variables: IntArray = emptyIntArray()

    inline fun of(objective: Objective?, compute: (Objective) -> IntArray): IntArray {
        if (objective == null) return emptyIntArray()
        if (source !== objective) {
            variables = compute(objective)
            source = objective
        }
        return variables
    }
}

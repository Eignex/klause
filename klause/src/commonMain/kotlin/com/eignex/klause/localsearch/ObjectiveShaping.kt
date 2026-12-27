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

    private var objIntVarsCache: IntArray? = null
    private var objIntVarsFor: Objective? = null
    private var objBoolVarsCache: IntArray? = null
    private var objBoolVarsFor: Objective? = null

    /**
     * Int decision variables the [objective] depends on: nonzero-coefficient vars of a [LinearObjective], leaf vars
     * of a [FunctionalObjective], searched vars that can change an objective known only by its score, else empty.
     * Objective descent concentrates structural moves on them.
     */
    val objectiveIntVars: IntArray
        get() {
            val obj = objective ?: return emptyIntArray()
            val cached = objIntVarsCache
            if (cached != null && objIntVarsFor === obj) return cached
            val computed = computeObjectiveIntVars(obj)
            objIntVarsCache = computed
            objIntVarsFor = obj
            return computed
        }

    // Nonzero-weight Boolean variables of a LinearObjective, cached once per objective so ObjectiveSeed never scans
    // zero-weight columns on every feasible step.
    internal val objectiveBoolVars: IntArray
        get() {
            val obj = objective ?: return emptyIntArray()
            val cached = objBoolVarsCache
            if (cached != null && objBoolVarsFor === obj) return cached
            val computed = computeObjectiveBoolVars(obj)
            objBoolVarsCache = computed
            objBoolVarsFor = obj
            return computed
        }

    private fun computeObjectiveIntVars(obj: Objective): IntArray = when (obj) {
        is LinearObjective -> {
            val out = IntArrayList()
            for (v in obj.intCoefficientValues.indices) if (obj.intCoefficientValues[v] != 0L) out.add(v)
            IntArray(out.size) { out[it] }
        }

        is FunctionalObjective -> obj.leafVars.copyOf()

        is ScoredObjectiveGuide -> obj.intVars

        else -> emptyIntArray()
    }

    private fun computeObjectiveBoolVars(obj: Objective): IntArray = when (obj) {
        is LinearObjective -> {
            val out = IntArrayList()
            for (v in obj.boolWeightValues.indices) if (obj.boolWeightValues[v] != 0L) out.add(v)
            IntArray(out.size) { out[it] }
        }

        else -> emptyIntArray()
    }
}

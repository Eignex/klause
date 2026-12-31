package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

/**
 * Optimize-phase objective view of a solve: the injected [objective], the shaping [shapingLambda], and the int
 * variables the objective depends on, which structured sources sample from. Per-move delta scoring stays on
 * [LocalSearchState].
 */
class ObjectiveShaping {

    /** Objective of the running minimization, or null outside one. */
    var objective: Objective? = null
        internal set

    @InternalKlauseApi
    fun setObjective(value: Objective?) {
        objective = value
    }

    /** Pre-feasibility shaping weight on the objective; 0.0 outside minimization and under
     *  [com.eignex.klause.localsearch.CostShaping.FeasibilityFirst]. */
    var shapingLambda: Double = 0.0
        internal set

    internal var feasibilityGated: Boolean = false

    internal var proposalLeafCursor: Int = 0

    private val intVarsCache = ObjectiveVariables()
    private val boolVarsCache = ObjectiveVariables()
    private var indirectSource: Objective? = null
    private var indirectBoolVarsCache: IntArray = emptyIntArray()
    private var indirectIntVarsCache: IntArray = emptyIntArray()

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

    // Searched discrete variables that feed nonzero real terms of a LinearObjective through maintained real
    // definitions (e.g. epigraph quadratic objectives), cached once per objective.
    internal fun indirectRealObjectiveBools(state: LocalSearchState): IntArray {
        ensureIndirectCache(state)
        return indirectBoolVarsCache
    }

    internal fun indirectRealObjectiveInts(state: LocalSearchState): IntArray {
        ensureIndirectCache(state)
        return indirectIntVarsCache
    }

    private fun ensureIndirectCache(state: LocalSearchState) {
        val obj = objective
        if (indirectSource === obj) return
        indirectSource = obj
        val linear = obj as? LinearObjective
        val realDefs = state.realDefinitions
        val realOps = state.realOperators
        if (linear == null || realOps == null) {
            indirectBoolVarsCache = emptyIntArray()
            indirectIntVarsCache = emptyIntArray()
            return
        }
        val coeffs = linear.realCoefficientValues
        val limit = minOf(state.problem.numRealVars, coeffs.size)
        val bools = IntHashSet()
        val ints = IntHashSet()
        val visitedReals = IntHashSet()
        val queue = IntArrayList()
        for (r in 0 until limit) {
            if (coeffs[r] != 0.0) queue.add(r)
        }
        var head = 0
        while (head < queue.size) {
            val r = queue[head++]
            if (!visitedReals.add(r)) continue
            val defFid = realDefs?.definingFactor(r) ?: -1
            val fid = if (defFid >= 0) defFid else realOps.definingFactor(r)
            if (fid < 0) continue
            val factor = state.problem.factors[fid]
            for (b in factor.boolVars) bools.add(b)
            for (v in factor.intVars) ints.add(v)
            for (rv in factor.variables.reals) {
                if (rv != r) queue.add(rv)
            }
        }
        val boolOut = IntArrayList(bools.size)
        bools.forEach { if (!state.assumptions.isFrozenBool(it)) boolOut.add(it) }
        val intOut = IntArrayList(ints.size)
        ints.forEach { if (!state.assumptions.isFrozenInt(it) && !state.rootDomains[it].isFixed) intOut.add(it) }
        indirectBoolVarsCache = if (boolOut.size == 0) emptyIntArray() else boolOut.toIntArray()
        indirectIntVarsCache = if (intOut.size == 0) emptyIntArray() else intOut.toIntArray()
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

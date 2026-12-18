package com.eignex.klause.meta.coreguided

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.util.ExecutionControl

/** Bounded private refinement of a completed objective-query core. */
enum class CoreRefinementMode {
    /** Use the completed query's certified core. */
    NONE,

    /** Try bounded member deletion using propagation. */
    DELETION,

    /** Resolve supported conflict reasons to named assumptions. */
    REASONS,

    /** Select bounded reason projection and propagation probes automatically. */
    AUTO,
}

internal object CoreRefinement {
    fun refine(
        problem: BakedProblem,
        literals: IntArray,
        caller: Assumptions,
        cancellation: ExecutionControl,
        candidates: IntArray = literals,
        workLimit: Long = 32_768L,
        onProbe: () -> Unit = {},
        charge: (Long) -> Unit,
    ): IntArray {
        if (literals.size !in 2..32 || problem.numBoolVars.toLong() + problem.numIntVars > 4_096L ||
            problem.numFactors > 4_096 || cancellation()
        ) return literals
        val providers = problem.projectionProviders
        if (providers != null && providers != FactorProjectionProviders.Default) return literals
        var used = 0L
        fun spend(visits: Long) {
            used += visits
            charge(visits)
        }

        var buildEntries = problem.numBoolVars.toLong() + problem.numIntVars + problem.numFactors
        if (buildEntries > workLimit) return literals
        for (factor in problem.factors) {
            spend(1L)
            val size = when (factor) {
                is Clause -> factor.literals.size.toLong()
                is Cardinality -> factor.literals.size.toLong()
                is ReifiedCardinality -> factor.literals.size.toLong() + 1L
                is PseudoBoolean ->
                    if (factor.integerConstants != null) factor.literals.size.toLong() else return literals
                is ReifiedPseudoBoolean ->
                    if (factor.integerConstants != null) factor.literals.size.toLong() + 1L else return literals
                is Linear -> if (factor.isIntegerOnly && factor.integerConstants != null && !factor.isImplied) {
                    factor.vars.size.toLong() + if (factor.isEquivalent) 1L else 0L
                } else {
                    return literals
                }
                is ReifiedLinear ->
                    if (factor.integerConstants != null) factor.vars.size.toLong() + 1L else return literals
                else -> return literals
            }
            if (size > workLimit - buildEntries - used || cancellation()) return literals
            buildEntries += size
        }
        if (buildEntries >= workLimit - used || cancellation()) return literals
        var session: PropagationSession? = null
        var propagationWork: (() -> Long)? = null
        var settled = 0L
        fun settle() {
            val work = propagationWork?.invoke() ?: return
            if (work > settled) spend(work - settled)
            settled = work
        }
        val stop = ExecutionControl {
            settle()
            used >= workLimit
        } or cancellation
        val deductions = caller.deductions
        val callerSize = caller.numBools.toLong() + caller.numInts + deductions.intMinKeys.size +
            deductions.intMaxKeys.size + deductions.intHoleVarIds.size + deductions.intSetKeys.size +
            deductions.intSetValues.size
        return try {
            spend(buildEntries)
            session = PropagationSession(PropagationProblem(problem), stop, propagationCancelFloor = 0,
                onPropagationWork = { propagationWork = it })
            var current = literals
            for (literal in candidates) {
                if (stop()) return literals
                if (current.size == 1) break
                val trialWork = current.size + callerSize
                if (trialWork >= workLimit - used) return literals
                spend(trialWork)
                val trial = current.filter { it != literal }.toIntArray()
                val pins = Assumptions(bools = trial.associate { Lit.variable(it) to !Lit.isPositive(it) })
                // Caller conditions belong to every refutation, including those with private cost selectors.
                onProbe()
                val result = session.seed(pins.mergedWith(caller))
                if (session.fixpointCancelled || stop()) return literals
                if (result is PropagationResult.Unsat) current = trial
            }
            current
        } finally {
            session?.releaseRetainedState()
            settle()
        }
    }
}

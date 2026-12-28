package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.numbers.saturatedDistance
import com.eignex.util.numbers.saturatedMul
import com.eignex.util.numbers.saturatedSub
import kotlin.random.Random

// Regret is the spread of a variable's objective contribution: `|w|` for a bool, `|c|·(hi − lo)` for an
// int. When every remaining regret is 0, `base` decides.
internal class MaxRegret(private val objective: LinearObjective, private val base: VariableSelector = SmallestDomain) :
    VariableSelector,
    SelectorConfigKeyed,
    SelectorNeeds {

    override val needsConflictFactors: Boolean get() = base.needsConflictFactors()
    override val needsPropagationImplied: Boolean get() = base.needsPropagationImplied()

    override fun fresh() = MaxRegret(objective, base.fresh())

    override fun configKey(): Any = listOf("MaxRegret", objective, base.configKey())

    override fun pick(session: PropagationSession, rng: Random): VarRef? = session.highestOpenVariable(
        minScore = 1L,
        boolScore = { v ->
            val w = if (v < objective.boolWeightValues.size) objective.boolWeightValues[v] else 0L
            saturatedDistance(w, 0L)
        },
        intScore = { v ->
            val d = session.intDomain(v)
            val c = if (v < objective.intCoefficientValues.size) objective.intCoefficientValues[v] else 0L
            saturatedMul(saturatedDistance(c, 0L), saturatedSub(d.max, d.min))
        },
    ) ?: base.pick(session, rng)

    override fun onConflict(varRef: VarRef) = base.onConflict(varRef)
    override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) = base.onConflict(varRef, unsat)
    override fun onCommit(varRef: VarRef) = base.onCommit(varRef)
    override fun onPropagation(implied: PropagationResult.Implied) = base.onPropagation(implied)
    override fun onRestart() = base.onRestart()
    override fun onSolution(snapshot: Sample) = base.onSolution(snapshot)
    override val tracksUnassign: Boolean get() = base.tracksUnassign
    override fun onUnassign(varRef: VarRef) = base.onUnassign(varRef)
}

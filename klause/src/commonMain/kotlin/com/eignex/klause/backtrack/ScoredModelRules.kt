package com.eignex.klause.backtrack

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.BoundedObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveBox
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.ScopedObjective
import com.eignex.klause.solver.objective.SelectiveObjective
import com.eignex.klause.solver.search.AssembledSearchModel

// How a CpSatisfactionTraversal treats its models and nodes while it minimizes a caller-scored objective: it values
// each completed model, names the columns the model's nogood excludes and prunes by the objective's own bound. Every
// exclusion rests on the incumbent, so the traversal withholds its session's clauses from peers.
internal class ScoredModelRules(
    private val problem: BakedProblem,
    objective: Objective,
    private val params: BacktrackParams,
) {
    private val scorer = ObjectiveScorer(objective)
    private val selective = objective as? SelectiveObjective
    private val bounded = objective as? BoundedObjective
    private val support = (objective as? ScopedObjective)?.support?.also { named ->
        require(named.boolIds.all { it in 0 until problem.numBoolVars } &&
            named.intIds.all { it in 0 until problem.numIntVars } &&
            named.realIds.all { it in 0 until problem.numRealVars }) { "objective support names an unknown variable" }
    }

    // Columns that fix the score on their own; null when the score may read a real or any column.
    private val scoredBools = support?.takeIf { it.realIds.isEmpty() }?.boolIds?.distinct()
    private val scoredInts = support?.takeIf { it.realIds.isEmpty() }?.intIds?.distinct()
    private val scoreReadsReals = problem.numRealVars > 0 && scoredBools == null

    // The last model whose equals on the scored columns can all be excluded with it. Held by identity, so a model that
    // was never valued, or was rejected, loses its exact assignment only.
    private var interchangeable: AssembledSearchModel? = null

    var incumbent: Sample? = null
        private set
    var incumbentScore = Double.POSITIVE_INFINITY
        private set
    var sawModel = false
        private set

    // A model whose discrete assignment has other real completions that could still improve or be admitted. Its
    // assignment is excluded all the same, so exhaustion proves nothing.
    var hasOpenLeaf = false
        private set

    var appliedOptimalityGap = false
        private set
    var gapFloor = Double.POSITIVE_INFINITY
        private set

    fun externalCutoff(): Double = params.objectiveBoundSupplier?.invoke() ?: Double.POSITIVE_INFINITY

    // NaN when the external cutoff is, which then neither admits a model nor prunes a node.
    private fun cutoff(): Double = minOf(incumbentScore, externalCutoff())

    // Whether [model], completed as [sample], becomes the new incumbent.
    fun improves(model: AssembledSearchModel, sample: Sample): Boolean {
        sawModel = true
        val score = scorer.incumbentScore(sample)
        // Admission may read any column, so only the score's own refusals extend to the model's equals.
        val rejected = score == null && selective?.admits(sample) == false
        interchangeable = model.takeUnless { rejected }
        if (scoreReadsReals || (rejected && problem.numRealVars > 0)) hasOpenLeaf = true
        if (score == null || !(score < cutoff())) return false
        incumbent = sample
        incumbentScore = score
        return true
    }

    // The clause excluding a consumed model, or null for its exact assignment. Models that agree on the scored
    // columns score equally, and the incumbent only improves, so none of them can replace it.
    fun nogood(model: AssembledSearchModel, session: PropagationSession, sample: Sample): IntArray? {
        if (model !== interchangeable) return null
        val bools = scoredBools ?: return null
        val ints = scoredInts ?: return null
        return IntArray(bools.size + ints.size) {
            if (it < bools.size) {
                Lit.make(bools[it], !sample.boolValue(bools[it]))
            } else {
                val variable = ints[it - bools.size]
                session.equalityLit(variable, sample.intValue(variable), positive = false)
            }
        }
    }

    // Whether no point the session's domains leave can strictly improve, or improve past the optimality gap.
    fun prunes(session: PropagationSession): Boolean {
        val bounded = bounded ?: return false
        val best = cutoff()
        if (best.isNaN() || best == Double.POSITIVE_INFINITY) return false
        val bound = bounded.lowerBound(SessionBox(session))
        if (bound.isNaN()) return false
        val gap = params.optimalityGap
        val proved = gap?.proved(bound) ?: bound
        if (proved < (gap?.cutoff(best) ?: best)) return false
        if (proved < best) {
            appliedOptimalityGap = true
            gapFloor = minOf(gapFloor, proved)
        }
        return true
    }

    // Real columns are completed at leaves, so a node leaves them their declared bounds.
    private inner class SessionBox(private val session: PropagationSession) : ObjectiveBox {
        override fun boolValue(variable: Int): Boolean? = session.boolValue(variable)
        override fun intLowerBound(variable: Int): Long = session.intDomain(variable).min
        override fun intUpperBound(variable: Int): Long = session.intDomain(variable).max
        override fun realLowerBound(variable: Int): Double = problem.realLower[variable]
        override fun realUpperBound(variable: Int): Double = problem.realUpper[variable]
    }
}

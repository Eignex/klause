package com.eignex.klause.backtrack.selector

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.VarRef
import com.eignex.kumulant.bandit.contextual.RegressionContextualBandit
import com.eignex.kumulant.bandit.contextual.RegressionContextualSpec
import com.eignex.kumulant.bandit.materialize
import com.eignex.kumulant.core.Concurrency
import com.eignex.kumulant.schema.spec.BayesianRegression
import com.eignex.kumulant.stat.regression.glm.LinUcb
import com.eignex.util.linalg.DenseVector
import kotlin.math.ln
import kotlin.math.min
import kotlin.random.Random

/**
 * Contextual-bandit variable heuristic: a [RegressionContextualBandit] (LinUCB over a Bayesian
 * linear-regression posterior; Li, Chu, Langford and Schapire, "A contextual-bandit approach to personalized
 * news article recommendation", WWW 2010, https://doi.org/10.1145/1772690.1772758) learns, per session, a
 * value function over per-variable branching features and picks the highest-scoring unassigned variable.
 *
 * At most [scoreCap] candidates are scored per decision, smallest domains first. A branch is rewarded at
 * the next decision: 1.0 if it led straight to a conflict, else its propagation squashed into `[0, 1)`.
 */
class RegressionVariableSelector private constructor(
    private val newBandit: () -> RegressionContextualBandit<*>,
    private val scoreCap: Int,
    private val propSquash: Double = BacktrackTuning.DEFAULT.regressionPropSquash,
    private val activityDecay: Double = BacktrackTuning.DEFAULT.regressionActivityDecay,
) : VariableSelector {

    private val bandit: RegressionContextualBandit<*> = newBandit()

    /** A fresh selector with the same config and an unlearned bandit. */
    override fun fresh() = RegressionVariableSelector(newBandit, scoreCap, propSquash, activityDecay)

    internal fun withTuning(tuning: BacktrackTuning): RegressionVariableSelector = RegressionVariableSelector(
        newBandit,
        scoreCap,
        tuning.regressionPropSquash,
        tuning.regressionActivityDecay,
    )

    // The previous decision, rewarded at the next pick once its outcome is observable.
    private var pendingFeatures: DoubleArray? = null
    private var pendingPropCount: Long = 0L
    private var conflictSincePick: Boolean = false

    // Self-maintained activity and last-conflict step, since the engine exposes neither to a heuristic.
    // As features they let the linear model express VSIDS and last-conflict as well as fail-first.
    // Slots: bools first, then ints offset by numBoolVars.
    private var activity: DoubleArray? = null
    private var lastConflict: LongArray? = null
    private var numBoolVars: Int = 0
    private var numIntVars: Int = 0
    private var conflicts: Long = 0L
    private var bumpInc: Double = 1.0
    private var maxActivity: Double = 1.0

    // Instance-relative scales so the unbounded structural features land in ~[0, 1].
    private var degreeScale: Double = 1.0
    private var lnDomScale: Double = 1.0
    private var depthScale: Double = 1.0

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        ensureState(session)
        rewardPending(session)

        val candidates = collectCandidates(session)
        if (candidates.isEmpty()) {
            pendingFeatures = null
            return null
        }
        var best: VarRef? = null
        var bestFeatures: DoubleArray? = null
        var bestScore = Double.NEGATIVE_INFINITY
        for (c in candidates) {
            val f = features(session, c)
            val score = bandit.evaluate(0, DenseVector.wrap(f))
            if (score.isFinite() && score > bestScore) {
                bestScore = score
                best = c.ref
                bestFeatures = f
            }
        }
        if (best == null) {
            best = candidates[0].ref
            bestFeatures = null
        }
        pendingFeatures = bestFeatures
        pendingPropCount = session.propagationCount
        conflictSincePick = false
        return best
    }

    private fun rewardPending(session: PropagationSession) {
        val f = pendingFeatures ?: return
        val reward = if (conflictSincePick) {
            1.0
        } else {
            val delta = (session.propagationCount - pendingPropCount).coerceAtLeast(0L).toDouble()
            (delta / (delta + propSquash)).coerceIn(0.0, 1.0)
        }
        bandit.update(0, DenseVector.wrap(f), reward, 1.0)
        pendingFeatures = null
    }

    private class Candidate(val ref: VarRef, val domSize: Long)

    private fun collectCandidates(session: PropagationSession): List<Candidate> {
        val all = ArrayList<Candidate>()
        session.forEachOpenVariable(
            onBool = { all.add(Candidate(VarRef.Bool(it), 2L)) },
            onInt = {
                val size = session.intDomain(it).valueCount.coerceAtLeast(1L)
                all.add(Candidate(VarRef.IntVar(it), size))
            },
        )
        if (all.size <= scoreCap) return all
        return all.sortedBy { it.domSize }.subList(0, scoreCap)
    }

    private fun features(session: PropagationSession, c: Candidate): DoubleArray {
        val problem = session.problem
        val isBool = c.ref is VarRef.Bool
        val degree = if (isBool) {
            if (c.ref.varId < problem.numBoolVars) session.projection.boolOccurrenceCount(c.ref.varId) else 0
        } else {
            session.projection.intOccurrences[c.ref.varId].size
        }
        val slot = if (isBool) c.ref.varId else numBoolVars + c.ref.varId
        val act = if (maxActivity > 0.0) checkNotNull(activity)[slot] / maxActivity else 0.0
        val lc = checkNotNull(lastConflict)[slot]
        val recency = if (lc < 0L) 0.0 else 1.0 / (1.0 + (conflicts - lc))
        val domSize = c.domSize.toDouble()
        return doubleArrayOf(
            1.0 / domSize,
            ln(domSize + 1.0) / lnDomScale,
            min(degree / degreeScale, 1.0),
            min(session.decisionLevel / depthScale, 1.0),
            if (isBool) 1.0 else 0.0,
            act,
            recency,
        )
    }

    internal fun growBoolVars(newBoolVars: Int) {
        val act = activity ?: return
        val lc = lastConflict ?: return
        if (newBoolVars <= numBoolVars || numIntVars != 0) return
        if (newBoolVars > act.size) {
            val nextCap = maxOf(newBoolVars, act.size * 2)
            activity = act.copyOf(nextCap)
            val grownLc = LongArray(nextCap) { -1L }
            lc.copyInto(grownLc, endIndex = numBoolVars)
            lastConflict = grownLc
        }
        numBoolVars = newBoolVars
        depthScale = maxOf(1, numBoolVars).toDouble()
    }

    // Problem size is unknown at construction, so state is sized on the first pick.
    private fun ensureState(session: PropagationSession) {
        if (activity != null) {
            if (session.problem.numIntVars == 0 && session.numBoolVars > numBoolVars) {
                growBoolVars(session.numBoolVars)
            }
            return
        }
        val problem = session.problem
        numBoolVars = session.numBoolVars
        numIntVars = problem.numIntVars
        val n = numBoolVars + numIntVars
        activity = DoubleArray(n)
        lastConflict = LongArray(n) { -1L }
        var maxDegree = 1
        for (v in 0 until problem.numBoolVars) maxDegree = maxOf(maxDegree, session.projection.boolOccurrenceCount(v))
        for (v in 0 until problem.numIntVars) maxDegree = maxOf(maxDegree, session.projection.intOccurrences[v].size)
        degreeScale = maxDegree.toDouble()
        var maxDom = 2L
        for (v in 0 until problem.numIntVars) {
            maxDom = maxOf(maxDom, session.rootIntDomain(v).valueCount)
        }
        lnDomScale = ln(maxDom.toDouble() + 1.0)
        depthScale = maxOf(1, n).toDouble()
    }

    // Growing the increment decays every prior activity without an O(n) pass.
    private fun bumpConflict(boolVars: IntArray, intVars: IntArray) {
        val act = activity ?: return
        val lc = lastConflict ?: return
        conflicts++
        for (v in boolVars) bump(act, lc, v)
        for (v in intVars) bump(act, lc, numBoolVars + v)
        bumpInc /= activityDecay
        if (bumpInc > REGRESSION_RESCALE_THRESHOLD || maxActivity > REGRESSION_RESCALE_THRESHOLD) {
            val scale = maxOf(REGRESSION_RESCALE_THRESHOLD, bumpInc, maxActivity)
            if (!scale.isFinite()) {
                act.fill(0.0)
                maxActivity = 1.0
                bumpInc = 1.0
            } else {
                var newMax = 0.0
                for (i in act.indices) {
                    val scaled = act[i] / scale
                    act[i] = scaled
                    newMax = maxOf(newMax, scaled)
                }
                maxActivity = if (newMax > 0.0) newMax else 1.0
                bumpInc /= scale
            }
        }
    }

    private fun bump(act: DoubleArray, lc: LongArray, slot: Int) {
        if (slot !in 0 until (numBoolVars + numIntVars)) return
        act[slot] += bumpInc
        if (act[slot] > maxActivity) maxActivity = act[slot]
        lc[slot] = conflicts
    }

    override fun onConflict(varRef: VarRef) {
        conflictSincePick = true
    }

    override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) {
        conflictSincePick = true
        bumpConflict(unsat.conflictBools, unsat.conflictInts)
    }

    override fun onPropagation(implied: PropagationResult.Implied) = Unit

    override fun onRestart() {
        pendingFeatures = null
        conflictSincePick = false
    }

    override fun onSolution(snapshot: Sample) = Unit

    /** Feature-vector size and the [linUcb] factory. */
    companion object {
        /** Number of per-variable features in the LinUCB context vector. */
        const val FEATURE_SIZE: Int = 7

        /**
         * Build a LinUCB-backed variable heuristic. [exploration] scales the upper-confidence term,
         * [priorVariance] the Bayesian prior, and [scoreCap] the per-decision candidate budget.
         */
        fun linUcb(
            seed: Long = 0L,
            exploration: Double = 1.0,
            priorVariance: Double = 1.0,
            scoreCap: Int = 64,
        ): RegressionVariableSelector {
            val newBandit = {
                val regression = BayesianRegression(FEATURE_SIZE, priorVariance)
                val spec = RegressionContextualSpec(1, regression, LinUcb, exploration, regression)
                spec.materialize(Random(seed), Concurrency.None)
            }
            return RegressionVariableSelector(newBandit, scoreCap)
        }
    }
}

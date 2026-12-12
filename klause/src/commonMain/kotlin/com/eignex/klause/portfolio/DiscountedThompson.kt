package com.eignex.klause.portfolio

import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.kumulant.bandit.univariate.BetaBernoulliTS
import com.eignex.kumulant.bandit.univariate.MultiArmedBandit
import com.eignex.kumulant.core.StatState
import com.eignex.kumulant.stat.summary.BernoulliSumResult
import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable
import kotlin.math.pow
import kotlin.random.Random

// State of a [DiscountedThompson]: the inner bandit state and the faded evidence choose rebuilds its arms from.
@Serializable
@SerialName("DiscountedThompsonState")
internal data class DiscountedThompsonState(
    val inner: StatState,
    val successes: List<Double>,
    val trials: List<Double>,
) : StatState

// Beta-Bernoulli Thompson sampling whose evidence fades with the segments the pool runs. Thompson sampling has
// no fixed exploration share for a bad arm to tax the run with. Each update is weighted by the share of its
// slice the segment spent, so a segment cut short counts as less evidence. Before every update all evidence
// decays by `2^(-weight / halfLife)`, so an arm that stops paying loses the schedule and an arm written off
// early gets a fresh look. Rewards are Bernoulli success probabilities and must lie in `[0, 1]`.
//
// Thompson sampling: W. R. Thompson, "On the likelihood that one unknown probability exceeds another in view of the
// evidence of two samples", Biometrika 25(3-4), 1933, https://doi.org/10.1093/biomet/25.3-4.285. Discounting the
// Beta evidence follows V. Raj, S. Kalyani, "Taming non-stationary bandits: a Bayesian approach", 2017,
// https://arxiv.org/abs/1707.09727.
internal class DiscountedThompson(
    override val nbrArms: Int,
    override val random: Random,
    // Full segments after which an observation counts half as much.
    private val halfLife: Double,
) : UnivariateBandit {
    init {
        require(halfLife > 0.0) { "halfLife must be > 0" }
    }

    private val inner = MultiArmedBandit(nbrArms, BetaBernoulliTS(PRIOR, PRIOR), random)
    private val successes = DoubleArray(nbrArms)
    private val trials = DoubleArray(nbrArms)
    private var selectorDirty = false

    override fun choose(): Int {
        if (selectorDirty) {
            for (arm in 0 until nbrArms) {
                val stat = inner.armStat(arm)
                stat.reset()
                stat.merge(BernoulliSumResult(PRIOR + successes[arm], 2 * PRIOR + trials[arm]), 0L)
            }
            selectorDirty = false
        }
        return inner.choose()
    }

    override fun update(armIndex: Int, value: Double, weight: Double) {
        fade(2.0.pow(-weight / halfLife))
        inner.update(armIndex, value, weight)
        if (weight > 0.0 && weight.isFinite()) {
            trials[armIndex] += weight
            successes[armIndex] += value * weight
        }
    }

    override fun reset() {
        inner.reset()
        successes.fill(0.0)
        trials.fill(0.0)
        selectorDirty = false
    }

    override fun exportState(): StatState =
        DiscountedThompsonState(inner.exportState(), successes.toList(), trials.toList())

    override fun validateState(state: StatState) {
        require(state is DiscountedThompsonState) {
            "DiscountedThompson cannot restore ${state::class.simpleName}; expected DiscountedThompsonState"
        }
        require(state.successes.size == nbrArms && state.trials.size == nbrArms) {
            "state has ${state.successes.size} successes and ${state.trials.size} trials for $nbrArms arms"
        }
        inner.validateState(state.inner)
    }

    override fun restoreState(state: StatState) {
        validateState(state)
        val restored = state as DiscountedThompsonState
        inner.restoreState(restored.inner)
        for (arm in 0 until nbrArms) {
            successes[arm] = restored.successes[arm]
            trials[arm] = restored.trials[arm]
        }
        selectorDirty = true
    }

    fun chooseAmong(
        arms: Collection<Int>,
        observe: ((arm: Int, success: Double, failure: Double, draw: Double) -> Unit)? = null,
    ): Int {
        require(arms.isNotEmpty()) { "no arm to choose among" }
        return arms.maxBy {
            require(it in successes.indices) { "arm index out of bounds" }
            val success = PRIOR + successes[it]
            val failure = 2 * PRIOR + trials[it] - success
            val draw = random.nextBeta(success, failure)
            observe?.invoke(it, success, failure, draw)
            draw
        }
    }

    // Keeps the retained share of every arm's evidence; the prior is untouched.
    fun fade(retained: Double) {
        require(retained in 0.0..1.0) { "retained must be in [0, 1]" }
        if (retained == 1.0) return
        // Preserve the prior subtraction and rounding of the accumulator's snapshot and merge.
        for (arm in 0 until nbrArms) {
            val success = PRIOR + successes[arm]
            val total = 2 * PRIOR + trials[arm]
            successes[arm] = (PRIOR + (success - PRIOR) * retained) - PRIOR
            trials[arm] = (2 * PRIOR + (total - 2 * PRIOR) * retained) - 2 * PRIOR
        }
        selectorDirty = true
    }

    private companion object {
        // Beta(1, 1): uniform, so an arm with no evidence is as likely as any to be the best.
        const val PRIOR = 1.0
    }
}

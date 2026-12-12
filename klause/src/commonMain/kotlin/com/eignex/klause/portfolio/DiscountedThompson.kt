package com.eignex.klause.portfolio

import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.kumulant.core.StatState
import com.eignex.util.arrays.argMaxOf
import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable
import kotlin.math.pow
import kotlin.random.Random
import com.eignex.util.random.nextBeta as nextDistributionBeta

// Legacy snapshots carried total trials and the unrestricted sampler's derived state.
@Serializable
@SerialName("DiscountedThompsonState")
internal data class DiscountedThompsonState(
    val inner: StatState? = null,
    val successes: List<Double>,
    val trials: List<Double>? = null,
    val failures: List<Double>? = null,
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
        require(nbrArms > 0) { "At least one arm is required" }
        require(halfLife > 0.0) { "halfLife must be > 0" }
    }

    private val successes = DoubleArray(nbrArms)
    private val failures = DoubleArray(nbrArms)

    override fun choose(): Int = argMaxOf(nbrArms) { arm ->
        random.nextDistributionBeta(PRIOR + successes[arm], PRIOR + failures[arm])
    }

    override fun update(armIndex: Int, value: Double, weight: Double) {
        require(armIndex in successes.indices) { "arm index out of bounds" }
        require(value in 0.0..1.0) { "Reward must be in [0, 1]" }
        require(weight.isFinite() && weight >= 0.0) { "Weight must be finite and nonnegative" }
        fade(2.0.pow(-weight / halfLife))
        successes[armIndex] += value * weight
        failures[armIndex] += (1.0 - value) * weight
    }

    override fun reset() {
        successes.fill(0.0)
        failures.fill(0.0)
    }

    override fun exportState(): StatState =
        DiscountedThompsonState(successes = successes.toList(), failures = failures.toList())

    override fun validateState(state: StatState) {
        require(state is DiscountedThompsonState) { "Expected a discounted Thompson state" }
        val remaining = state.failures ?: state.trials
        require(state.successes.size == nbrArms && remaining?.size == nbrArms)
        require(state.successes.all { it.isFinite() && it >= 0.0 } &&
            remaining.all { it.isFinite() && it >= 0.0 })
    }

    override fun restoreState(state: StatState) {
        validateState(state)
        val restored = state as DiscountedThompsonState
        for (arm in successes.indices) {
            successes[arm] = restored.successes[arm]
            failures[arm] = restored.failures?.get(arm)
                ?: (requireNotNull(restored.trials)[arm] - successes[arm]).coerceAtLeast(0.0)
        }
    }

    fun chooseAmong(arms: Collection<Int>): Int {
        require(arms.isNotEmpty()) { "no arm to choose among" }
        return arms.maxBy { arm ->
            require(arm in successes.indices) { "arm index out of bounds" }
            random.nextBeta(PRIOR + successes[arm], PRIOR + failures[arm])
        }
    }

    // The priors go on after discounting so rounded prior-plus-count totals cannot invent failure evidence.
    fun fade(retained: Double) {
        require(retained in 0.0..1.0) { "retained must be in [0, 1]" }
        if (retained == 1.0) return
        for (arm in successes.indices) {
            successes[arm] *= retained
            failures[arm] *= retained
        }
    }

    private companion object {
        // Beta(1, 1): uniform, so an arm with no evidence is as likely as any to be the best.
        const val PRIOR = 1.0
    }
}

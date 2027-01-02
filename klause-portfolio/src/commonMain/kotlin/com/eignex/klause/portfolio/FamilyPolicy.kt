package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import kotlin.math.ln
import kotlin.math.pow
import kotlin.math.sqrt
import kotlin.random.Random

// observable says whether a segment that shows no progress is evidence against the family: a local-search or
// LNS arm's whole state is visible, so a segment that lowers no violation and improves no incumbent is a
// plateau; a backtrack arm can be closing in on a proof while showing nothing.
@InternalKlauseApi
enum class ArmFamily(val observable: Boolean) {
    Backtrack(observable = false),

    LocalSearch(observable = true),

    // Its bootstrap competes within LocalSearch.
    Lns(observable = true),
}

@InternalKlauseApi
val ExecutionStrategy.family: ArmFamily
    get() = when (this) {
        ExecutionStrategy.COMPLETE -> ArmFamily.Backtrack
        ExecutionStrategy.LOCAL_SEARCH -> ArmFamily.LocalSearch
        ExecutionStrategy.ALNS -> ArmFamily.Lns
        ExecutionStrategy.MIXED -> error("admission supplies participating arms")
    }

@InternalKlauseApi
val ExecutionStrategy.labelPrefix: String
    get() = when (this) {
        ExecutionStrategy.COMPLETE -> "bt"
        ExecutionStrategy.LOCAL_SEARCH -> "ls"
        ExecutionStrategy.ALNS -> "alns"
        ExecutionStrategy.MIXED -> error("admission supplies participating arms")
    }

// Beta pseudo-counts per family by model class. They stay under the fading evidence for the whole run, so a
// class leans its families without ever shutting one out.
internal class FamilyPrior(private val successes: DoubleArray, private val failures: DoubleArray) {
    init {
        require(successes.size == ArmFamily.entries.size && failures.size == ArmFamily.entries.size)
        require(successes.all { it > 0.0 } && failures.all { it > 0.0 }) { "Beta pseudo-counts must be positive" }
    }

    fun successes(family: ArmFamily): Double = successes[family.ordinal]

    fun failures(family: ArmFamily): Double = failures[family.ordinal]

    companion object {
        val UNIFORM = FamilyPrior(
            DoubleArray(ArmFamily.entries.size) { FAMILY_NEUTRAL_ODDS },
            DoubleArray(ArmFamily.entries.size) { FAMILY_NEUTRAL_ODDS },
        )

        // Complete search leads on pseudo-Boolean models, where cutting planes and clause learning carry the
        // proof, and on continuous and open models, where the relaxation or the theory decides. Local search leads
        // on a finite satisfaction model, where its first solution ends the run. Clausal and mixed-integer models
        // start evenly to balance solution discovery and proof search.
        fun of(profile: ProblemProfile): FamilyPrior = when (profile.problemClass) {
            ProblemClass.Sat, ProblemClass.MixedInteger -> UNIFORM
            ProblemClass.PseudoBoolean -> leaning(backtrack = FAMILY_FAVOURED_ODDS, localSearch = FAMILY_LEAN_ODDS)
            ProblemClass.FiniteCp -> if (profile.optimizing) UNIFORM else leaning(localSearch = FAMILY_LEAN_ODDS)
            ProblemClass.Continuous -> leaning(backtrack = FAMILY_FAVOURED_ODDS, localSearch = 1.0 / FAMILY_LEAN_ODDS)
            ProblemClass.Open -> leaning(backtrack = FAMILY_FAVOURED_ODDS, localSearch = FAMILY_LEAN_ODDS)
        }

        // Each family's prior odds of success to failure; a lean below one counts as failures against it.
        private fun leaning(
            backtrack: Double = FAMILY_NEUTRAL_ODDS,
            localSearch: Double = FAMILY_NEUTRAL_ODDS,
            lns: Double = FAMILY_NEUTRAL_ODDS,
        ) = listOf(backtrack, localSearch, lns).let { odds ->
            FamilyPrior(
                DoubleArray(odds.size) { maxOf(odds[it], FAMILY_NEUTRAL_ODDS) },
                DoubleArray(odds.size) { maxOf(1.0 / odds[it], FAMILY_NEUTRAL_ODDS) },
            )
        }
    }
}

// Thompson sampling over families, so the time each family gets does not depend on how many arms it has: another
// local-search variant splits the local-search share instead of taking one from backtrack.
//
// Evidence fades over halfLife segments, short enough that a local search stuck on a plateau hands the time to
// the complete search within a few segments and wins it back as soon as it improves again.
internal class FamilyPolicy(
    private val random: Random,
    private val prior: FamilyPrior = FamilyPrior.UNIFORM,
    private val halfLife: Double = FAMILY_HALF_LIFE,
) {
    private val successes = DoubleArray(ArmFamily.entries.size)
    private val failures = DoubleArray(ArmFamily.entries.size)

    fun choose(eligible: Collection<ArmFamily>): ArmFamily {
        require(eligible.isNotEmpty()) { "no eligible family" }
        return eligible.maxBy {
            random.nextBeta(prior.successes(it) + successes[it.ordinal], prior.failures(it) + failures[it.ordinal])
        }
    }

    fun fade(retention: Double) {
        require(retention in 0.0..1.0) { "family retention must be in [0, 1]" }
        for (i in successes.indices) {
            successes[i] *= retention
            failures[i] *= retention
        }
    }

    // Observable families update both successes and failures on every recorded segment so pre-incumbent
    // progress cannot accumulate without matching failure evidence. Complete search is unobservable before an
    // incumbent (plateau == false), so its segments supply no family evidence and do not fade peer evidence;
    // once plateau is set, its progress counts and an explicit reward prices zero-yield segments of every
    // family. weight scales fading and evidence by paid exposure.
    fun record(family: ArmFamily, progressed: Boolean, plateau: Boolean,
        reward: Double? = null, weight: Double = 1.0) {
        require(reward == null || reward in 0.0..1.0) { "family reward must be in [0, 1]" }
        require(weight.isFinite() && weight >= 0.0) { "family evidence weight must be finite and nonnegative" }
        if (weight == 0.0) return
        val recordsSuccess = plateau || family.observable
        val recordsFailure = family.observable || (plateau && (progressed || reward != null))
        if (!recordsSuccess && !recordsFailure) return
        val success = reward ?: if (progressed) 1.0 else 0.0
        val unitRetention = 2.0.pow(-1.0 / halfLife)
        val retained = if (weight == 1.0) unitRetention else 2.0.pow(-weight / halfLife)
        // Equal paid exposure supplies the same evidence when split across segments.
        val evidence = (1.0 - retained) / (1.0 - unitRetention)
        for (i in successes.indices) {
            successes[i] *= retained
            failures[i] *= retained
        }
        if (recordsSuccess) successes[family.ordinal] += success * evidence
        if (recordsFailure) failures[family.ordinal] += (1.0 - success) * evidence
    }
}

internal fun Random.nextBeta(alpha: Double, beta: Double): Double {
    val x = nextGamma(alpha)
    val y = nextGamma(beta)
    return if (x + y > 0.0) x / (x + y) else 0.5
}

// G. Marsaglia, W. W. Tsang, "A simple method for generating gamma variables", ACM TOMS 26(3), 2000,
// https://doi.org/10.1145/358407.358414. A shape below one is boosted by one and scaled back by u^(1/shape).
private fun Random.nextGamma(shape: Double): Double {
    if (shape < 1.0) return nextGamma(shape + 1.0) * nextDouble().pow(1.0 / shape)
    val d = shape - 1.0 / 3.0
    val c = 1.0 / sqrt(9.0 * d)
    while (true) {
        val x = nextGaussian()
        val v = (1.0 + c * x).pow(3)
        if (v <= 0.0) continue
        val u = nextDouble()
        if (ln(u) < 0.5 * x * x + d - d * v + d * ln(v)) return d * v
    }
}

// G. E. P. Box, M. E. Muller, "A note on the generation of random normal deviates", Ann. Math. Statist. 29(2),
// 1958, https://doi.org/10.1214/aoms/1177706645.
private fun Random.nextGaussian(): Double {
    val u = 1.0 - nextDouble()
    val v = nextDouble()
    return sqrt(-2.0 * ln(u)) * kotlin.math.cos(2.0 * kotlin.math.PI * v)
}

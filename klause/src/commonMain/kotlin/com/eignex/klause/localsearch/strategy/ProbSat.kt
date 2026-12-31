package com.eignex.klause.localsearch.strategy

import com.eignex.klause.localsearch.TabuFilter
import com.eignex.klause.localsearch.acceptance.AcceptanceRule
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.ViolatedRepairs
import com.eignex.klause.localsearch.schedule.BanditNoiseController
import com.eignex.klause.localsearch.schedule.ScheduleBundle
import com.eignex.klause.localsearch.scoring.MoveScoring

/**
 * probSAT factory (A. Balint, U. Schöning, "Choosing probability distributions for stochastic local
 * search and the role of make versus break", SAT 2012, https://doi.org/10.1007/978-3-642-31612-8_3).
 * `ProbSat(...)` builds the fixed-`cb` recipe; [bandit] builds the variant whose break
 * exponent is steered each pick by a bandit schedule on the schedule axis.
 */
object ProbSat {
    /** Fixed-`cb` probSAT recipe. */
    operator fun invoke(
        cb: Double = 2.06,
        eps: Double = 1.0,
        tabu: TabuFilter = TabuFilter(tenure = 10),
    ): SourceDrivenStrategy = recipe(AcceptanceRule.ProbSat(cb, eps), tabu)

    /**
     * Bandit-adaptive probSAT: the break-exponent schedule is driven by a [BanditNoiseController] — a
     * kumulant UCB1 bandit over aggressive/moderate/patient bump-on-stall profiles — instead of a
     * single fixed noise schedule. The bandit learns per session which profile suits the instance.
     */
    fun bandit(
        baselineCb: Double = 2.06,
        eps: Double = 1.0,
        tabu: TabuFilter = TabuFilter(tenure = 10),
        seed: Long = 0L,
    ): SourceDrivenStrategy = recipe(
        AcceptanceRule.ProbSat(baselineCb, eps),
        tabu,
        ScheduleBundle(noise = BanditNoiseController.default(baseline = 0.0, seed = seed)),
    )

    // Repairs one uniformly random violated factor per step, selected by break score.
    private fun recipe(
        acceptance: AcceptanceRule,
        tabu: TabuFilter,
        schedule: ScheduleBundle = ScheduleBundle(),
    ) = SourceDrivenStrategy(
        sources = listOf(ConfiguredSource(ViolatedRepairs.SINGLE)),
        scoring = MoveScoring.Break,
        acceptance = acceptance,
        schedule = schedule,
        tabu = tabu,
        feasibleDescent = FeasibleDescent.RatchetAsConstraint,
    )
}

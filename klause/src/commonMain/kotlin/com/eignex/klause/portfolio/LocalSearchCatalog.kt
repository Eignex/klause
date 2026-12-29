package com.eignex.klause.portfolio

import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.AcceptanceCriterion
import com.eignex.klause.localsearch.AspirationCriterion
import com.eignex.klause.localsearch.CONTINUOUS_POLISH_BASIN_CADENCE
import com.eignex.klause.localsearch.FixedCadenceRestart
import com.eignex.klause.localsearch.IteratedLocalSearchRestart
import com.eignex.klause.localsearch.PerturbationKind
import com.eignex.klause.localsearch.RestartPolicy
import com.eignex.klause.localsearch.TabuFilter
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.ContinuousManifoldDescent
import com.eignex.klause.localsearch.movesource.ContinuousPolish
import com.eignex.klause.localsearch.strategy.Cbls
import com.eignex.klause.localsearch.strategy.FeasibilityJump
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.localsearch.strategy.ProbSat
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.util.ArmCatalog

/**
 * Catalog of local-search arm recipes, keyed by label, with a credit-ranked order per [Kind]. Every accessor
 * builds fresh recipes: strategies carry mutable per-search state, so sharing one across workers is a data race.
 */
object LocalSearchCatalog {
    private fun cblsTabu() = TabuFilter(tenure = 10, aspiration = AspirationCriterion.OrImproving)

    private fun ilsBasin() = IteratedLocalSearchRestart(
        populationSize = 3,
        crossoverRate = 0.25,
        perturbationKind = PerturbationKind.BasinHopping,
        acceptance = AcceptanceCriterion.Improving,
    )

    private fun SourceDrivenStrategy.withRestart(restart: RestartPolicy): SourceDrivenStrategy =
        copy(schedule = schedule.copy(restart = restart))

    private fun SourceDrivenStrategy.withContinuousSources(polishCadence: Int = 0): SourceDrivenStrategy =
        copy(
            sources = sources + listOf(
                ConfiguredSource(ContinuousPolish(cadence = polishCadence)),
                ConfiguredSource(ContinuousManifoldDescent.tunedDefault()),
            ),
        )

    private fun cblsRecipe(label: String, restart: RestartPolicy, make: () -> SourceDrivenStrategy) =
        LocalSearchRecipe(label, make().withRestart(restart), optimizeStrategy = make().withRestart(restart))

    private fun make(arm: LocalSearchArm): LocalSearchRecipe = when (arm) {
        LocalSearchArm.CblsFixed -> cblsRecipe(arm.label, FixedCadenceRestart()) { Cbls(tabu = cblsTabu()) }

        LocalSearchArm.CblsPlateauIlsBasin ->
            cblsRecipe(arm.label, ilsBasin()) { Cbls(stallSwapCap = 16, tabu = cblsTabu()) }

        LocalSearchArm.CblsSmoothIlsBasin ->
            cblsRecipe(arm.label, ilsBasin()) { Cbls(smoothProb = 0.4, smoothFactor = 0.8, tabu = cblsTabu()) }

        LocalSearchArm.CblsPrimaryPlateauIlsBasin -> cblsRecipe(arm.label, ilsBasin()) {
            Cbls(stallSwapCap = 16, tabu = cblsTabu()).also { it.prioritizePrimaryRepairs = true }
        }

        LocalSearchArm.ProbsatPlain -> LocalSearchRecipe(arm.label, ProbSat(tabu = cblsTabu()))

        LocalSearchArm.ProbsatBanditFixed ->
            LocalSearchRecipe(arm.label, ProbSat.bandit(tabu = cblsTabu()).withRestart(FixedCadenceRestart()))

        LocalSearchArm.FeasibilityJumpFixed ->
            LocalSearchRecipe(arm.label, FeasibilityJump().withRestart(FixedCadenceRestart()))

        LocalSearchArm.CblsContinuousPolish -> cblsRecipe(arm.label, FixedCadenceRestart()) {
            Cbls(tabu = cblsTabu()).withContinuousSources()
        }

        LocalSearchArm.CblsBasinContinuousPolish -> cblsRecipe(arm.label, ilsBasin()) {
            Cbls(stallSwapCap = 16, tabu = cblsTabu())
                .withContinuousSources(polishCadence = CONTINUOUS_POLISH_BASIN_CADENCE)
        }

        LocalSearchArm.FeasibilityJumpContinuousPolish -> LocalSearchRecipe(
            arm.label,
            FeasibilityJump().withContinuousSources().withRestart(FixedCadenceRestart()),
        )
    }

    private val copOrder: List<LocalSearchArm> = listOf(
        LocalSearchArm.CblsFixed,
        LocalSearchArm.CblsPlateauIlsBasin,
        LocalSearchArm.CblsSmoothIlsBasin,
        LocalSearchArm.ProbsatBanditFixed,
        LocalSearchArm.FeasibilityJumpFixed,
        LocalSearchArm.CblsPrimaryPlateauIlsBasin,
        LocalSearchArm.ProbsatPlain,
        LocalSearchArm.CblsContinuousPolish,
        LocalSearchArm.CblsBasinContinuousPolish,
        LocalSearchArm.FeasibilityJumpContinuousPolish,
    )

    private val cspOrder: List<LocalSearchArm> = copOrder

    private fun rankedArms(kind: Kind): List<LocalSearchArm> = when (kind) {
        Kind.COP -> copOrder
        Kind.CSP -> cspOrder
    }

    // A pseudo-Boolean model leads with the flip walk over violated constraints and the jump moves that read its
    // linear rows; clausal satisfaction leads with the fixed-break flip walk, and clausal optimization pairs it
    // with the bandit-adaptive restart walk so Boolean local search fills its heuristic slots. Mixed-integer models
    // retain CBLS first and pair it with the adaptive break-score walk and linear jump moves instead of seating two
    // CBLS variants.
    internal fun rankedArms(kind: Kind, problemClass: ProblemClass): List<LocalSearchArm> {
        val lead = when (problemClass) {
            ProblemClass.Sat -> if (kind == Kind.CSP) {
                listOf(LocalSearchArm.ProbsatPlain)
            } else {
                listOf(LocalSearchArm.ProbsatPlain, LocalSearchArm.ProbsatBanditFixed)
            }
            ProblemClass.PseudoBoolean -> listOf(LocalSearchArm.ProbsatBanditFixed, LocalSearchArm.FeasibilityJumpFixed)
            ProblemClass.MixedInteger -> listOf(
                LocalSearchArm.CblsFixed,
                LocalSearchArm.ProbsatBanditFixed,
                LocalSearchArm.FeasibilityJumpFixed,
            )
            ProblemClass.Continuous -> listOf(
                LocalSearchArm.CblsContinuousPolish,
                LocalSearchArm.CblsBasinContinuousPolish,
                LocalSearchArm.FeasibilityJumpContinuousPolish,
            )
            else -> emptyList()
        }
        val order = rankedArms(kind)
        return lead.filter { it in order } + order.filter { it !in lead }
    }

    // Nonlinear real / MINLP routes lead with continuous-polish and manifold-descent recipes: basin-hopping first
    // on optimization so incumbents intensify, and fresh multi-starts first on satisfaction.
    internal fun nonlinearLeadArms(kind: Kind): List<LocalSearchArm> = if (kind == Kind.COP) {
        listOf(
            LocalSearchArm.CblsBasinContinuousPolish,
            LocalSearchArm.CblsContinuousPolish,
            LocalSearchArm.FeasibilityJumpContinuousPolish,
        )
    } else {
        listOf(
            LocalSearchArm.CblsContinuousPolish,
            LocalSearchArm.FeasibilityJumpContinuousPolish,
            LocalSearchArm.CblsBasinContinuousPolish,
        )
    }

    internal fun nonlinearArms(kind: Kind): List<LocalSearchArm> {
        val lead = nonlinearLeadArms(kind)
        val order = rankedArms(kind)
        return lead.filter { it in order } + order.filter { it !in lead }
    }

    // A scheduling optimization leads with the primary-repair plateau neighbourhood beside the full one.
    internal fun rankedArms(kind: Kind, profile: ProblemProfile): List<LocalSearchArm> {
        val order = rankedArms(kind, profile.problemClass)
        if (kind != Kind.COP || !profile.scheduling) return order
        val lead = listOf(LocalSearchArm.CblsPrimaryPlateauIlsBasin, LocalSearchArm.CblsPlateauIlsBasin)
        return lead + order.filter { it !in lead }
    }

    internal fun recipe(arm: LocalSearchArm): LocalSearchRecipe = make(arm)

    internal fun factory(label: String): RankedRecipe<LocalSearchRecipe> = factory(catalog.fromLabel(label))

    private fun factory(arm: LocalSearchArm) = RankedRecipe(arm.role) { make(arm) }

    private val catalog = ArmCatalog(LocalSearchArm.entries, LocalSearchArm::label, ::make)

    /** A fresh recipe for the arm named [label]. */
    fun byLabel(label: String): LocalSearchRecipe = catalog.byLabel(label)

    /** Every arm label across both kinds. */
    fun labels(): List<String> = catalog.labels(copOrder)

    /** Every arm label for [kind], in credit order. */
    fun labels(kind: Kind): List<String> = catalog.labels(rankedArms(kind))

    internal fun labels(kind: Kind, facts: ProblemFacts): List<String> =
        catalog.labels(rankedArms(kind).filter { facts.offersAll(it.needs) })

    /** One fresh recipe for every arm of [kind], in credit order. */
    fun ranked(kind: Kind): List<LocalSearchRecipe> = catalog.ranked(rankedArms(kind))

    /** Per-arm factories of fresh recipes for [kind], in credit order. */
    fun factories(kind: Kind): List<() -> LocalSearchRecipe> = rankedArms(kind).map(::factory)

    /** The top-[count] prefix of [kind]'s credit-ordered pool, wrapping past the pool size. */
    fun diverse(kind: Kind, count: Int, problemClass: ProblemClass = ProblemClass.FiniteCp): List<LocalSearchRecipe> {
        require(count >= 1) { "count must be ≥ 1" }
        val order = rankedArms(kind, problemClass)
        return List(count) { make(order[it % order.size]) }
    }

    internal fun diverse(kind: Kind, count: Int, profile: ProblemProfile): List<LocalSearchRecipe> {
        require(count >= 1) { "count must be ≥ 1" }
        val order = rankedArms(kind, profile)
        return List(count) { make(order[it % order.size]) }
    }

    internal fun compatibleArms(
        order: List<LocalSearchArm>,
        hasRealColumns: Boolean,
        linearObjective: Boolean,
    ): List<LocalSearchArm> = order.filter { arm ->
        (ArmNeed.RealColumns !in arm.needs || hasRealColumns) &&
            (ArmNeed.LinearObjective !in arm.needs || linearObjective)
    }

    internal fun leadRecipe(
        problem: Problem,
        optimizing: Boolean,
        preferNonlinear: Boolean = false,
        linearObjective: Boolean = true,
    ): LocalSearchRecipe {
        val kind = if (optimizing) Kind.COP else Kind.CSP
        val order = if (preferNonlinear && problem.numRealVars > 0) {
            nonlinearArms(kind)
        } else {
            rankedArms(kind, problemProfileOf(problem, optimizing))
        }
        val arm = compatibleArms(order, hasRealColumns = problem.numRealVars > 0, linearObjective = linearObjective)
            .first()
        return make(arm)
    }
}

// An arm whose restarts perturb its incumbents improves a neighbourhood and every other arm searches for a first
// solution, except the primary-repair plateau arm, which leads a scheduling roster as its first-solution arm. An arm
// that descends only through a ratcheted objective row needs a linear objective.
internal enum class LocalSearchArm(val label: String, val role: ArmRole, val needs: Set<ArmNeed> = emptySet()) {
    CblsFixed("cbls/fixed", ArmRole.FirstSolution),
    CblsPlateauIlsBasin("cbls-plateau/ils-basin", ArmRole.NeighbourhoodImprovement),
    CblsSmoothIlsBasin("cbls-smooth/ils-basin", ArmRole.NeighbourhoodImprovement),
    CblsPrimaryPlateauIlsBasin("cbls-primary-plateau/ils-basin", ArmRole.FirstSolution),
    ProbsatPlain("probsat/plain", ArmRole.FirstSolution, setOf(ArmNeed.LinearObjective)),
    ProbsatBanditFixed("probsat-bandit/fixed", ArmRole.FirstSolution, setOf(ArmNeed.LinearObjective)),
    FeasibilityJumpFixed("fjump/fixed", ArmRole.FirstSolution, setOf(ArmNeed.LinearObjective)),
    CblsContinuousPolish("cbls-polish/fixed", ArmRole.FirstSolution, setOf(ArmNeed.RealColumns)),
    CblsBasinContinuousPolish("cbls-polish/ils-basin", ArmRole.NeighbourhoodImprovement, setOf(ArmNeed.RealColumns)),
    FeasibilityJumpContinuousPolish(
        "fjump-polish/fixed",
        ArmRole.FirstSolution,
        setOf(ArmNeed.RealColumns, ArmNeed.LinearObjective),
    ),
}

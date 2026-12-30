package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.SmallestDomain
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.ProblemClass
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PortfolioCompositionTest {
    @Test
    fun `a custom recipe cannot claim a catalog role by choosing its display name`() {
        val scenario = PortfolioScenario.sequential(Kind.COP, engine = EngineMix.BACKTRACK, arms = 1)
            .copy(btPool = listOf { BacktrackRecipe("lp-default") { _, _ -> BacktrackParams(randomSeed = 0L) } })

        val plan = PortfolioComposition.plan(scenario, ProblemFacts.assumed(Kind.COP))

        assertEquals(listOf<ArmRole?>(null), plan.roles)
    }

    @Test
    fun `source annotations should preserve their root maintenance policy`() {
        val requested = BacktrackParams(randomSeed = 0L, rootProbeBatch = 5, inprocessingWork = 17L)
        val scenario = PortfolioScenario.sequential(Kind.CSP, engine = EngineMix.BACKTRACK)
            .copy(annotationArm = requested)
        val facts = ProblemFacts.assumed(Kind.CSP, ProblemClass.PseudoBoolean)

        val params = PortfolioComposition.compose(scenario, facts).filterIsInstance<BacktrackWorkerConfig>()
            .associate { it.label to it.recipe.build(1L, null) }

        val annotation = params.getValue("annotation")
        assertEquals(5, annotation.rootProbeBatch)
        assertEquals(17L, annotation.inprocessingWork)
        assertTrue(params.values.all { !it.rootSimplification })
        assertTrue(params.filterKeys { it != "annotation" }.values.all { it.rootProbeBatch == 0 })
    }

    @Test
    fun `explicit and non-mixed pools should use every arm for a first solution`() {
        val scenarios = listOf(
            PortfolioScenario.sequential(Kind.CSP, arms = 12),
            PortfolioScenario.sequential(Kind.COP, engine = EngineMix.BACKTRACK, arms = 12),
            PortfolioScenario.sequential(Kind.COP, engine = EngineMix.LOCAL_SEARCH, arms = 12),
            PortfolioScenario.sequential(Kind.COP, arms = 12)
                .copy(btPool = listOf { BacktrackCatalog.byLabel("conflictDriven") }),
            PortfolioScenario.sequential(Kind.COP, arms = 12)
                .copy(lsPool = listOf { LocalSearchCatalog.byLabel("cbls/fixed") }),
        )
        for (scenario in scenarios) {
            val plan = PortfolioComposition.plan(scenario, ProblemFacts.assumed(scenario.kind))

            assertEquals(plan.arms.size, plan.firstSolutionCount, "$scenario")
        }
    }

    @Test
    fun `curated parallel mixed optimization should defer arms beyond its active roster`() {
        val fourCore = PortfolioComposition.plan(
            PortfolioScenario.parallel(4, Kind.COP, arms = 12),
            ProblemFacts.assumed(Kind.COP),
        )
        val eightCore = PortfolioComposition.plan(
            PortfolioScenario.parallel(8, Kind.COP, arms = 16),
            ProblemFacts.assumed(Kind.COP),
        )

        assertEquals(PortfolioScenario.DEFAULT_ARMS, fourCore.firstSolutionCount)
        assertEquals(9, eightCore.firstSolutionCount)
    }

    @Test
    fun `an injected backtrack pool should be built as asked whatever the model offers`() {
        val scenario = PortfolioScenario.sequential(Kind.COP, engine = EngineMix.BACKTRACK, arms = 2)
            .copy(btPool = listOf { BacktrackCatalog.byLabel("lp-default") })
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.COP).profile, relaxation = { false })

        val labels = PortfolioComposition.compose(scenario, facts).map { it.label }

        assertEquals(listOf("lp-default", "lp-default"), labels)
    }

    @Test
    fun `the node allowance should reach every arm that runs a backtrack engine`() {
        val budget = NodeBudget(limit = 100)
        val arms = PortfolioComposition.compose(
            PortfolioScenario.sequential(Kind.COP, engine = EngineMix.MIXED, arms = 6).copy(nodeBudget = budget),
        )

        for (arm in arms) {
            when (arm) {
                is BacktrackWorkerConfig ->
                    assertSame(budget, arm.recipe.build(1L, null).nodeBudget, "backtrack arm ${arm.label}")

                is AlnsWorkerConfig -> assertSame(budget, arm.nodeBudget, "hybrid-ALNS arm ${arm.label}")

                else -> Unit
            }
        }
        assertTrue(arms.any { it is AlnsWorkerConfig })
    }

    @Test
    fun `an optimization roster should seat one arm per needed role before filling by rank`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.COP).profile) { true }

        val plan = PortfolioComposition.plan(scenario, facts)

        assertEquals(
            listOf(
                "satOptimized", "lp-default", "cbls/fixed", "domwdeg", "alns-balanced",
                "cbls-plateau/ils-basin",
            ),
            plan.arms.map { it.label },
        )
        assertEquals(
            listOf(
                ArmRole.LearningProof, ArmRole.LpBounding, ArmRole.FirstSolution, ArmRole.SelectorDiversity,
                ArmRole.NeighbourhoodImprovement, ArmRole.NeighbourhoodImprovement,
            ),
            plan.roles,
        )
    }

    @Test
    fun `a satisfaction roster should seat local search before its proof arm`() {
        val scenario = PortfolioScenario.sequential(Kind.CSP)
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.CSP).profile) { true }

        val labels = PortfolioComposition.compose(scenario, facts).map { it.label }

        assertEquals(
            listOf(
                "cbls/fixed", "satOptimized", "lp-default", "conflictDriven", "cbls-plateau/ils-basin",
                "domwdeg",
            ),
            labels,
        )
    }

    @Test
    fun `clausal optimization should seat core guided first and keep Boolean local search`() {
        val scenario = PortfolioScenario.sequential(Kind.COP, arms = CLAUSAL_COP_DEFAULT_ARMS)
        val facts = ProblemFacts(
            ProblemFacts.assumed(Kind.COP, ProblemClass.Sat).profile,
            booleanObjective = true,
        ) { false }

        val labels = PortfolioComposition.compose(scenario, facts).map { it.label }

        assertEquals(listOf("core-guided", "satOptimized", "probsat/plain", "alns-balanced"), labels)
    }

    @Test
    fun `linear integer optimization should lead with LP bounding and omit selector diversity`() {
        val scenario = PortfolioScenario.sequential(Kind.COP, arms = LINEAR_MIP_COP_DEFAULT_ARMS)
        val facts = ProblemFacts(
            ProblemFacts.assumed(Kind.COP, ProblemClass.FiniteCp).profile,
            integerLinear = true,
            booleanObjective = true,
        ) { true }

        val plan = PortfolioComposition.plan(scenario, facts)

        assertEquals("lp-default", plan.arms.first().label)
        assertFalse(ArmRole.SelectorDiversity in plan.roles)
        assertFalse(plan.arms.any { it.label == "core-guided" })
        assertFalse(plan.arms.any { it.label == "conflictDriven" })
    }

    @Test
    fun `clausal optimization should seat Boolean local search arms in both heuristic slots`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val facts = ProblemFacts(
            ProblemFacts.assumed(Kind.COP, ProblemClass.Sat).profile,
            booleanObjective = true,
        ) { false }

        val local = PortfolioComposition.compose(scenario, facts).filterIsInstance<LocalSearchWorkerConfig>()

        assertEquals(listOf("probsat/plain", "probsat-bandit/fixed"), local.map { it.label })
    }

    @Test
    fun `a finite model without a relaxation should seat a selector arm before filling`() {
        val cases = listOf(
            Kind.COP to listOf(
                "satOptimized", "cbls/fixed", "domwdeg", "alns-balanced", "cbls-plateau/ils-basin",
                "conflictDriven",
            ),
            Kind.CSP to listOf(
                "cbls/fixed", "satOptimized", "domwdeg", "conflictDriven", "cbls-plateau/ils-basin", "first-fail",
            ),
        )
        for ((kind, expected) in cases) {
            val facts = ProblemFacts(ProblemFacts.assumed(kind).profile) { false }

            val labels = PortfolioComposition.compose(PortfolioScenario.sequential(kind), facts).map { it.label }

            assertEquals(expected, labels)
        }
    }

    @Test
    fun `selector diversity should be a finite model need`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val profile = ProblemFacts.assumed(Kind.COP).profile
        for (problemClass in ProblemClass.entries.filter { it != ProblemClass.FiniteCp }) {
            val facts = ProblemFacts(profile.copy(problemClass = problemClass)) { false }

            val plan = PortfolioComposition.plan(scenario, facts)

            assertFalse(ArmRole.SelectorDiversity in plan.roles, "$problemClass")
        }
    }

    @Test
    fun `table satisfaction should seat support ordering for selector diversity`() {
        val scenario = PortfolioScenario.sequential(Kind.CSP)
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.CSP).profile, extensionalSupports = true) { false }

        val labels = PortfolioComposition.compose(scenario, facts).map { it.label }

        assertEquals(
            listOf(
                "cbls/fixed", "satOptimized", "support-aware", "conflictDriven", "cbls-plateau/ils-basin",
                "propagation-guided",
            ),
            labels,
        )
    }

    @Test
    fun `a Boolean objective should seat the core worker`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.COP).profile, booleanObjective = true) { true }

        val plan = PortfolioComposition.plan(scenario, facts)

        val core = plan.arms.indexOfFirst { it is CoreGuidedWorkerConfig }
        assertEquals(1, plan.arms.count { it is CoreGuidedWorkerConfig })
        assertEquals(ArmRole.ObjectiveCores, plan.roles[core])
        assertEquals(scenario.arms, plan.arms.size)
    }

    @Test
    fun `a single-core pure integer linear model should keep one LP arm`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val profile = ProblemFacts.assumed(Kind.COP).profile
        for (problemClass in listOf(ProblemClass.FiniteCp, ProblemClass.PseudoBoolean)) {
            val classProfile = profile.copy(problemClass = problemClass)
            for (facts in listOf(
                ProblemFacts(classProfile, integerLinear = true) { true },
                ProblemFacts(classProfile, binaryIntegers = true, binaryEqualityObjective = true) { true },
            )) {
                val plan = PortfolioComposition.plan(scenario, facts)

                assertEquals(
                    listOf("lp-default"),
                    plan.arms.map { it.label }.filter { it.startsWith("lp-") },
                    "$problemClass integerLinear=${facts.integerLinear}",
                )
            }
        }
    }

    @Test
    fun `a multi-core pure integer linear model should seat two LP arms`() {
        val profile = ProblemFacts.assumed(Kind.COP).profile
        val scenarios = listOf(
            PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS),
            PortfolioScenario.parallel(4, Kind.COP),
        )
        for (scenario in scenarios) {
            for (facts in listOf(
                ProblemFacts(profile, integerLinear = true) { true },
                ProblemFacts(profile, binaryIntegers = true, binaryEqualityObjective = true) { true },
            )) {
                val labels = PortfolioComposition.compose(scenario, facts).map { it.label }
                val expected = if (facts.integerLinear) {
                    listOf("lp-default", "satOptimized", "cbls/fixed", "lp-aggressive")
                } else {
                    listOf("satOptimized", "lp-default", "cbls/fixed", "lp-aggressive")
                }

                assertEquals(
                    expected,
                    labels.take(4),
                    "cores=${scenario.cores} arms=${scenario.arms} integerLinear=${facts.integerLinear}",
                )
            }
        }
    }

    @Test
    fun `a role needed twice should seat one arm when only one is eligible`() {
        val scenario = PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS)
        val profile = ProblemFacts.assumed(Kind.COP).profile
        val facts = ProblemFacts(profile, integerLinear = true) { it == LpEmphasis.CONSERVATIVE }

        val plan = PortfolioComposition.plan(scenario, facts)

        assertEquals(listOf("lp-conservative"), plan.arms.map { it.label }.filter { it.startsWith("lp-") })
        assertEquals(scenario.arms, plan.arms.size)
    }

    @Test
    fun `an annotated finite optimization with a relaxation should seat domwdeg beside its annotation`() {
        val annotation = BacktrackParams(
            randomSeed = 0L,
            variableSelector = SmallestDomain, valueSelector = IndomainMin,
        )
        val scenario = PortfolioScenario.sequential(Kind.COP).copy(annotationArm = annotation)
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.COP).profile) { true }

        val plan = PortfolioComposition.plan(scenario, facts)

        assertEquals(
            listOf("satOptimized", "lp-default", "cbls/fixed", "annotation", "domwdeg", "alns-balanced"),
            plan.arms.map { it.label },
        )
        assertEquals(listOf("selector-diversity", "selector-diversity"), plan.seats.subList(3, 5))
    }

    @Test
    fun `a single engine pool should report every seat as a rank fill`() {
        val scenarios = listOf(
            PortfolioScenario.sequential(Kind.COP, engine = EngineMix.BACKTRACK, arms = 3),
            PortfolioScenario.sequential(Kind.COP, engine = EngineMix.LOCAL_SEARCH, arms = 3),
            PortfolioScenario.sequential(Kind.COP, engine = EngineMix.ALNS, arms = 3),
        )
        for (scenario in scenarios) {
            val plan = PortfolioComposition.plan(scenario, ProblemFacts.assumed(Kind.COP))

            assertTrue(plan.seats.all { it.startsWith("rank/") }, "${scenario.engine} ${plan.seats}")
        }
    }

    @Test
    fun `a pinned recipe should be seated in the smallest mixed pool`() {
        val complete = PortfolioScenario.sequential(Kind.COP, arms = 2)
            .copy(btPool = listOf { BacktrackCatalog.byLabel("domwdeg") })
        val local = PortfolioScenario.sequential(Kind.COP, arms = 2)
            .copy(lsPool = listOf { LocalSearchCatalog.byLabel("probsat/plain") })

        val pinnedComplete = PortfolioComposition.compose(complete).map { it.label }
        val pinnedLocal = PortfolioComposition.compose(local).map { it.label }

        assertEquals(listOf("domwdeg", "cbls/fixed"), pinnedComplete)
        assertEquals(listOf("probsat/plain", "satOptimized"), pinnedLocal)
    }

    @Test
    fun `a continuous objective should keep one LP emphasis`() {
        val scenario = PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS)
        val profile = ProblemFacts.assumed(Kind.COP, ProblemClass.MixedInteger).profile
        val facts = ProblemFacts(profile, continuousObjective = true, integerLinear = true) { true }

        val plan = PortfolioComposition.plan(scenario, facts)

        assertEquals(listOf("lp-default"), plan.arms.map { it.label }.filter { it.startsWith("lp-") })
        assertEquals(plan.arms.size, plan.firstSolutionCount)
    }

    @Test
    fun `a multi-core mixed integer linear model should seat two LP arms`() {
        val profile = ProblemFacts.assumed(Kind.COP, ProblemClass.MixedInteger).profile
        val scenarios = listOf(
            PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS),
            PortfolioScenario.parallel(4, Kind.COP),
        )
        for (scenario in scenarios) {
            for (continuousObjective in listOf(false, true)) {
                val facts = ProblemFacts(
                    profile,
                    continuousObjective = continuousObjective,
                    mixedIntegerLinear = true,
                ) { true }

                val plan = PortfolioComposition.plan(scenario, facts)

                assertEquals(
                    listOf("lp-default", "lp-aggressive"),
                    plan.arms.map { it.label }.filter { it.startsWith("lp-") },
                    "cores=${scenario.cores} arms=${scenario.arms} continuousObjective=$continuousObjective",
                )
            }
        }
    }

    @Test
    fun `an annotated model should seat its source order for selector diversity`() {
        val annotation = BacktrackParams(
            randomSeed = 0L,
            variableSelector = SmallestDomain, valueSelector = IndomainMin,
        )
        val budget = NodeBudget(limit = 100)
        for (kind in Kind.entries) {
            val scenario = PortfolioScenario.sequential(kind).copy(annotationArm = annotation, nodeBudget = budget)
            val facts = ProblemFacts(ProblemFacts.assumed(kind).profile) { true }

            val plan = PortfolioComposition.plan(scenario, facts)

            val source = plan.arms.indexOfFirst { it.label == "annotation" }
            assertEquals(1, plan.arms.count { it.label == "annotation" })
            assertEquals(ArmRole.SelectorDiversity, plan.roles[source])
            val params = (plan.arms[source] as BacktrackWorkerConfig).recipe.build(1L, null)
            assertSame(SmallestDomain, params.variableSelector)
            assertSame(budget, params.nodeBudget)
            assertEquals(ANNOTATION_MAX_LEARNED_CLAUSES, params.maxLearnedClauses)
            assertTrue(params.tieredLearnedDb)
        }
    }

    @Test
    fun `a scheduling optimization should lead local search with the primary and full plateau pair`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val scheduling = ProblemFacts(ProblemFacts.assumed(Kind.COP).profile.copy(scheduling = true)) { true }

        val local = PortfolioComposition.compose(scenario, scheduling).filterIsInstance<LocalSearchWorkerConfig>()

        assertEquals(listOf("cbls-primary-plateau/ils-basin", "cbls-plateau/ils-basin"), local.map { it.label })
    }

    @Test
    fun `a smaller roster should be a prefix of a larger one among pools with more arms than cores`() {
        val cases = listOf(
            Kind.COP to ProblemFacts.assumed(Kind.COP),
            Kind.COP to ProblemFacts(ProblemFacts.assumed(Kind.COP).profile, booleanObjective = true) { false },
            Kind.COP to ProblemFacts.assumed(Kind.COP, ProblemClass.MixedInteger),
            Kind.CSP to ProblemFacts.assumed(Kind.CSP),
            Kind.CSP to ProblemFacts.assumed(Kind.CSP, ProblemClass.Sat),
        )
        for ((kind, facts) in cases) {
            val small = PortfolioComposition.compose(PortfolioScenario.sequential(kind), facts).map { it.label }
            for ((cores, arms) in listOf(1 to 12, 4 to 8, 1 to 80)) {
                val scenario = PortfolioScenario.parallel(cores, kind, arms = arms)

                val large = PortfolioComposition.compose(scenario, facts).map { it.label }

                assertEquals(arms, large.size)
                assertEquals(small, large.take(small.size), "$kind cores=$cores arms=$arms")
            }
        }
    }

    @Test
    fun `an injected backtrack recipe should repeat beside the curated local search`() {
        val scenario = PortfolioScenario.sequential(Kind.COP)
            .copy(btPool = listOf { BacktrackCatalog.byLabel("conflictDriven") })

        val labels = PortfolioComposition.compose(scenario).map { it.label }

        assertEquals(
            listOf(
                "conflictDriven", "cbls/fixed", "alns-balanced", "cbls-plateau/ils-basin", "conflictDriven",
                "cbls-smooth/ils-basin",
            ),
            labels,
        )
    }

    @Test
    fun `fast COP complete arms should precede neighbourhood improvement`() {
        val annotation = BacktrackParams(
            randomSeed = 0L,
            variableSelector = SmallestDomain, valueSelector = IndomainMin,
        )
        val profile = ProblemFacts.assumed(Kind.COP).profile
        val linear = PortfolioComposition.compose(
            PortfolioScenario.parallel(2, Kind.COP, arms = PortfolioScenario.DEFAULT_ARMS),
            ProblemFacts(profile, integerLinear = true) { true },
        ).map { it.label }
        val annotated = PortfolioComposition.compose(
            PortfolioScenario.sequential(Kind.COP).copy(annotationArm = annotation),
            ProblemFacts(profile) { true },
        ).map { it.label }

        assertTrue(linear.indexOf("lp-aggressive") < linear.indexOf("alns-balanced"), "$linear")
        assertFalse("domwdeg" in linear, "$linear")
        assertTrue(annotated.indexOf("annotation") < annotated.indexOf("alns-balanced"), "$annotated")
        assertTrue(annotated.indexOf("domwdeg") < annotated.indexOf("alns-balanced"), "$annotated")
    }

    @Test
    fun `a pool with a core per arm should keep its cores from the neighbourhood arm`() {
        val scenario = PortfolioScenario.parallel(4, Kind.COP)

        val arms = PortfolioComposition.compose(scenario)

        assertEquals(4, arms.size)
        assertFalse(arms.any { it is AlnsWorkerConfig })
    }

    @Test
    fun `a pure continuous model should seat a single LP arm by default`() {
        for (kind in listOf(Kind.COP, Kind.CSP)) {
            val facts = ProblemFacts.assumed(kind, ProblemClass.Continuous)
            for (engine in listOf(EngineMix.MIXED, EngineMix.BACKTRACK)) {
                val scenario = PortfolioScenario.sequential(kind, engine = engine)

                val arms = PortfolioComposition.compose(scenario, facts)

                assertEquals(listOf("lp-default"), arms.map { it.label }, "$kind $engine")
            }
        }
    }

    @Test
    fun `continuous local search should seat one default worker across core counts`() {
        for (kind in listOf(Kind.CSP, Kind.COP)) {
            val facts = ProblemFacts.assumed(kind, ProblemClass.Continuous)
            for (scenario in listOf(
                PortfolioScenario.sequential(kind, EngineMix.LOCAL_SEARCH),
                PortfolioScenario.parallel(4, kind, EngineMix.LOCAL_SEARCH),
            )) {
                val arms = PortfolioComposition.compose(scenario, facts)

                assertTrue(arms.single() is LocalSearchWorkerConfig)
            }
        }
    }

    @Test
    fun `continuous local search should keep requested workers`() {
        val facts = ProblemFacts.assumed(Kind.COP, ProblemClass.Continuous)
        val defaults = PortfolioScenario.sequential(Kind.COP, EngineMix.LOCAL_SEARCH)
        for (scenario in listOf(
            PortfolioScenario.sequential(Kind.COP, EngineMix.LOCAL_SEARCH, arms = 3),
            PortfolioScenario.sequential(Kind.COP, EngineMix.LOCAL_SEARCH, arms = PortfolioScenario.DEFAULT_ARMS),
            PortfolioScenario.parallel(4, Kind.COP, EngineMix.LOCAL_SEARCH, arms = 4),
            defaults.copy(lsPool = listOf { LocalSearchCatalog.byLabel("cbls/fixed") }),
        )) {
            val arms = PortfolioComposition.compose(scenario, facts)

            assertEquals(scenario.arms, arms.size)
        }
    }

    @Test
    fun `a pure continuous model should respect an explicit arm count`() {
        val facts = ProblemFacts.assumed(Kind.COP, ProblemClass.Continuous)
        val scenario = PortfolioScenario.sequential(Kind.COP, arms = 3).copy(explicitArms = true)

        val arms = PortfolioComposition.compose(scenario, facts)

        assertEquals(3, arms.size)
    }

    @Test
    fun `pseudo Boolean satisfaction should seat a pure CDCL arm alongside cutting planes`() {
        val facts = ProblemFacts.assumed(Kind.CSP, ProblemClass.PseudoBoolean)
        val scenario = PortfolioScenario.sequential(Kind.CSP)

        val btArms = PortfolioComposition.compose(scenario, facts).filterIsInstance<BacktrackWorkerConfig>()
        val pureCdcl = btArms.single { it.label == "clausal-balanced" }

        assertEquals(false, pureCdcl.recipe.build(1L, null).pbLearning)
        assertTrue(btArms.any { it.label == "satOptimized" && it.recipe.build(1L, null).pbLearning == null })
    }

    @Test
    fun `annotated optimization roster with relaxation should attach standby conflictDriven for lp backfill`() {
        val annotation = BacktrackParams(
            randomSeed = 0L,
            variableSelector = SmallestDomain,
            valueSelector = IndomainMin,
        )
        val scenario = PortfolioScenario.sequential(Kind.COP).copy(annotationArm = annotation)
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.COP).profile) { true }

        val plan = PortfolioComposition.plan(scenario, facts)

        assertFalse(plan.arms.any { it.label == "conflictDriven" })
        assertEquals(listOf("conflictDriven"), plan.standbyArms.map { it.label })
    }
}

package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.selector.MaxSd
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.PortfolioLpSupport.NONE
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.ProblemClass
import com.eignex.klause.solver.ProblemProfile
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class BacktrackCatalogTest {
    @Test
    fun `sparse only relaxation keeps the root worker and omits the best bound tree`() {
        val row = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(row),
            settings = ProblemSettings(lpMaxTableauCells = 1L, lpCeilingTableauCells = 1L)).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, -1L))
        val facts = ProblemFacts.of(problem, ProblemProfile.of(problem, true), LpConfig.AUTO, objective,
            inspectSparseSourceRows = true)

        val labels = BacktrackCatalog.ranked(Kind.COP, facts).map { it.label }

        assertTrue("lp-default" in labels)
        assertFalse("lp-lbtree" in labels)
    }

    @Test
    fun `explicit automatic sparse omits LP workers for unsupported disequalities`() {
        val row = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.NE, 1)
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(row),
            settings = ProblemSettings(lpMaxTableauCells = 1L, lpCeilingTableauCells = 1L)).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, -1L))
        val facts = ProblemFacts.of(problem, ProblemProfile.of(problem, true),
            LpConfig.parse("default,+automatic-sparse"), objective)

        val labels = BacktrackCatalog.ranked(Kind.COP, facts).map { it.label }

        assertFalse("lp-default" in labels)
    }

    @Test
    fun `automatic sparse omits LP workers beyond the source dimension limit`() {
        val columns = 65_536
        val domain = IntDomain(0, 1)
        val row = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val problem = Problem(0, columns, Array(columns) { domain }, listOf(row),
            settings = ProblemSettings(lpMaxTableauCells = 1L, lpCeilingTableauCells = 1L)).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, -1L))
        val profile = ProblemProfile.of(problem, true)

        for (ceiling in listOf(LpConfig.AUTO, LpConfig.parse("default,+automatic-sparse"))) {
            val facts = ProblemFacts.of(problem, profile, ceiling, objective,
                inspectSparseSourceRows = ceiling === LpConfig.AUTO)
            val labels = BacktrackCatalog.ranked(Kind.COP, facts).map { it.label }

            assertFalse("lp-default" in labels)
        }
    }

    @Test
    fun `default sparse workers require reserved column preparation`() {
        val rows = 400
        val padding = 606
        val columns = rows * 2 + padding
        val domain = IntDomain(0, 1)
        val coefficients = IntArray(padding + 2) { if (it < 2) 1 else 0 }
        val factors = List(rows) { row ->
            val variables = IntArray(coefficients.size) { if (it < 2) row * 2 + it else rows * 2 + it - 2 }
            Linear(coefficients, variables, LinearOp.LE, 1)
        }
        val problem = Problem(0, columns, Array(columns) { domain }, factors,
            settings = ProblemSettings(lpMaxTableauCells = 1L, lpCeilingTableauCells = 1L)).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, -1L))
        val facts = ProblemFacts.of(problem, ProblemProfile.of(problem, true), LpConfig.AUTO, objective,
            inspectSparseSourceRows = true)

        val labels = BacktrackCatalog.ranked(Kind.COP, facts).map { it.label }

        assertFalse("lp-default" in labels)
    }

    @Test
    fun `the best bound tree requires dense bounding even with an explicit root trial`() {
        val row = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(row),
            settings = ProblemSettings(lpMaxTableauCells = 1L, lpCeilingTableauCells = 1L)).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, -1L))
        val facts = ProblemFacts.of(problem, ProblemProfile.of(problem, true),
            LpConfig.parse("default,+sparse-trial"), objective)

        val labels = BacktrackCatalog.ranked(Kind.COP, facts).map { it.label }

        assertTrue("lp-default" in labels)
        assertFalse("lp-lbtree" in labels)
    }

    @Test
    fun `small table satisfaction should admit support ordering beside ordinary recipes`() {
        val facts = ProblemFacts(ProblemFacts.assumed(Kind.CSP).profile, extensionalSupports = true) { NONE }

        val recipes = BacktrackCatalog.ranked(Kind.CSP, facts)

        assertEquals(listOf("satOptimized", "conflictDriven", "support-aware"), recipes.take(3).map { it.label })
        assertIs<MaxSd>(recipes[2].build(3L, null).valueSelector)
        assertEquals("propagation-guided", recipes[3].label)
        assertIs<MaxSd>(recipes[3].build(3L, null).valueSelector)
    }

    @Test
    fun `support ordering should require finite satisfaction with admitted tables`() {
        for ((kind, problemClass, tables) in listOf(
            Triple(Kind.CSP, ProblemClass.FiniteCp, false),
            Triple(Kind.COP, ProblemClass.FiniteCp, true),
            Triple(Kind.CSP, ProblemClass.Sat, true),
            Triple(Kind.CSP, ProblemClass.MixedInteger, true),
        )) {
            val facts = ProblemFacts(
                ProblemFacts.assumed(kind, problemClass).profile, extensionalSupports = tables,
            ) { NONE }

            val recipes = BacktrackCatalog.ranked(kind, facts)

            assertFalse(recipes.any { it.label == "support-aware" })
            assertFalse(recipes.any { it.label == "propagation-guided" })
        }
    }

    @Test
    fun `clausal satisfaction should lead with its clause only proof recipe`() {
        val facts = ProblemFacts.assumed(Kind.CSP, ProblemClass.Sat)

        val recipes = BacktrackCatalog.ranked(Kind.CSP, facts)

        assertEquals("clausal-balanced", recipes.first().label)
    }

    @Test
    fun `clausal optimization should keep the SAT guard first`() {
        val facts = ProblemFacts.assumed(Kind.COP, ProblemClass.Sat)

        val recipes = BacktrackCatalog.ranked(Kind.COP, facts)

        assertEquals("satOptimized", recipes.first().label)
    }

    @Test
    fun `non clausal models should exclude clause only recipes`() {
        for (problemClass in listOf(ProblemClass.PseudoBoolean, ProblemClass.FiniteCp, ProblemClass.Continuous)) {
            val facts = ProblemFacts.assumed(Kind.CSP, problemClass)

            val recipes = BacktrackCatalog.ranked(Kind.CSP, facts)

            assertFalse(recipes.any { it.label.startsWith("clausal-") })
        }
    }

    @Test
    fun `each arm should build by label with a matching label`() {
        for (label in BacktrackCatalog.labels(Kind.COP)) {
            assertEquals(label, BacktrackCatalog.byLabel(label).label, label)
        }
    }

    @Test
    fun `byLabel should reject an unknown arm`() {
        assertFailsWith<IllegalStateException> { BacktrackCatalog.byLabel("no-such-arm") }
    }
}

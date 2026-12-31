package com.eignex.klause.lp.bounding

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpAutoConfigTest {
    @Test
    fun `element admission selects complete index groups alongside competing hulls`() {
        val problem = Problem(
            0, 6, Array(6) { IntDomain(0, 2) },
            arrayOf(
                Element(0, 2, longArrayOf(0, 1, 0), false, 0),
                Element(0, 3, longArrayOf(1, 0, 1), false, 0),
                Element(1, 4, longArrayOf(0, 1, 0), false, 0),
                Element(1, 5, longArrayOf(1, 0, 1), false, 0),
                Table(intArrayOf(0, 1), longArrayOf(0, 0, 1, 1)),
            ),
            settings = ProblemSettings(lpMaxTableauCells = 200L),
        )

        val admission = LpAutoConfig.admission(problem, LpConfig.AUTO, LpPlan())
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 0, 1, 1, 1, 1))

        assertEquals(setOf(0), admission.elementIndexes)
        assertTrue(admission.plan.table)
        LpEngine(problem, objective, LpParams(lpConfig = LpConfig.AUTO), SolveStatsSink("groups")).use { engine ->
            val relaxation = assertNotNull(engine.lpRelaxer).build(PropagationSession(problem))
            assertEquals(setOf(0, 1, 4), relaxation.hullFactorIds.toSet())
            assertEquals(3, relaxation.colReq.count { it?.size == 2 })
            LpEngine(problem, objective.negated(), LpParams(lpConfig = LpConfig.AUTO), SolveStatsSink("alternate"))
                .use { alternate ->
                    val rebuilt = assertNotNull(alternate.lpRelaxer).build(PropagationSession(problem))
                    assertEquals(relaxation.hullFactorIds.toSet(), rebuilt.hullFactorIds.toSet())
                }
        }
    }

    @Test
    fun `element admission declines a group when one property cannot be built`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 2) },
            Element(0, 1, longArrayOf(0, 1, 2), false, 0),
            Element(0, 2, longArrayOf(0, 1, 2), false, 10),
        )

        val admission = LpAutoConfig.admission(problem, LpConfig.AGGRESSIVE, LpPlan())

        assertFalse(admission.plan.element)
        assertEquals(emptySet(), admission.elementIndexes)
    }

    @Test
    fun `explicit element plans retain all groups above the automatic budget`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 2) },
            arrayOf(Element(0, 1, longArrayOf(0, 1, 2), false, 0)),
            settings = ProblemSettings(lpMaxTableauCells = 1L),
        )

        val automatic = LpAutoConfig.admission(problem, LpConfig.AUTO, LpPlan())
        val explicit = LpAutoConfig.admission(problem, LpConfig.AUTO, LpPlan(element = true))

        assertFalse(automatic.plan.element)
        assertEquals(emptySet(), automatic.elementIndexes)
        assertTrue(explicit.plan.element)
        assertNull(explicit.elementIndexes)
    }

    @Test
    fun `element admission charges shared index choices once`() {
        val problem = Problem(
            0, 5, Array(5) { IntDomain(0, 39) },
            Array(4) { Element(0, it + 1, LongArray(40) { value -> value.toLong() }, false, 0) },
        )

        val plan = LpAutoConfig.resolve(problem, LpConfig.AUTO)

        assertTrue(plan.element)
    }

    private fun problem(vararg factors: Factor, intVars: Int = 3, realVars: Int = 0): Problem = Problem(
        0,
        intVars,
        Array(intVars) { IntDomain(0, 5) },
        arrayOf(*factors),
        numRealVars = realVars,
        realLower = DoubleArray(realVars),
        realUpper = DoubleArray(realVars) { 1.0 },
    )

    @Test
    fun `ordinary integral root cuts should retain source-valid rounding proofs`() {
        val p = problem(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
            realVars = 1,
        )
        val config = LpConfig.parse("default,+cuts")
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val relaxer = CpToLpRelaxation(p, objective)
        val session = PropagationSession(p)
        val cuts = LpEngine(p, objective, LpParams(lpConfig = config), SolveStatsSink("cuts")).use {
            val plan = it.params.lpPlan
            it.harvestRootCuts(relaxer, session, emptyList(), plan.gomoryEnabled, plan.mirEnabled)
        }

        assertTrue(cuts.isNotEmpty())
        for (cut in cuts) {
            assertTrue(cut.global)
            assertTrue(assertNotNull(cut.provenance).rules.isNotEmpty())
            for (x in 0L..5L) {
                for (y in 0L..5L) {
                    for (z in 0L..5L) {
                        if (x + y < 1 || y + z < 1 || x + z < 1) continue
                        val point = longArrayOf(x, y, z)
                        val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * point[cut.cols[it]] }
                        assertTrue(lhs >= cut.rhs)
                    }
                }
            }
        }
        assertTrue(cuts.any { cut -> cut.coeffs.sum() * 0.5 < cut.rhs })
    }

    @Test
    fun `continuous columns should count toward the optional hull budget without disabling LP`() {
        val row = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2)
        val tbl = Table(intArrayOf(0, 1), longArrayOf(0, 0, 1, 1))
        val discrete = problem(row, tbl)
        val mixed = realProblem(
            row,
            tbl,
            intDomains = Array(3) { IntDomain(0, 5) },
            realLower = DoubleArray(100),
            realUpper = DoubleArray(100) { 1.0 },
        )
        val config = KlauseConfig.DEFAULT.copy(lpMaxTableauCells = 200L)

        val discretePlan = LpAutoConfig.recommend(discrete.withSettings(config.problemSettings()))
        val mixedPlan = LpAutoConfig.recommend(mixed.withSettings(config.problemSettings()))

        assertTrue(discretePlan.bounding)
        assertTrue(discretePlan.table)
        assertTrue(mixedPlan.bounding)
        assertFalse(mixedPlan.table)
    }

    @Test
    fun `the size guard should shed an over-budget hull but keep the base LP`() {
        // 32 x 32 NValue cells fit its own cap, but ~2048 columns + ~1089 rows blow a 2^20 relaxation budget.
        val config = KlauseConfig.DEFAULT.copy(lpMaxTableauCells = 1L shl 20)
        val n = 32
        val domains = Array(n + 1) { if (it < n) IntDomain(0, 31) else IntDomain(0, n.toLong()) }
        val big = Problem(0, n + 1, domains, arrayOf<Factor>(NValue(n, IntArray(n) { it })))
        val rBig = LpAutoConfig.recommend(big.withSettings(config.problemSettings()))
        assertFalse(rBig.nValue)
        assertTrue(rBig.bounding)

        val small = intProblem(
            Array(4) { if (it < 3) IntDomain(0, 2) else IntDomain(0, 3) },
            NValue(3, intArrayOf(0, 1, 2)),
        )
        assertTrue(LpAutoConfig.recommend(small.withSettings(config.problemSettings())).nValue)
    }

    @Test
    fun `a hull the build declines over an open side should not be enabled`() {
        // The estimate must decline exactly where the build declines, or the size budget is spent on nothing.
        val tuples = longArrayOf(0, 0, 1, 1)
        val closed = intProblem(Array(2) { IntDomain(0, 5) }, Table(xs = intArrayOf(0, 1), tuples = tuples))
        val open = Problem(
            0,
            2,
            Array(2) { IntDomain(0, 5) },
            arrayOf<Factor>(Table(xs = intArrayOf(0, 1), tuples = tuples)),
            openIntHi = booleanArrayOf(false, true),
        )
        assertTrue(LpAutoConfig.recommend(closed).table)
        assertFalse(LpAutoConfig.recommend(open).table)
    }

    @Test
    fun `retained hull planning should preserve the eager plan across checkpoints`() {
        val settings = KlauseConfig.DEFAULT.copy(
            lpMaxTableauCells = Long.MAX_VALUE,
        ).problemSettings()
        val p = Problem(
            0,
            514,
            Array(514) { if (it == 513) IntDomain(0, 513) else IntDomain(0, 0) },
            arrayOf(NValue(513, IntArray(513) { it })),
            settings = settings,
        )
        val expected = LpAutoConfig.resolve(p, LpConfig.AGGRESSIVE)
        var actual: LpPlan? = null
        val planning = sequence<Unit> {
            actual = with(LpAutoConfig) { prepare(p, LpConfig.AGGRESSIVE, LpPlan()) }
        }.iterator()

        planning.next()
        assertEquals(null, actual)
        while (planning.hasNext()) planning.next()

        assertEquals(expected, actual)
        assertTrue(expected.nValue)
    }

    @Test
    fun `time indexed estimate should decline start boxes whose span or end overflows Long`() {
        val p = intProblem(
            arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE - 1L)),
            Cumulative(intArrayOf(0), longArrayOf(3L), longArrayOf(1L), 1L),
        )

        assertFalse(LpAutoConfig.recommend(p).cumulativeTimeIndexed)
    }
}

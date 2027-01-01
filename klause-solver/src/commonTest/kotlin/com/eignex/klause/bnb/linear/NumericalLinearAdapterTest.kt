package com.eignex.klause.bnb.linear

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NumericalLinearAdapterTest : RuntimeInitializedTest() {
    @Test
    fun `numerical boolean splits keep pending leaf count non negative through propagation prunes`() {
        val problem = Problem.of(
            numBoolVars = 3,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 2)),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE).apply { grant(Long.MAX_VALUE) }
        val model = assertNotNull(
            NumericalLinearModel.capture(
                problem = problem,
                objective = objective,
                funding = funding,
                stop = ExecutionControl.Never,
                rangedIndicators = true,
            ),
        )
        val budget = SourceLpBudget(
            funding = funding,
            solveContext = { LpSolveContext.finite(numerical = true) },
        )
        var standing: Pair<Sample, BigFraction>? = null
        lateinit var engine: BnbEngine
        val search = NumericalLinearSearch(
            source = model,
            budget = budget,
            tolerance = null,
            accept = { _, _ -> true },
            checkRay = { _, _, _ -> false },
            publish = { sample, value ->
                if (standing == null || value < standing!!.second) {
                    standing = sample to value
                    engine.acceptIncumbent(value.toDouble(), value, sample)
                }
            },
        )
        NumericalLinearAdapter(
            model.context, budget, ExecutionControl.Never, search, { standing?.second },
        ).use { adapter ->
            engine = BnbEngine(adapter)
            var terminal: BnbTerminal? = null
            while (terminal == null) {
                terminal = engine.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L)
                assertTrue(adapter.pendingLeaves >= 0L)
            }

            assertIs<BnbTerminal.Optimal>(terminal)
            assertEquals(BigFraction.ONE, assertNotNull(standing).second)
            assertEquals(0L, adapter.pendingLeaves)
        }
    }

    @Test
    fun `numerical unbounded certification should clear pending leaves despite open siblings`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                Linear.real(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 0.0),
                Linear.real(
                    intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 10.0,
                    reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(0, true),
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE).apply { grant(Long.MAX_VALUE) }
        val model = assertNotNull(
            NumericalLinearModel.capture(
                problem = problem,
                objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0)),
                funding = funding,
                stop = ExecutionControl.Never,
                rangedIndicators = true,
            ),
        )
        val budget = SourceLpBudget(funding = funding, solveContext = { LpSolveContext.finite(numerical = true) })
        var standing: Pair<Sample, BigFraction>? = null
        val search = NumericalLinearSearch(
            source = model,
            budget = budget,
            tolerance = null,
            accept = { _, _ -> true },
            checkRay = { _, _, _ -> true },
            publish = { sample, value ->
                if (standing == null || value < standing!!.second) standing = sample to value
            },
        )
        NumericalLinearAdapter(
            model.context, budget, ExecutionControl.Never, search, { standing?.second },
        ).use { adapter ->
            val terminal = BnbEngine(adapter).run(ExecutionControl.Never)

            assertIs<BnbTerminal.Unbounded>(terminal)
            assertEquals(0L, adapter.pendingLeaves)
        }
    }

    @Test
    fun `numerical satisfaction completion should clear pending leaves despite open siblings`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                Linear.real(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 0.0),
                Linear.real(
                    intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 5.0,
                    reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(0, true),
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE).apply { grant(Long.MAX_VALUE) }
        val model = assertNotNull(
            NumericalLinearModel.capture(
                problem = problem,
                objective = null,
                funding = funding,
                stop = ExecutionControl.Never,
                rangedIndicators = true,
            ),
        )
        val budget = SourceLpBudget(funding = funding, solveContext = { LpSolveContext.finite(numerical = true) })
        var standing: Pair<Sample, BigFraction>? = null
        val search = NumericalLinearSearch(
            source = model,
            budget = budget,
            tolerance = null,
            accept = { _, _ -> true },
            checkRay = { _, _, _ -> false },
            publish = { sample, value ->
                if (standing == null || value < standing!!.second) standing = sample to value
            },
        )
        NumericalLinearAdapter(
            model.context, budget, ExecutionControl.Never, search, { standing?.second },
        ).use { adapter ->
            val terminal = BnbEngine(adapter).run(ExecutionControl.Never)

            assertIs<BnbTerminal.Optimal>(terminal)
            assertEquals(0L, adapter.pendingLeaves)
        }
    }
}

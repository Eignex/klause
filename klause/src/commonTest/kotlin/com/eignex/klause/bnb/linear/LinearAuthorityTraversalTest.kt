package com.eignex.klause.bnb.linear

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.bnb.BnbBranchingMode
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.rootNode
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceInequality
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourcePremise
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.evidence.premise
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.result.TerminationReason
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

class LinearAuthorityTraversalTest : RuntimeInitializedTest() {
    @Test
    fun `exact linear authority traversal should prove optimum through bnb engine`() {
        for (sense in listOf(ObjectiveSense.MINIMIZE, ObjectiveSense.MAXIMIZE)) {
            val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
            val y = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
            val sign = if (sense == ObjectiveSense.MINIMIZE) BigFraction.ONE else BigFraction.MINUS_ONE
            val scope = SourceScope(
                SourceRevision("bnb-exact-traversal", "exact-affine"),
                objective = SourceObjective("sum", sense),
            )
            val source = SourceProofContext(
                scope,
                setOf(x, y),
                linkedMapOf(
                    "sum" to SourcePremise(
                        SourceInequality(
                            mapOf(x to BigFraction.ofLong(-2) * sign, y to BigFraction.ofLong(-2) * sign),
                            BigFraction.ofLong(-3),
                        ),
                    ),
                    "x-lo" to
                        SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE * sign), BigFraction.ZERO)),
                    "y-lo" to
                        SourcePremise(SourceInequality(mapOf(y to BigFraction.MINUS_ONE * sign), BigFraction.ZERO)),
                ),
                mapOf(x to BigFraction.ONE, y to BigFraction.ONE),
            )
            var standing: Pair<Sample, BigFraction>? = null
            lateinit var engine: BnbEngine
            LinearAuthorityTraversal(
                source = source,
                budget = SourceLpBudget(),
                cancellation = ExecutionControl.Never,
                onIncumbent = { s ->
                    val v = source.linearValue(s, ExecutionControl.Never)
                    if (v != null &&
                        (standing == null ||
                            if (sense == ObjectiveSense.MINIMIZE) v < standing!!.second else v > standing!!.second)) {
                        standing = s to v
                        val minV = if (sense == ObjectiveSense.MINIMIZE) v else v.negated()
                        engine.acceptIncumbent(minV.toDouble(), minV, s)
                    }
                },
                incumbent = { standing },
                useGuidance = true,
                inheritBounds = true,
                useCuts = false,
            ).use { adapter ->
                engine = BnbEngine(
                    adapter,
                    BnbConfig(branchingMode = BnbBranchingMode.RELIABILITY_PSEUDOCOST)
                        .withLpTolerances(numericalMode = false),
                )
                val terminal = engine.run(ExecutionControl.Never)

                assertIs<BnbTerminal.Optimal>(terminal)
                val evidence = assertNotNull(adapter.completed())
                assertEquals(
                    SourceValue.Rational(BigFraction.ofLong(2) * sign),
                    assertIs<SourceClaim.Optimal>(evidence.claim).value,
                )
                assertEquals(
                    SourceEvidenceCheck.Checked,
                    SourceEvidenceVerifier(source.withLinearAuthority()).verify(evidence),
                )
            }
        }
    }

    @Test
    fun `checked mixed cuts should be credited when the bnb traversal closes a node`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        val scope = SourceScope(
            SourceRevision("mixed-cut-use", "exact-affine"),
            objective = SourceObjective("sum", ObjectiveSense.MINIMIZE),
        )
        val source = SourceProofContext(
            scope,
            setOf(integer, real),
            mapOf(
                "mixed" to premise(-3L, integer to -2L, real to -1L),
                "integer" to premise(0L, integer to -1L),
                "real" to premise(0L, real to -1L),
            ),
            mapOf(integer to BigFraction.ONE, real to BigFraction.ONE),
        )
        val point = Sample(booleanArrayOf(), longArrayOf(2), doubleArrayOf(0.0))
        LinearAuthorityTraversal(
            source = source,
            budget = SourceLpBudget(),
            cancellation = ExecutionControl.Never,
            onIncumbent = {},
            incumbent = { point to BigFraction.ofLong(2) },
            useGuidance = true,
        ).use { adapter ->
            val engine = BnbEngine(adapter)
            engine.acceptIncumbent(2.0, BigFraction.ofLong(2), point)
            val terminal = engine.run(ExecutionControl.Never)

            assertIs<BnbTerminal.Optimal>(terminal)
            val observations = adapter.observations()
            val prefix = "numericalCutLifecycleSOURCE_MIXED_ROUNDING_"
            assertTrue((observations[prefix + "CHECKED_BOUND"] ?: 0L) > 0L)
            assertTrue(
                (observations[prefix + "BOUND_PRUNE"] ?: 0L) +
                    (observations[prefix + "ATTAINED_OPTIMUM"] ?: 0L) > 0L,
            )
        }
    }

    @Test
    fun `exact linear authority traversal should reserve coverage beyond 512 MiB when funded`() {
        val (source, funding) = largeConditionTraversalFixture(allocationLimit = Long.MAX_VALUE)
        LinearAuthorityTraversal(
            source = source,
            budget = SourceLpBudget(funding = funding),
            cancellation = ExecutionControl.Never,
            onIncumbent = {},
            incumbent = { null },
        ).use { adapter ->
            val node = rootNode(id = 0L)
            repeat(65) {
                val branch = assertNotNull(adapter.beforeEvaluation(node, ExecutionControl.Never))
                assertEquals(2, branch.children.size)
            }
            assertNull(adapter.allocationStop)
            assertTrue(funding.allocated > 512L * 1024L * 1024L)
        }
    }

    @Test
    fun `exact linear authority traversal should stop with budget exhausted when funding rejects a split`() {
        val (source, funding) = largeConditionTraversalFixture(allocationLimit = 10_000_000L)
        LinearAuthorityTraversal(
            source = source,
            budget = SourceLpBudget(funding = funding),
            cancellation = ExecutionControl.Never,
            onIncumbent = {},
            incumbent = { null },
        ).use { adapter ->
            val node = rootNode(id = 0L)
            val first = assertNotNull(adapter.beforeEvaluation(node, ExecutionControl.Never))
            assertEquals(2, first.children.size)
            assertNull(adapter.allocationStop)

            val second = assertNotNull(adapter.beforeEvaluation(node, ExecutionControl.Never))
            assertTrue(second.children.isEmpty())
            assertEquals(TerminationReason.BudgetExhausted, adapter.allocationStop)
        }
    }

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
        LinearAuthorityTraversal(
            source = model.context,
            budget = budget,
            cancellation = ExecutionControl.Never,
            onIncumbent = {},
            incumbent = { standing },
            numerical = search,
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
        LinearAuthorityTraversal(
            source = model.context,
            budget = budget,
            cancellation = ExecutionControl.Never,
            onIncumbent = {},
            incumbent = { standing },
            numerical = search,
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
        LinearAuthorityTraversal(
            source = model.context,
            budget = budget,
            cancellation = ExecutionControl.Never,
            onIncumbent = {},
            incumbent = { standing },
            numerical = search,
        ).use { adapter ->
            val terminal = BnbEngine(adapter).run(ExecutionControl.Never)

            assertIs<BnbTerminal.Optimal>(terminal)
            assertEquals(0L, adapter.pendingLeaves)
        }
    }

    private fun largeConditionTraversalFixture(allocationLimit: Long): Pair<SourceProofContext, SourceLpFunding> {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val reals = List(16_384) { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
        val lower = LinkedHashMap<SourceCoordinate, BigFraction>(reals.size * 2)
        val upper = LinkedHashMap<SourceCoordinate, BigFraction>(reals.size * 2)
        for (coord in reals) {
            lower[coord] = BigFraction.ZERO
            upper[coord] = BigFraction.ONE
        }
        val scope = SourceScope(
            SourceRevision("coverage-funding", "exact-affine"),
            condition = SourceCondition(lower = lower, upper = upper),
            objective = SourceObjective("x", ObjectiveSense.MINIMIZE),
        )
        val source = SourceProofContext(
            scope,
            (listOf(bool) + reals).toSet(),
            emptyMap(),
            mapOf(reals[0] to BigFraction.ONE),
        )
        return source to SourceLpFunding(Long.MAX_VALUE, allocationLimit)
    }
}

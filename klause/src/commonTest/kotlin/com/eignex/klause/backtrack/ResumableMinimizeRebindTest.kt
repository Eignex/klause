package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ResumableMinimizeRebindTest {
    @Test
    fun `rebind should prove the same optimum after an exhausted fragment`() {
        val objective = LinearObjective(boolWeights = longArrayOf(-1L))
        val solver = BacktrackSolver(Problem(1, 0, emptyArray(), emptyArray()).bake())

        ResumableMinimize(solver, objective,
            BacktrackParams(randomSeed = 0L), pausable = false, rebindable = true).use { search ->
            repeat(3) {
                if (it > 0) search.rebind(Assumptions.None, 100L)
                val result = assertIs<MinimizeResult.Optimal>(
                    search.runSlice(ExecutionControl.Never, 1000L, 100L) {},
                )
                assertEquals(-1.0, result.objective)
            }
        }
    }

    @Test
    fun `rebind should preserve a restricted optimum after LP bounding`() {
        val weights = intArrayOf(6, 7, 2, 3, 5, 9, 4, 3, 4)
        val profits = longArrayOf(7, 5, 4, 3, 8, 6, 5, 8, 6)
        val problem = intProblem(
            Linear(weights.copyOf(), IntArray(weights.size) { it }, LinearOp.LE, 25),
            *Array(weights.size) { IntDomain(0, 1) },
        ).bake()
        val objective = LinearObjective(intCoefficients = LongArray(profits.size) { -profits[it] })
        val params = BacktrackParams(
            cancellation = object : ExecutionControl() {
                override val workScheduled = true
            },
            randomSeed = 62L,
            lubyRestartBase = 1,
            relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, boundEvery = 1, rootMaxWork = 100_000L)),
        )

        ResumableMinimize(BacktrackSolver(problem), objective, params, rebindable = true).use { search ->
            val initialResult = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 100000L) {}
            val initial = assertIs<MinimizeResult.Optimal>(
                initialResult,
                if (initialResult == null) {
                    "initial slice: work=${search.work}, root=${search.stats.lp.rootWorkOps.sum}, " +
                        "node=${search.stats.lp.workOps.sum}, overhead=${search.stats.lp.overheadOps.sum}, " +
                        "bound=${search.stats.lp.rootBound}, spent=${search.stats.lp.workAllowanceSpent}"
                } else null,
            )
            assertEquals(-38.0, initial.objective)

            search.rebind(Assumptions.None.withInt(0, 0), 100000L)
            val restrictedResult = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 100000L) {}
            val restricted = assertIs<MinimizeResult.Optimal>(
                restrictedResult,
                if (restrictedResult == null) {
                    "restricted slice: work=${search.work}, root=${search.stats.lp.rootWorkOps.sum}, " +
                        "node=${search.stats.lp.workOps.sum}, overhead=${search.stats.lp.overheadOps.sum}, " +
                        "bound=${search.stats.lp.rootBound}, spent=${search.stats.lp.workAllowanceSpent}"
                } else null,
            )
            assertEquals(-36.0, restricted.objective)
            assertEquals(0L, restricted.sample.ints[0])
            assertTrue(weights.indices.sumOf { weights[it] * restricted.sample.ints[it] } <= 25L)
            assertEquals(-36L, objective.evaluateLong(restricted.sample))
        }
    }

    @Test
    fun `a rebindable search should reject a starting witness equal to its cutoff`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(
            randomSeed = 0L,
            valueSelector = IndomainMin,
            relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = false)),
            objectiveBoundSupplier = { 5.0 },
        )
        val offers = mutableListOf<Double>()

        ResumableMinimize(
            BacktrackSolver(problem), objective, params, rebindable = true,
            initialCandidate = Sample(BooleanArray(0), longArrayOf(5L)),
        ).use { search ->
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { offers += it.objective }
        }

        assertEquals(listOf(0.0), offers)
    }

    // The cutoff row alone fixes no item here: only the knapsack row, which the relaxation reads, rules out
    // dropping item 0.
    @Test
    fun `finite cutoff LP fixings should preserve improving source assignments across rebind`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 1) },
            arrayOf(Linear(intArrayOf(2, 5, 5), intArrayOf(0, 1, 2), LinearOp.LE, 7))).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-8, -7, -6), constant = 15L)
        var observedSession: PropagationSession? = null
        val params = FiniteCutoffKnapsackFixture.params.copy(
            objectiveBoundSupplier = { 3.0 },
            clauseExchange = onSearchStart { observedSession = it },
        )

        ResumableMinimize(BacktrackSolver(problem), objective, params, pausable = false, rebindable = true).use {
            val initial = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, 1000L, 100000L) {})
            assertEquals(0.0, initial.objective)
            assertEquals(1L, assertNotNull(observedSession).intDomain(0).min)

            it.rebind(Assumptions.None.withInt(1, 0), 100000L)
            val restricted = assertIs<MinimizeResult.BestFound>(
                it.runSlice(ExecutionControl.Never, 1000L, 100000L) {},
            )
            assertEquals(TerminationReason.SearchExhausted, restricted.reason)
            assertEquals(1.0, restricted.objective)
        }
    }

    @Test
    fun `a rebind should admit points no better than an earlier fragment incumbent`() {
        val problem = equalPair().bake()
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
            objectiveBoundSupplier = { 7.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1)), params,
            pausable = false, rebindable = true).use {
            assertEquals(0.0, assertIs<MinimizeResult.BestFound>(
                it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            ).objective)
            it.rebind(Assumptions.None.withInt(0, 2), 100_000L)
            val rebound = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {
            })

            assertEquals(4.0, rebound.objective)
            assertEquals(TerminationReason.SearchExhausted, rebound.reason)
        }
    }

    @Test
    fun `a rebind should hold the cutoff row at the conditioned root above its assumptions`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0))).bake()
        var cutoff = Double.POSITIVE_INFINITY
        val attempts = AttemptUpperBounds(0)
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
            objectiveBoundSupplier = { cutoff }, branchObserver = attempts,
            clauseExchange = attempts.exchange)

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1, 1)), params,
            pausable = false, rebindable = true).use {
            assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            cutoff = 2.0
            it.rebind(Assumptions.None.withInt(2, 0), 100_000L)
            attempts.bounds.clear()
            val rebound = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {
            })

            assertEquals(0.0, rebound.objective)
            assertTrue(attempts.bounds.isNotEmpty() && attempts.bounds.all { b -> b != null && b <= 1L },
                "${attempts.bounds}")
        }
    }

    @Test
    fun `a repair cutoff that would loosen the held cutoff row should be rejected`() {
        val problem = equalPair().bake()
        var exact = BigFraction.ofLong(5L)
        val params = BacktrackParams(randomSeed = 0L, objectiveBoundSupplier = { 7.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1)), params,
            pausable = false, rebindable = true, exactObjectiveBoundSupplier = { exact }).use {
            assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            exact = BigFraction.ofLong(6L)
            it.rebind(Assumptions.None, 100_000L)

            assertFailsWith<IllegalArgumentException> { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }
        }
    }

    @Test
    fun `a clause learned under one neighbourhood should not constrain the next`() {
        val problem = intProblem(Array(4) { IntDomain(0, 3) }, AllDifferent(intArrayOf(1, 2, 3))).bake()
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMin,
            objectiveBoundSupplier = { 6.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1)),
            params, pausable = false, rebindable = true).use {
            it.rebind(Assumptions.None.withInt(0, 3), 100_000L)
            val refuted = assertIs<MinimizeResult.Unknown>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            assertEquals(TerminationReason.SearchExhausted, refuted.reason)
            it.rebind(Assumptions.None.withInt(0, 0).withInt(1, 0).withInt(2, 1), 100_000L)
            val found = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertEquals(listOf(0L, 0L, 1L, 2L), found.sample.ints.toList())
        }
    }

    @Test
    fun `a clause learned on the native lane under one neighbourhood should not constrain the next`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        )).bake()
        val params = BacktrackParams(randomSeed = 0L, nativeSat = true, variableSelector = InputOrder,
            valueSelector = IndomainMin, objectiveBoundSupplier = { 5.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(longArrayOf(3, 1, 1, 1)), params,
            pausable = false, rebindable = true).use {
            it.rebind(Assumptions.None.withBool(0, true), 100_000L)
            val refuted = assertIs<MinimizeResult.Unknown>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            assertEquals(TerminationReason.SearchExhausted, refuted.reason)
            it.rebind(Assumptions.None.withBool(0, false).withBool(1, false), 100_000L)
            val found = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertEquals(listOf(false, false, true, true), found.sample.bools.toList())
        }
    }

    @Test
    fun `a unit learned under one neighbourhood should not hold in the next`() {
        val problem = Problem(3, 0, emptyArray(), arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false))),
        )).bake()
        for (native in listOf(false, true)) {
            val params = BacktrackParams(randomSeed = 0L, nativeSat = native, variableSelector = InputOrder,
                valueSelector = IndomainMax, objectiveBoundSupplier = { Double.POSITIVE_INFINITY })

            ResumableMinimize(BacktrackSolver(problem), LinearObjective(longArrayOf(0, -1, 0)), params,
                pausable = false, rebindable = true).use {
                it.rebind(Assumptions.None.withBool(0, true), 100_000L)
                val first = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
                assertEquals(0.0, assertIs<MinimizeResult.BestFound>(first).objective)
                it.rebind(Assumptions.None.withBool(0, false), 100_000L)
                val found = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}

                assertEquals(-1.0, assertIs<MinimizeResult.BestFound>(found).objective, "nativeSat=$native")
            }
        }
    }

    @Test
    fun `a repair should reach the optimum its neighbourhood admits past a clause learned above the binding`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, false))),
        )).bake()
        val params = BacktrackParams(randomSeed = 0L, nativeSat = false, variableSelector = InputOrder,
            valueSelector = IndomainMin, objectiveBoundSupplier = { Double.POSITIVE_INFINITY })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(longArrayOf(0, 1, 5, 0)), params,
            pausable = false, rebindable = true).use {
            it.rebind(Assumptions.None.withBool(0, true), 100_000L)
            val found = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertEquals(1.0, found.objective)
            assertEquals(TerminationReason.SearchExhausted, found.reason)
        }
    }

    @Test
    fun `a repair should reach the optimum its neighbourhood admits under a cutoff over terms the binding fixes`() {
        val problem = Problem(0, 5, Array(5) { IntDomain(0, 3) }, arrayOf<Factor>(
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 3),
            Linear(intArrayOf(1, 1), intArrayOf(3, 4), LinearOp.GE, 3),
        )).bake()
        val params = BacktrackParams(randomSeed = 0L, nativeSat = false, variableSelector = InputOrder,
            valueSelector = IndomainMin, objectiveBoundSupplier = { 10.5 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(2, 1, 2, 1, 2)),
            params, pausable = false, rebindable = true).use {
            it.rebind(Assumptions.None.withInt(0, 2), 100_000L)
            val found = assertIs<MinimizeResult.BestFound>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertEquals(listOf(2L, 3L, 0L, 3L, 0L), found.sample.ints.toList())
            assertEquals(TerminationReason.SearchExhausted, found.reason)
        }
    }

    @Test
    fun `rebinding a refuted neighbourhood should report it refuted again`() {
        val problem = intProblem(Array(4) { IntDomain(0, 3) }, AllDifferent(intArrayOf(1, 2, 3))).bake()
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMin,
            objectiveBoundSupplier = { 6.0 })

        ResumableMinimize(BacktrackSolver(problem), LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1)),
            params, pausable = false, rebindable = true).use {
            repeat(2) { _ ->
                it.rebind(Assumptions.None.withInt(0, 3), 100_000L)
                val refuted = assertIs<MinimizeResult.Unknown>(
                    it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                )

                assertEquals(TerminationReason.SearchExhausted, refuted.reason)
            }
        }
    }

    @Test
    fun `a cancelled repair binding should end without an exhaustion claim`() {
        val problem = intProblem(Array(4) { IntDomain(0, 3) }, AllDifferent(intArrayOf(1, 2, 3))).bake()
        var polls = 0
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = ++polls > 3
        }

        BacktrackSolver(problem).openRepair(LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1)),
            BacktrackParams(randomSeed = 0L)).use { repair ->
            repair.begin(Assumptions.None.withInt(0, 3), 100_000L, 6.0, stop)
            val step = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

            assertNull(step.sample)
            assertEquals(TerminationReason.Cancelled, step.reason)
        }
    }

    @Test
    fun `raw repair should reject an increasing or NaN cutoff`() {
        val fixture = FiniteCutoffKnapsackFixture
        for (invalid in listOf(5.0, Double.NaN)) {
            var cutoff = 4.0
            val params = fixture.params.copy(objectiveBoundSupplier = { cutoff })
            ResumableMinimize(
                BacktrackSolver(fixture.problem),
                fixture.objective,
                params,
                pausable = false,
                rebindable = true,
            ).use { search ->
                assertIs<MinimizeResult.BestFound>(
                    search.runSlice(ExecutionControl.Never, 1000L, 100000L) {},
                )
                cutoff = invalid
                search.rebind(Assumptions.None.withInt(0, 2), 100000L)
                assertFailsWith<IllegalArgumentException> {
                    search.runSlice(ExecutionControl.Never, 1000L, 100000L) {}
                }
            }
        }
    }

    @Test
    fun `rebind should clear an indeterminate verdict after a resolved fragment`() {
        val fixture = UnresolvedRealLeafFixture(false)
        fixture.acceptProof = { _, _ -> false }

        ResumableMinimize(fixture.solver, fixture.objective, fixture.params, rebindable = true).use { search ->
            val first = assertIs<MinimizeResult.Unknown>(
                search.runSlice(ExecutionControl.Never, 1000L, 100L) {},
            )
            assertEquals(TerminationReason.RepresentationDeclined, first.reason)

            fixture.acceptProof = { _, _ -> true }
            search.rebind(Assumptions.None, 100L)
            val second = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, 1000L, 100L) {},
            )
            assertEquals(0.5, second.objective)
        }
        assertEquals(fixture.opened, fixture.closed)
    }
}

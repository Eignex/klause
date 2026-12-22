package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.engine.LpQueryRoute
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BacktrackSolverRepairTest {
    @Test
    fun `deferred repair should reserve part of a bounded LP first slice for CP`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 5) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
        )).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 1L))
        val pins = Assumptions.None.withInt(0, 2L)
        val params = BacktrackParams(randomSeed = 0L, lpPlan = LpPlan(bounding = true))
        val offers = mutableListOf<Long>()
        val context = LpSolveContext(onQuery = { offers.add(it.workLimit) })

        BacktrackSolver(problem, context).openRepair(objective, params, deferredPreparation = true).use { repair ->
            assertTrue(repair.prepare(ExecutionControl.Never, 10_000L))
            assertTrue(repair.beginExact(pins, 100L, BigFraction.ofLong(8L), ExecutionControl.Never))
            val step = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 32L)

            assertNotNull(step.sample)
            assertTrue(offers.first() in 1L..16L * LP_WORK_PER_NODE)
        }
    }

    @Test
    fun `deferred repair should run its first LP query on the bound scope`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 5) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
        )).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 1L))
        val pins = Assumptions.None.withInt(0, 2L)
        val params = BacktrackParams(
            randomSeed = 0L,
            lpPlan = LpPlan(bounding = true, probe = true, lbTreeSearch = true),
        )
        val scopedQueries = mutableListOf<Boolean>()
        val context = LpSolveContext(onQuery = { query ->
            val model = query.model
            val x = (0 until model.n).firstOrNull { model.costD(it) == 2.0 }
            val xPinned = if (x != null) model.fixed(x) && model.loShiftD(x) + model.lowerD(x) == 2.0
            else model.objConstantD >= 4.0
            scopedQueries += query.route != LpQueryRoute.SESSION && xPinned
        })

        BacktrackSolver(problem, context).openRepair(objective, params, deferredPreparation = true).use { repair ->
            assertTrue(repair.prepare(ExecutionControl.Never, 10_000L))
            assertTrue(repair.beginExact(pins, 100L, BigFraction.ofLong(8L), ExecutionControl.Never))
            val step = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 10_000L)

            assertEquals(2L, assertNotNull(step.sample).intValue(0))
            assertTrue(scopedQueries.isNotEmpty())
            assertTrue(scopedQueries.all { it })
        }
    }

    @Test
    fun `deferred repair should resume an interrupted assumption rebind`() {
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 5), IntDomain(0, 5)), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L))
        val pins = Assumptions.None.withInt(0, 2L).withInt(1, 3L)
        val cutoff = BigFraction.ofLong(9L)
        val stop = object : ExecutionControl() {
            private var polls = 0
            override fun isCancelled(): Boolean = ++polls >= 3
        }

        BacktrackSolver(problem).openRepair(objective,
            BacktrackParams(randomSeed = 0L), deferredPreparation = true).use { repair ->
            assertTrue(repair.prepare(ExecutionControl.Never, 10_000L))
            assertFalse(repair.beginExact(pins, 100L, cutoff, stop))
            assertTrue(repair.beginExact(pins, 100L, cutoff, ExecutionControl.Never))
            val result = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 10_000L)

            assertEquals(listOf(2L, 3L), assertNotNull(result.sample).ints.toList())
        }
    }

    @Test
    fun `deferred repair should resume preparation and assumption binding under narrow grants`() {
        val domains = Array(384) { IntDomain(0, 4) }
        val problem = Problem(0, domains.size, domains, emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = LongArray(domains.size).apply { this[0] = 1L })
        val pins = Assumptions.None.withInt(0, 2L).withInt(1, 1L).withInt(2, 3L)
        val cutoff = BigFraction.ofLong(4L)

        BacktrackSolver(problem).openRepair(objective,
            BacktrackParams(randomSeed = 0L), deferredPreparation = true).use { repair ->
            assertFalse(repair.prepare(ExecutionControl.Never, 1L))
            assertTrue(repair.prepare(ExecutionControl.Never, 10_000L))
            assertFalse(repair.beginExact(pins, 100L, cutoff, ExecutionControl.Never, work = 1L))
            var bindingPolls = 0
            val interrupted = object : ExecutionControl() {
                override fun isCancelled(): Boolean = ++bindingPolls >= 3
            }
            assertFalse(repair.beginExact(pins, 100L, cutoff, interrupted, work = 10_000L))
            assertTrue(bindingPolls >= 3)
            val committed = (0 until 16).any {
                repair.beginExact(pins, 100L, cutoff, ExecutionControl.Never, work = 1L)
            }
            assertTrue(committed)
            val sample = assertNotNull(repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 10_000L).sample)

            assertEquals(listOf(2L, 1L, 3L), sample.ints.take(3))
        }
    }

    @Test
    fun `exact repair should distinguish both sides of a rational cutoff from equality`() {
        val problem = Problem(0, 0, emptyArray(), arrayOf(
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0),
        ), numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0)).bake()
        val third = BigFraction.ofLong(3L).reciprocal()
        val epsilon = BigFraction.ofLong(1L shl 60).reciprocal()
        val params = BacktrackParams(randomSeed = 0L, toleranceCheck = { true })

        for (sign in listOf(-1L, 1L)) {
            val objective = LinearObjective(realCoefficients = doubleArrayOf(sign.toDouble()))
            val value = third * BigFraction.ofLong(sign)
            for (offset in listOf(-1L, 0L, 1L)) {
                val cutoff = value + epsilon * BigFraction.ofLong(offset)
                BacktrackSolver(problem).openRepair(objective, params).use { repair ->
                    repair.beginExact(Assumptions.None, 100L, cutoff, ExecutionControl.Never)
                    val result = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

                    assertEquals(TerminationReason.SearchExhausted, result.reason)
                    if (offset > 0L) {
                        assertEquals(third, assertNotNull(result.sample).exactReals?.single())
                    } else assertNull(result.sample)
                }
            }
        }
    }

    @Test
    fun `repair should rebind and learn integer rows when integer row learning is requested`() {
        val problem = Problem(
            0,
            3,
            arrayOf(IntDomain(0, 6), IntDomain(0, 12), IntDomain(0, 24)),
            listOf(
                Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
                Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            ),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, 0L, 0L))
        val params = BacktrackParams(randomSeed = 0L, integerRowLearning = true, valueSelector = IndomainMax)

        BacktrackSolver(problem).openRepair(objective, params).use { repair ->
            val first = repair.repairStep(Assumptions.None.withInt(2, 7L), 1_000L, 100.0, ExecutionControl.Never)
            val second = repair.repairStep(Assumptions.None.withInt(2, 11L), 1_000L, 100.0, ExecutionControl.Never)

            assertEquals(1L, assertNotNull(first.sample).intValue(0))
            assertEquals(2L, assertNotNull(second.sample).intValue(0))
            assertTrue((repair.stats.search.learning["learningIntegerAdmitted"] ?: 0L) > 0L)
        }
    }

    @Test
    fun `repair should name integer pins in explanations and keep the root across rebinds`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 3)), emptyList()).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(-1L))
        var initializations = 0
        fun peerComponent(): SearchComponent = object : SearchComponent {
            override fun initialize(context: SearchContext): ComponentResult {
                initializations++
                return ComponentResult.Consistent
            }

            override fun propagate(context: SearchContext): ComponentResult {
                if (context.boolValue(0) == true &&
                    context.intLowerBound(0) == 3L &&
                    context.intUpperBound(0) == 3L
                ) {
                    val premise = SearchAtomPremise.All(
                        listOf(
                            SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                            context.intLowerBoundPremise(0),
                            context.intUpperBoundPremise(0),
                        ),
                    )
                    return ComponentResult.Conflict(context.explainAtoms(premise))
                }
                return ComponentResult.Consistent
            }

            override fun check(context: SearchContext): ComponentCheck =
                if (context.boolValue(0) == true && context.intLowerBound(0) == 0L && context.intUpperBound(0) == 0L) {
                    ComponentCheck.Feasible
                } else {
                    ComponentCheck.Infeasible()
                }
        }
        val params = BacktrackParams(
            randomSeed = 0L,
            valueSelector = IndomainMax, componentFactory = { listOf(peerComponent()) },
        )
        val solver = BacktrackSolver(problem)

        val fresh = solver.openRepair(objective, params).use { repair ->
            repair.repair(Assumptions.None.withInt(0, 0L), 1_000L, Double.POSITIVE_INFINITY, ExecutionControl.Never)
        }
        initializations = 0
        val rebound = solver.openRepair(objective, params).use { repair ->
            assertNull(
                repair.repair(
                    Assumptions.None.withInt(0, 3L),
                    1_000L,
                    Double.POSITIVE_INFINITY,
                    ExecutionControl.Never,
                ),
            )
            repair.repair(Assumptions.None.withInt(0, 0L), 1_000L, Double.POSITIVE_INFINITY, ExecutionControl.Never)
        }

        assertNotNull(fresh)
        assertNotNull(rebound)
        assertEquals(fresh.bools.toList(), rebound.bools.toList())
        assertEquals(fresh.ints.toList(), rebound.ints.toList())
        assertEquals(1, initializations)
    }

    @Test
    fun `repair should name propagated integer pin consequences in explanations`() {
        val problem = Problem(
            1,
            2,
            arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            listOf(Linear(intArrayOf(-1, 1), intArrayOf(0, 1), LinearOp.GE, 0)),
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(-1L))
        var rejectedTrueOnThree = 0
        fun peerComponent(): SearchComponent = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult {
                if (context.boolValue(0) == true && context.intLowerBound(1)?.let { it >= 3L } == true) {
                    rejectedTrueOnThree++
                    val premise = SearchAtomPremise.All(
                        listOf(
                            SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                            context.intLowerBoundPremise(1),
                        ),
                    )
                    return ComponentResult.Conflict(context.explainAtoms(premise))
                }
                return ComponentResult.Consistent
            }

            override fun check(context: SearchContext): ComponentCheck =
                if (context.boolValue(0) == true && context.intLowerBound(0) == 0L && context.intUpperBound(0) == 0L) {
                    ComponentCheck.Feasible
                } else {
                    ComponentCheck.Infeasible()
                }
        }
        val params = BacktrackParams(
            randomSeed = 0L,
            valueSelector = IndomainMax, componentFactory = { listOf(peerComponent()) },
        )
        val solver = BacktrackSolver(problem)

        val fresh = solver.openRepair(objective, params).use { repair ->
            repair.repair(Assumptions.None.withInt(0, 0L), 1_000L, Double.POSITIVE_INFINITY, ExecutionControl.Never)
        }
        rejectedTrueOnThree = 0
        val rebound = solver.openRepair(objective, params).use { repair ->
            assertNull(
                repair.repair(
                    Assumptions.None.withInt(0, 3L),
                    1_000L,
                    Double.POSITIVE_INFINITY,
                    ExecutionControl.Never,
                ),
            )
            val point = repair.repair(
                Assumptions.None.withInt(0, 0L),
                1_000L,
                Double.POSITIVE_INFINITY,
                ExecutionControl.Never,
            )
            assertNull(
                repair.repair(
                    Assumptions.None.withInt(0, 3L),
                    1_000L,
                    Double.POSITIVE_INFINITY,
                    ExecutionControl.Never,
                ),
            )
            point
        }

        assertNotNull(fresh)
        assertNotNull(rebound)
        assertEquals(fresh.bools.toList(), rebound.bools.toList())
        assertEquals(fresh.ints.toList(), rebound.ints.toList())
    }

    @Test
    fun `exact repair should admit a wide integer improvement tied in floating point`() {
        val value = 9_007_199_254_740_992L
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val problem = Problem(0, 1, arrayOf(IntDomain(value, value + 2L)), emptyArray()).bake()
        val cutoff = BigFraction.ofLong(value + 1L)

        BacktrackSolver(problem).openRepair(objective, BacktrackParams(randomSeed = 0L)).use { repair ->
            repair.beginExact(Assumptions.None, 100L, cutoff, ExecutionControl.Never)
            val result = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

            assertEquals(value, assertNotNull(result.sample).ints.single())
            assertEquals(TerminationReason.SearchExhausted, result.reason)
        }
    }

    @Test
    fun `exact repair should reject a rational loosening within the same floating value`() {
        val third = BigFraction.ofLong(3L).reciprocal()
        val epsilon = BigFraction.ofLong(1L shl 60).reciprocal()
        val solver = BacktrackSolver(Problem(0, 0, emptyArray(), emptyArray()).bake())
        solver.openRepair(LinearObjective(), BacktrackParams(randomSeed = 0L)).use { repair ->
            repair.beginExact(Assumptions.None, 100L, third, ExecutionControl.Never)

            assertFailsWith<IllegalArgumentException> {
                repair.beginExact(Assumptions.None, 100L, third + epsilon, ExecutionControl.Never)
            }
        }
    }

    @Test
    fun `exact repair should preserve scaled source direction across sibling reseeding`() {
        for (sense in listOf("MIN", "MAX")) {
            val parsed = Mps.parse(
                "NAME SCALED\nOBJSENSE\n $sense\nROWS\n N COST\n E R\nCOLUMNS\n" +
                    " M0 'MARKER' 'INTORG'\n I COST 0.1 R 1\n M1 'MARKER' 'INTEND'\n" +
                    " X R 3\nRHS\n RHS R 1 COST -0.2\nBOUNDS\n" +
                    " BV B I\n LO B X 0\n UP B X 1\nENDATA",
                SemanticOverrides(feasibilityTolerance = SourceTolerance()),
            )
            val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
            val compiled = parsed.toProblem(semanticOverrides = exact)
            val source = assertNotNull(parsed.toLinearSourceProblem(exact))
            val sourceObjective = assertNotNull(compiled.objective).toLinearObjective()
            val objective = if (compiled.maximize) sourceObjective.negated() else sourceObjective
            val epsilon = BigFraction.ofLong(1L shl 60).reciprocal()
            val first = if (compiled.maximize) 1L else 0L
            val second = 1L - first
            BacktrackSolver(compiled.model.bake()).openRepair(objective,
                BacktrackParams(randomSeed = 0L)).use { repair ->
                val cutoff = if (compiled.maximize) BigFraction.ofLong(-2L) + epsilon
                else BigFraction.ofLong(3L) + epsilon
                repair.beginExact(Assumptions(ints = mapOf(0 to first)), 100L, cutoff, ExecutionControl.Never)
                val a = assertNotNull(repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L).sample)
                repair.beginExact(Assumptions(ints = mapOf(0 to second)), 100L, cutoff, ExecutionControl.Never)
                val b = assertNotNull(repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L).sample)

                val (aValues, bValues) = listOf(a, b).map { sample ->
                    val reals = assertNotNull(sample.exactReals)
                    compiled.columns.map { if (it.real) reals[it.id] else BigFraction.ofLong(sample.ints[it.id]) }
                }
                assertEquals(10L, compiled.objectiveScale)
                assertEquals(if (compiled.maximize) "3/10" else "1/5",
                    assertNotNull(source.checkMpsWitness(aValues)).objective.toString())
                assertEquals(if (compiled.maximize) "1/5" else "3/10",
                    assertNotNull(source.checkMpsWitness(bValues)).objective.toString())
            }
        }
    }

    @Test
    fun `repair should leave an unconsumed improving ray unavailable`() {
        val model = Problem(0, 0, emptyArray(), emptyArray(), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(Double.POSITIVE_INFINITY)).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        BacktrackSolver(model).openRepair(objective, BacktrackParams(randomSeed = 0L)).use { repair ->
            val step = repair.repairStep(Assumptions.None, 100L, -1.0, ExecutionControl.Never)

            assertEquals(TerminationReason.Unsupported, step.reason)
        }
    }

    @Test
    fun `repair should resume the same fragment after a cancelled slice`() {
        val objective = LinearObjective(boolWeights = longArrayOf(-1L, -2L))
        val solver = BacktrackSolver(Problem(2, 0, emptyArray(), emptyArray()).bake())
        solver.openRepair(objective, BacktrackParams(randomSeed = 0L)).use { repair ->
            repair.begin(Assumptions.None, 100L, 0.0, ExecutionControl.Never)

            val paused = repair.runSlice(ExecutionControl { true }, Long.MAX_VALUE, 1L)
            var completed = paused
            repeat(32) {
                if (completed.reason == null) completed = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L)
            }

            assertNull(paused.reason)
            assertEquals(TerminationReason.SearchExhausted, completed.reason)
            assertEquals(-3.0, objective.evaluate(assertNotNull(completed.sample)))
        }
    }

    @Test
    fun `repair should keep lifetime cancellation terminal until another fragment begins`() {
        val objective = LinearObjective(boolWeights = longArrayOf(-1L))
        val solver = BacktrackSolver(Problem(1, 0, emptyArray(), emptyArray()).bake())
        var cancelled = false
        solver.openRepair(objective, BacktrackParams(randomSeed = 0L)).use { repair ->
            repair.begin(Assumptions.None, 100L, 0.0, ExecutionControl { cancelled })
            cancelled = true

            val stopped = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)
            cancelled = false
            val retained = repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)
            val next = repair.repair(Assumptions.None, 100L, 0.0, ExecutionControl.Never)

            assertEquals(TerminationReason.Cancelled, stopped.reason)
            assertEquals(stopped, retained)
            assertEquals(-1.0, objective.evaluate(assertNotNull(next)))
        }
    }

    @Test
    fun `repair should reset an expired slice before reseeding a sibling scope`() {
        val objective = LinearObjective(boolWeights = longArrayOf(-1L, -2L))
        val solver = BacktrackSolver(Problem(2, 0, emptyArray(), emptyArray()).bake())
        solver.openRepair(objective, BacktrackParams(randomSeed = 0L)).use { repair ->
            repair.begin(Assumptions(mapOf(0 to false), emptyMap()), 100L, 0.0, ExecutionControl.Never)
            repair.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 0L)

            val next = repair.repair(Assumptions(mapOf(1 to false), emptyMap()), 100L, 0.0, ExecutionControl.Never)

            assertEquals(true, assertNotNull(next).boolValue(0))
            assertEquals(false, next.boolValue(1))
        }
    }

    @Test
    fun `repair should reject an increasing or NaN cutoff`() {
        val objective = LinearObjective(boolWeights = longArrayOf(-1L))
        val solver = BacktrackSolver(Problem(1, 0, emptyArray(), emptyArray()).bake())

        for (invalid in listOf(1.0, Double.NaN)) {
            solver.openRepair(objective, BacktrackParams(randomSeed = 0L)).use { repair ->
                assertNotNull(repair.repair(Assumptions.None, 100L, 0.0, ExecutionControl.Never))
                assertFailsWith<IllegalArgumentException> {
                    repair.repair(Assumptions.None, 100L, invalid, ExecutionControl.Never)
                }
            }
        }
    }

    @Test
    fun `repair should compare wide discrete objectives to the cutoff exactly`() {
        val cutoff = -9_007_199_254_740_992.0
        val cutoffAsLong = -9_007_199_254_740_992L
        val solver = BacktrackSolver(Problem(1, 0, emptyArray(), emptyArray()).bake())

        for (weight in listOf(-9_007_199_254_740_993L, cutoffAsLong)) {
            val objective = LinearObjective(boolWeights = longArrayOf(weight))
            val improvingSourceValues = listOf(0L, weight).filter { it < cutoffAsLong }
            solver.openRepair(objective, BacktrackParams(randomSeed = 0L)).use { repair ->
                val sample = repair.repair(Assumptions.None, 100L, cutoff, ExecutionControl.Never)
                if (improvingSourceValues.isEmpty()) {
                    assertNull(sample)
                } else {
                    assertEquals(true, assertNotNull(sample).bools.single())
                    assertEquals(improvingSourceValues.single(), objective.evaluateLong(sample))
                }
            }
        }
    }

    @Test
    fun `repair should publish a second exact improvement with the same displayed score`() {
        val values = listOf(-9_007_199_254_740_992L, -9_007_199_254_740_993L)
        val problem = Problem(0, 1, arrayOf(IntDomain(values.min(), values.max())), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val offers = ArrayList<Long>()
        val params = BacktrackParams(
            randomSeed = 0L,
            valueSelector = IndomainMax,
            improvedSolutionSink = { sample, _ -> offers += sample.ints.single() },
        )

        BacktrackSolver(problem).openRepair(objective, params).use { repair ->
            val best = assertNotNull(
                repair.repair(Assumptions.None, 100L, Double.POSITIVE_INFINITY, ExecutionControl.Never),
            )
            assertEquals(values.min(), best.ints.single())
            assertEquals(values, offers)
        }
    }

    @Test
    fun `repair should reuse one session across pin sets and return each optimum`() {
        val factor = Cardinality.exactlyOne(
            intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true), Lit.make(3, true)),
        )
        val problem = Problem(4, 0, emptyArray(), listOf(factor))
        val objective = LinearObjective(boolWeights = longArrayOf(10L, 5L, 8L, 3L))
        val handle = BacktrackSolver(problem.bake()).openRepair(objective, BacktrackParams(randomSeed = 0L))

        val a = handle.repair(
            Assumptions(mapOf(2 to false, 3 to false), emptyMap()),
            2_000L,
            Double.POSITIVE_INFINITY,
            ExecutionControl.Never,
        )
        assertNotNull(a)
        assertEquals(5.0, objective.evaluate(a))

        val b = handle.repair(
            Assumptions(mapOf(0 to false, 1 to false), emptyMap()),
            2_000L,
            Double.POSITIVE_INFINITY,
            ExecutionControl.Never,
        )
        assertNotNull(b)
        assertEquals(3.0, objective.evaluate(b))

        handle.close()
    }
}

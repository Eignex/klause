package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.openBounds
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.theory.checkAt
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class OpenExactNeighborhoodTest {
    private fun unitInterval() = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))

    private fun weightedPair() = realProblem(
        realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 3.0), LinearOp.EQ, 1.0),
        realLower = doubleArrayOf(0.0, 0.0),
        realUpper = doubleArrayOf(1.0, 1.0),
    )

    private fun OpenExactNeighborhood.checkBelow(upper: BigFraction) =
        check(ExactNeighborhoodCondition(emptyMap(), emptyMap(), mapOf(0 to upper)), ExecutionControl.Never)

    private fun OpenExactNeighborhood.solveFromGeneratedCenter(): SolveResult =
        search(adaptive = false, maximumMoves = 1).use { search ->
            search.advance(ExecutionControl.Never, 1000)
            search.solveResult(TerminationReason.BudgetExhausted)
        }

    private fun assertWitnessAt(value: BigFraction, result: ExactNeighborhoodResult) =
        assertEquals(value, assertIs<ExactNeighborhoodResult.Witness>(result).sample.exactReals?.single())

    @Test
    fun `real min max completion should publish a checked original source point`() {
        val source = Problem(0, 0, emptyArray(), arrayOf(ArrayMinMax.real(2, intArrayOf(0, 1), true)),
            numRealVars = 3, realLower = doubleArrayOf(0.0, 1.0, 0.0), realUpper = doubleArrayOf(2.0, 3.0, 3.0))
        val adapter = OpenExactNeighborhood(source, TheoryParams(maxInstructions = 1000, randomSeed = 17))

        val result = adapter.use { it.checkAt() }

        val point = assertIs<ExactNeighborhoodResult.Witness>(result).sample
        val coordinates = assertNotNull(point.exactReals)
        val maximum = if (coordinates[0] > coordinates[1]) coordinates[0] else coordinates[1]
        assertEquals(maximum, coordinates[2])
    }

    @Test
    fun `generated Boolean centers should respect required source root values`() {
        for (value in listOf(true, false)) {
            val source = realProblem(
                Clause(intArrayOf(Lit.make(0, value))),
                numBoolVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(1.0),
            )
            val adapter = OpenExactNeighborhood(source, TheoryParams())

            val result = adapter.solveFromGeneratedCenter()

            val sample = assertIs<SolveResult.Sat>(result).assignment
            assertEquals(value, sample.boolValue(0))
            assertEquals(BigFraction.ZERO, sample.exactReals?.single())
            assertEquals(1.0, result.stats.ls.completions.sum)
        }
    }

    @Test
    fun `explicit contrary Boolean pins should still refute after generated center preparation`() {
        val source = realProblem(
            Clause(intArrayOf(Lit.make(0, true))),
            numBoolVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val plan = source.componentPlan()
        val queries = RetainedLinearQueries(source, TheoryParams(), null) { stop, _ ->
            plan.search(source, emptyMap(), cancellation = stop)
        }

        queries.use {
            assertTrue(it.prepareBooleanCenter(ExecutionControl.Never))
            assertEquals(true, it.rootBooleanValue(0))
            val condition = ExactNeighborhoodCondition(mapOf(0 to false), emptyMap(), emptyMap())

            assertIs<ExactNeighborhoodResult.Refuted>(it.check(condition, ExecutionControl.Never))
            assertEquals(true, it.rootBooleanValue(0))
        }
    }

    @Test
    fun `generated Boolean centers should exclude retracted query assignments`() {
        val source = realProblem(numBoolVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val adapter = OpenExactNeighborhood(source, TheoryParams())
        val pinned = adapter.checkAt(booleans = mapOf(0 to true))
        assertTrue(assertIs<ExactNeighborhoodResult.Witness>(pinned).sample.boolValue(0))

        val result = adapter.solveFromGeneratedCenter()

        assertFalse(assertIs<SolveResult.Sat>(result).assignment.boolValue(0))
    }

    @Test
    fun `native neighborhood checking should keep the supplied runtime publication`() {
        val source = realProblem(realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val plan = source.prepareExecutionPlan(objective)
        val invocation = EngineInvocation(plan, ModelIdentity.of(source, objective), objective)
        val adapter = OpenExactNeighborhood(
            source,
            TheoryParams(openWorkLimit = 1000),
            objective,
            plan,
            invocation = { invocation },
        )
        val third = BigFraction.ofLong(3).reciprocal()

        val result = adapter.use { it.checkAt(point = mapOf(0 to third)) }

        val sample = assertIs<ExactNeighborhoodResult.Witness>(result).sample
        val publication = assertIs<CompletedEnginePublication.Witness>(
            assertNotNull(sample.witnessCertificate).publication,
        )
        assertSame(invocation, publication.invocation)
        assertEquals(sample, publication.sample)
        assertEquals(third.toDouble(), publication.value)
    }

    @Test
    fun `a refuted window should retract before a sibling witness`() {
        val model = realProblem(realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0))
        val adapter = OpenExactNeighborhood(model, TheoryParams())
        val third = BigFraction.ofLong(3).reciprocal()

        val refused = adapter.checkBelow(BigFraction.ZERO)
        val accepted = adapter.checkAt(point = mapOf(0 to third))

        assertIs<ExactNeighborhoodResult.Refuted>(refused)
        assertWitnessAt(third, accepted)
        adapter.close()
    }

    @Test
    fun `strict objective cutoffs should retract without changing source witnesses`() {
        val model = unitInterval()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val adapter = OpenExactNeighborhood(model, TheoryParams(), objective)
        val zero = mapOf(0 to BigFraction.ZERO)

        val refused = adapter.check(
            ExactNeighborhoodCondition(emptyMap(), zero, zero, BigFraction.ZERO),
            ExecutionControl.Never,
        )
        val accepted = adapter.check(
            ExactNeighborhoodCondition(emptyMap(), zero, zero, BigFraction.ONE),
            ExecutionControl.Never,
        )
        val sibling = adapter.checkAt(point = mapOf(0 to BigFraction.ONE))

        assertIs<ExactNeighborhoodResult.Refuted>(refused)
        val acceptedSample = assertIs<ExactNeighborhoodResult.Witness>(accepted).sample
        assertEquals(BigFraction.ZERO, acceptedSample.exactReals?.single())
        assertWitnessAt(BigFraction.ONE, sibling)
        assertEquals(BigFraction.ZERO, acceptedSample.exactReals?.single())
        adapter.close()
    }

    @Test
    fun `a wide condition should solve cleanly while an interrupted condition retracts before a sibling query`() {
        val model = unitInterval()
        val adapter = OpenExactNeighborhood(model, TheoryParams())
        val huge = BigFraction.of(parseBigInt("1" + "0".repeat(1300)), BIG_ONE)

        val admitted = adapter.checkBelow(huge)
        var spent = 0L
        val bounded = ExecutionControl({ spent >= 10L }, WorkMeter { spent += it })
        val interrupted = adapter.check(
            ExactNeighborhoodCondition(emptyMap(), mapOf(0 to BigFraction.ONE), mapOf(0 to huge)),
            bounded,
        )
        val sibling = adapter.checkAt(point = mapOf(0 to BigFraction.ZERO))

        assertIs<ExactNeighborhoodResult.Witness>(admitted)
        assertIs<ExactNeighborhoodResult.Undecided>(interrupted)
        assertWitnessAt(BigFraction.ZERO, sibling)
        adapter.close()
    }

    @Test
    fun `nested conditions should retract to their enclosing source scope`() {
        val model = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(2.0))
        val adapter = OpenExactNeighborhood(model, TheoryParams())

        adapter.withCondition(
            ExactNeighborhoodCondition(emptyMap(), mapOf(0 to BigFraction.ONE), emptyMap()),
            ExecutionControl.Never,
        ) {
            assertIs<ExactNeighborhoodResult.Refuted>(adapter.checkBelow(BigFraction.ZERO))
            assertIs<ExactNeighborhoodResult.Witness>(adapter.checkBelow(BigFraction.ONE))
        }
        val sibling = adapter.checkAt(point = mapOf(0 to BigFraction.ZERO))

        assertWitnessAt(BigFraction.ZERO, sibling)
        adapter.close()
    }

    @Test
    fun `closing one worker should preserve a sibling worker and its witness`() {
        val model = unitInterval()
        val first = OpenExactNeighborhood(model, TheoryParams())
        val second = OpenExactNeighborhood(model, TheoryParams())
        val zero = mapOf(0 to BigFraction.ZERO)
        val witness = assertIs<ExactNeighborhoodResult.Witness>(first.checkAt(point = zero)).sample

        first.close()

        assertFailsWith<IllegalStateException> { first.checkAt(point = zero) }
        assertIs<ExactNeighborhoodResult.Witness>(second.checkAt(point = zero))
        assertEquals(BigFraction.ZERO, witness.exactReals?.single())
        second.close()
    }

    @Test
    fun `cancellation after native work should retract the active bounds`() {
        val model = unitInterval()
        val adapter = OpenExactNeighborhood(model, TheoryParams())
        assertIs<ExactNeighborhoodResult.Witness>(adapter.checkAt())
        val before = adapter.work

        val interrupted = adapter.check(
            ExactNeighborhoodCondition(emptyMap(), mapOf(0 to BigFraction.ONE), emptyMap()),
            ExecutionControl { adapter.work > before + 1 },
        )
        val sibling = adapter.checkAt(point = mapOf(0 to BigFraction.ZERO))

        assertIs<ExactNeighborhoodResult.Undecided>(interrupted)
        assertWitnessAt(BigFraction.ZERO, sibling)
        adapter.close()
    }

    @Test
    fun `interrupted initialization should not renew the containing native allowance`() {
        val adapter = OpenExactNeighborhood(weightedPair(), TheoryParams(openWorkLimit = 1))

        adapter.use {
            val interrupted = it.checkAt(stop = ExecutionControl { it.work >= 1 })
            val sibling = it.checkAt()

            assertIs<ExactNeighborhoodResult.Undecided>(interrupted)
            assertIs<ExactNeighborhoodResult.Undecided>(sibling)
            assertEquals(1L, it.work)
        }
    }

    @Test
    fun `sibling queries should not renew committed Boolean decisions`() {
        val model = Problem(1, 0, emptyArray(), emptyArray())
        val adapter = OpenExactNeighborhood(model, TheoryParams(maxDecisions = 1))

        adapter.use {
            assertIs<ExactNeighborhoodResult.Witness>(it.checkAt())
            val sibling = it.checkAt()

            assertIs<ExactNeighborhoodResult.Undecided>(sibling)
            assertEquals(1L, it.stats.openTheory.openBoolDecisions)
        }
    }

    @Test
    fun `native completion should charge the current invocation meter`() {
        val adapter = OpenExactNeighborhood(weightedPair(), TheoryParams())
        var firstWork = 0L
        var siblingWork = 0L
        val first = ExecutionControl(accounting = WorkMeter { firstWork += it })
        val sibling = ExecutionControl(accounting = WorkMeter { siblingWork += it })
        val half = BigFraction.ofLong(2).reciprocal()

        adapter.use {
            assertIs<ExactNeighborhoodResult.Witness>(it.checkAt(point = mapOf(0 to BigFraction.ZERO), stop = first))
            val firstCharge = firstWork
            assertTrue(firstCharge > 0)
            assertIs<ExactNeighborhoodResult.Witness>(it.checkAt(point = mapOf(0 to half), stop = sibling))

            assertTrue(siblingWork > 0)
            assertEquals(firstCharge, firstWork)
        }
    }

    @Test
    fun `a sibling invocation should not rearm containing cancellation`() {
        var cancelled = false
        val model = unitInterval()
        val adapter = OpenExactNeighborhood(model, TheoryParams(cancellation = ExecutionControl { cancelled }))
        val zero = mapOf(0 to BigFraction.ZERO)

        adapter.use {
            assertIs<ExactNeighborhoodResult.Witness>(it.checkAt(point = zero))
            val spent = it.work
            cancelled = true
            val sibling = it.checkAt(point = zero)

            assertIs<ExactNeighborhoodResult.Undecided>(sibling)
            assertEquals(spent, it.work)
        }
    }

    @Test
    fun `completed native source preparation should survive interrupted initialization retries`() {
        val adapter = OpenExactNeighborhood(weightedPair(), TheoryParams())

        adapter.use {
            var preparedWork = 0L
            repeat(2) { attempt ->
                var operations = 0L
                val stop = object : ExecutionControl() {
                    private val meter = WorkMeter { units -> if (adapter.sourcePrepared) operations += units }
                    override fun isCancelled(): Boolean = operations > 0
                    override val accounting: WorkMeter get() = meter
                }
                val result = it.checkAt(stop = stop)

                assertIs<ExactNeighborhoodResult.Undecided>(result)
                assertTrue(operations > 0)
                assertTrue(it.sourcePrepared)
                if (attempt == 0) {
                    preparedWork = it.preparationWork
                } else {
                    assertEquals(preparedWork, it.preparationWork)
                }
            }
            val sibling = it.checkAt(point = mapOf(0 to BigFraction.ZERO))

            assertIs<ExactNeighborhoodResult.Witness>(sibling)
            assertTrue(preparedWork > 0)
            assertEquals(preparedWork, it.preparationWork)
        }
    }

    @Test
    fun `cancelled native source preparation should withhold its factory before a sibling query`() {
        val adapter = OpenExactNeighborhood(weightedPair(), TheoryParams())

        adapter.use {
            val interrupted = it.checkAt(stop = ExecutionControl { it.preparationWork > 0 })
            assertIs<ExactNeighborhoodResult.Undecided>(interrupted)
            assertFalse(it.sourcePrepared)
            val spent = it.preparationWork
            val sibling = it.checkAt(point = mapOf(0 to BigFraction.ZERO))

            assertIs<ExactNeighborhoodResult.Witness>(sibling)
            assertTrue(it.sourcePrepared)
            assertTrue(it.preparationWork > spent)
        }
    }

    @Test
    fun `empty model retries should keep an exhausted native allowance`() {
        val model = Problem(0, 0, emptyArray(), emptyArray())
        val adapter = OpenExactNeighborhood(model, TheoryParams(maxLeaves = 1))

        val first = adapter.checkAt()
        val second = adapter.checkAt()
        val third = adapter.checkAt()

        assertIs<ExactNeighborhoodResult.Witness>(first)
        assertIs<ExactNeighborhoodResult.Undecided>(second)
        assertIs<ExactNeighborhoodResult.Undecided>(third)
        assertEquals(1L, adapter.work)
        adapter.close()
    }

    @Test
    fun `a wide integer objective cutoff should keep its exact threshold`() {
        val wide = parseBigInt("9223372036854775808")
        val model = intProblem(openBounds(), Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, wide))
        val adapter = OpenExactNeighborhood(model, TheoryParams(), LinearObjective(intCoefficients = longArrayOf(1)))
        val threshold = BigFraction.of(wide, BIG_ONE)

        val refused = adapter.check(
            ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap(), threshold),
            ExecutionControl.Never,
        )
        val condition = ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap(), threshold + BigFraction.ONE)
        val accepted = adapter.check(condition, ExecutionControl.Never)

        assertIs<ExactNeighborhoodResult.Refuted>(refused)
        assertEquals(wide, assertIs<ExactNeighborhoodResult.Witness>(accepted).sample.exactIntValue(0))
        adapter.close()
    }

    @Test
    fun `real coordinate repair should preserve an exact fractional source witness`() {
        val model = realProblem(realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0))
        val search = OpenExactNeighborhood(model, TheoryParams()).search(false, maximumMoves = 4)

        search.advance(ExecutionControl.Never, Long.MAX_VALUE)

        val result = assertIs<SolveResult.Sat>(search.solveResult(TerminationReason.BudgetExhausted))
        assertEquals("1/3", result.assignment.exactReals?.single().toString())
        assertTrue(result.stats.ls.completionsRefuted.sum > 0)
    }

    @Test
    fun `integer repair should publish a source coordinate beyond Long`() {
        val wide = parseBigInt("9223372036854775808")
        val model = intProblem(openBounds(), Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, wide))
        val search = OpenExactNeighborhood(model, TheoryParams()).search(true, maximumMoves = 3)

        search.advance(ExecutionControl.Never, Long.MAX_VALUE)

        val result = assertIs<SolveResult.Sat>(search.solveResult(TerminationReason.BudgetExhausted))
        assertEquals(wide, result.assignment.exactIntValue(0))
        assertEquals(1.0, result.stats.ls.completions.sum)
    }

    @Test
    fun `continuous objective neighborhoods should keep witness only authority`() {
        val model = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(2.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val search = OpenExactNeighborhood(model, TheoryParams(), objective).search(false, maximumMoves = 5)

        search.advance(ExecutionControl.Never, Long.MAX_VALUE)

        val result = assertIs<MinimizeResult.BestFound>(search.minimizeResult(TerminationReason.BudgetExhausted))
        assertTrue(objective.evaluateExact(result.sample) < BigFraction.ZERO)
        assertTrue(result.sample.exactReals?.single()!! <= BigFraction.ofLong(2))
    }
}

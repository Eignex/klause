package com.eignex.klause.theory.completion

import com.eignex.klause.backtrack.tolerantReals
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.RecordingLpEngineFactory
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class HeldRealCompletionTest {
    @Test
    fun `a feasible point should keep every held coordinate`() {
        val problem = reals(2, row(1.0, 1.0, LinearOp.LE, 8.0))

        val completion = HeldRealCompletion(problem, intArrayOf(0, 1)).complete(point(3.3, 4.1), ExecutionControl.Never)

        assertEquals(listOf(3.3, 4.1), assertIs<Completion.Witness>(completion).sample.reals.toList())
    }

    @Test
    fun `a held coordinate should survive while the others are completed around it`() {
        val problem = reals(2, row(1.0, 1.0, LinearOp.EQ, 2.5))

        val completion = HeldRealCompletion(problem, intArrayOf(0)).complete(point(0.3, 0.0), ExecutionControl.Never)

        val sample = assertIs<Completion.Witness>(completion).sample
        val held = BigFraction.ofDouble(0.3)!!
        assertEquals(listOf(held, BigFraction.ofDouble(2.5)!! - held), sample.exactReals)
    }

    @Test
    fun `an infeasible point should move to the nearest completion`() {
        val problem = reals(2, row(1.0, 0.0, LinearOp.GE, 4.0), row(1.0, 1.0, LinearOp.LE, 10.0))

        val completion = HeldRealCompletion(problem, intArrayOf(0, 1)).complete(point(3.0, 5.0), ExecutionControl.Never)

        assertEquals(listOf(4.0, 5.0), assertIs<Completion.Witness>(completion).sample.reals.toList())
    }

    @Test
    fun `a discrete part without a completion should be refuted by its own rows`() {
        val problem = reals(1, Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0),
            LinearOp.GE, 12.0))

        val completion = HeldRealCompletion(problem, intArrayOf(0)).complete(point(1.0), ExecutionControl.Never)

        assertEquals(listOf(0), assertIs<Completion.Refuted>(completion).factors.toList())
    }

    @Test
    fun `a point that violates a fractional row over integers should be refuted under a tolerance`() {
        val row = Linear(intArrayOf(0), doubleArrayOf(0.5), intArrayOf(), doubleArrayOf(), LinearOp.GE, 0.75)
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), arrayOf(row), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(10.0),
            semantics = tolerantReals(emptyArray(), doubleArrayOf(), doubleArrayOf()).semantics)
        val candidate = Sample(BooleanArray(0), longArrayOf(1L), doubleArrayOf(1.0))

        val completion = HeldRealCompletion(problem, intArrayOf(0)).complete(candidate, ExecutionControl.Never)

        assertEquals(listOf(0), assertIs<Completion.Refuted>(completion).factors.toList())
    }

    @Test
    fun `a product should be decided at a point that holds every coordinate`() {
        val problem = reals(3, Product.real(0, 1, 2))

        val completion = HeldRealCompletion(problem, intArrayOf(0, 1, 2))
            .complete(point(1.5, 2.0, 3.0), ExecutionControl.Never)

        assertEquals(listOf(1.5, 2.0, 3.0), assertIs<Completion.Witness>(completion).sample.reals.toList())
    }

    @Test
    fun `a completion that cannot read its held coordinates should decide nothing`() {
        val completion = HeldRealCompletion(reals(1), { null })

        assertIs<Completion.Undecided>(completion.complete(point(1.0), ExecutionControl.Never))
        assertIs<Completion.Undecided>(completion.nearest(point(1.0), ExecutionControl.Never))
    }

    @Test
    fun `a product should be completed around an operand that is held`() {
        val problem = reals(3, Product.real(0, 1, 2))

        val completion = HeldRealCompletion(problem, intArrayOf(0, 1))
            .complete(point(0.1, 0.3, 0.03), ExecutionControl.Never)

        val product = BigFraction.ofDouble(0.1)!! * BigFraction.ofDouble(0.3)!!
        assertEquals(product, assertIs<Completion.Witness>(completion).sample.exactReals?.get(2))
    }

    @Test
    fun `a power should be completed around a held base`() {
        val problem = reals(2, power(3))

        val completion = HeldRealCompletion(problem, intArrayOf(0)).complete(point(0.1, 0.0), ExecutionControl.Never)

        val base = BigFraction.ofDouble(0.1)!!
        assertEquals(base * base * base, assertIs<Completion.Witness>(completion).sample.exactReals?.get(1))
    }

    @Test
    fun `a point off a product should move to a completion that keeps one operand`() {
        val problem = reals(3, Product.real(0, 1, 2))

        val completion = HeldRealCompletion(problem, intArrayOf(0, 1, 2))
            .complete(point(2.0, 3.0, 5.0), ExecutionControl.Never)

        assertEquals(listOf(2.0, 2.5, 5.0), assertIs<Completion.Witness>(completion).sample.reals.toList())
    }

    @Test
    fun `a point within the source slack should be kept as a float point`() {
        val problem = tolerantReals(
            arrayOf(Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0)),
            doubleArrayOf(0.0), doubleArrayOf(2.0),
        )
        val candidate = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.9995))

        val completion = HeldRealCompletion(problem, intArrayOf(0)).complete(candidate, ExecutionControl.Never)

        val sample = assertIs<Completion.Witness>(completion).sample
        assertEquals(0.9995, sample.approximateRealValue(0))
        assertNull(sample.exactReals)
    }

    @Test
    fun `only exact semantics should search the sides of an absolute value`() {
        val rows = arrayOf(
            Abs.real(0, 1),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(1), doubleArrayOf(1.0), LinearOp.GE, 1.0),
        )
        val lower = doubleArrayOf(-1.0, 0.0)
        val upper = doubleArrayOf(1.0, 2.0)
        val candidate = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.25, 1.0))
        val exact = Problem(0, 0, emptyArray(), rows, numRealVars = 2, realLower = lower, realUpper = upper)

        val searched = HeldRealCompletion(exact, intArrayOf(0)).complete(candidate, ExecutionControl.Never)
        val numerical = HeldRealCompletion(tolerantReals(rows, lower, upper), intArrayOf(0))
            .complete(candidate, ExecutionControl.Never)

        assertEquals(listOf(1.0, 1.0), assertIs<Completion.Witness>(searched).sample.reals.toList())
        assertIs<Completion.Undecided>(numerical)
    }

    @Test
    fun `a check that cancellation cuts short should decide nothing`() {
        val problem = reals(2, row(1.0, 1.0, LinearOp.LE, 8.0))
        var stopped = false
        val control = ExecutionControl(Cancellation { stopped }, WorkMeter { stopped = true })

        val completion = HeldRealCompletion(problem, intArrayOf(0, 1)).complete(point(6.0, 6.0), control)

        assertIs<Completion.Undecided>(completion)
    }

    @Test
    fun `a power of a held unit should be completed at any exponent`() {
        val problem = reals(2, power(Int.MAX_VALUE))

        val completion = HeldRealCompletion(problem, intArrayOf(0)).complete(point(1.0, 0.0), ExecutionControl.Never)

        assertEquals(BigFraction.ONE, assertIs<Completion.Witness>(completion).sample.exactReals?.get(1))
    }

    @Test
    fun `cancellation should stop a growing power before it is formed`() {
        val problem = reals(2, power((1 shl 24) - 1))
        var polls = 0
        val control = ExecutionControl(Cancellation { ++polls > 30 })

        val completion = HeldRealCompletion(problem, intArrayOf(0)).complete(point(1.5, 0.0), control)

        assertIs<Completion.Undecided>(completion)
    }

    @Test
    fun `a power too wide for a fraction should stay undecided`() {
        val problem = reals(2, power(Int.MAX_VALUE))

        val completion = HeldRealCompletion(problem, intArrayOf(0)).complete(point(1.5, 0.0), ExecutionControl.Never)

        assertIs<Completion.Undecided>(completion)
    }

    @Test
    fun `a power read within a tolerance should be completed at a large exponent`() {
        val problem = tolerantReals(arrayOf(power(1 shl 18)), DoubleArray(2), doubleArrayOf(10.0, 10.0))
        val candidate = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.5, 1.0))

        val completion = HeldRealCompletion(problem, intArrayOf(0)).complete(candidate, ExecutionControl.Never)

        assertEquals(listOf(0.5, 0.0), assertIs<Completion.Witness>(completion).sample.reals.toList())
    }

    @Test
    fun `repeated nearestTo calls should reuse retained LP solver state`() {
        val problem = reals(2, row(1.0, 0.0, LinearOp.GE, 4.0), row(1.0, 1.0, LinearOp.LE, 10.0))
        val factory = RecordingLpEngineFactory()
        var queries = 0
        val context = LpSolveContext(engineFactory = factory, onQuery = { queries++ })

        HeldRealCompletion(problem, { intArrayOf(0, 1) }, lpContext = context).use { completion ->
            val first = assertIs<Completion.Witness>(completion.nearest(point(3.0, 5.0), ExecutionControl.Never))
            val buildsAfterFirst = factory.calls.size
            val queriesAfterFirst = queries
            val second = assertIs<Completion.Witness>(completion.nearest(point(2.0, 4.0), ExecutionControl.Never))

            assertEquals(listOf(4.0, 5.0), first.sample.reals.toList())
            assertEquals(listOf(4.0, 4.0), second.sample.reals.toList())
            assertTrue(buildsAfterFirst > 0)
            assertEquals(buildsAfterFirst, factory.calls.size)
            assertTrue(queries > queriesAfterFirst)
        }
    }

    @Test
    fun `numerical nearestTo refutation should report refuting rows`() {
        val base = reals(
            1,
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 12.0),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 10.0),
        )
        val tolerant = Problem(
            base.numBoolVars, base.numIntVars, arrayOf(IntDomain(0, 1)), base.factors,
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(10.0),
            semantics = tolerantReals(emptyArray(), doubleArrayOf(), doubleArrayOf()).semantics,
        )

        val result = HeldRealCompletion(tolerant, intArrayOf(0)).use {
            it.nearest(point(1.0), ExecutionControl.Never)
        }

        val refuted = assertIs<Completion.Refuted>(result)
        assertTrue(0 in refuted.factors, "expected factor 0 in ${refuted.factors.toList()}")
    }

    @Test
    fun `held completion should support resumable openCompletion`() {
        val problem = reals(2, row(1.0, 0.0, LinearOp.GE, 4.0), row(1.0, 1.0, LinearOp.LE, 10.0))

        HeldRealCompletion(problem, intArrayOf(0, 1)).use { completion ->
            val cursor = assertNotNull(completion.openCompletion(point(3.0, 5.0), ExecutionControl.Never))
            val result = cursor.complete()

            assertEquals(listOf(4.0, 5.0), assertIs<Completion.Witness>(result).sample.reals.toList())
        }
    }

    private fun power(exponent: Int): Factor =
        Power(Power.Coordinate.Real(SourceRealId(0)), exponent, Power.Coordinate.Real(SourceRealId(1)))

    private fun reals(count: Int, vararg factors: Factor) = Problem(
        0, 1, arrayOf(IntDomain(0, 1)), arrayOf(*factors), numRealVars = count,
        realLower = DoubleArray(count), realUpper = DoubleArray(count) { 10.0 },
    )

    private fun row(first: Double, second: Double, op: LinearOp, bound: Double) =
        Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(first, second), op, bound)

    private fun point(vararg reals: Double) = Sample(BooleanArray(0), longArrayOf(0), reals)
}

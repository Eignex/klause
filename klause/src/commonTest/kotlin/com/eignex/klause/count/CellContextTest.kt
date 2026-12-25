package com.eignex.klause.count

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.validation.verifyOpenWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CellContextTest {
    @Test
    fun `repeated projection coordinates should contribute once to a cell`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 1)), emptyArray()).bake()
        val once = CellContext.resolve(problem, intArrayOf(0), intArrayOf(0))

        val repeated = CellContext.resolve(problem, intArrayOf(0, 0), intArrayOf(0, 0))

        assertContentEquals(once.hashDomain, repeated.hashDomain)
    }

    @Test
    fun `decoding should preserve approximate and exact coordinates without an augmented certificate`() {
        val model = realProblem(
            numBoolVars = 1,
            intDomains = arrayOf(IntDomain(0, 1)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val context = CellContext.resolve(model, null, null)
        val third = BigFraction.ofLong(3).reciprocal()
        for (exact in listOf(false, true)) {
            val augmented = Sample(
                BooleanArray(context.problem.numBoolVars) { true },
                LongArray(context.problem.numIntVars) { 1L },
                doubleArrayOf(third.toDouble()),
                exactReals = if (exact) listOf(third) else null,
                exactInts = if (exact) List(context.problem.numIntVars) { bigIntOf(1) } else null,
            )
            val runtime = EngineInvocation(context.problem.prepareExecutionPlan(), ModelIdentity.of(context.problem))
            val publication = CompletedEnginePublication.Witness(runtime, augmented, null)
            augmented.witnessCertificate = EvidenceCertificate.published(publication)

            val decoded = context.decode(augmented)

            assertEquals(
                Sample(
                    booleanArrayOf(true),
                    longArrayOf(1),
                    doubleArrayOf(third.toDouble()),
                    exactReals = if (exact) listOf(third) else null,
                    exactInts = if (exact) listOf(bigIntOf(1)) else null,
                ),
                decoded,
            )
            assertNull(decoded.witnessCertificate)
        }
    }

    @Test
    fun `hashed mixed cells should preserve source valid real witnesses`() {
        val model = tripledRealProblem(IntDomain(0, 1), realUpper = 1.0).bake()
        val context = CellContext.resolve(model, intArrayOf(), intArrayOf(0))
        val hash = Xor(intArrayOf(Lit.make(context.hashDomain.single(), true)), 1)

        val cell = context.countCell(listOf(hash), cap = 1)

        assertTrue(cell.complete)
        assertEquals(1, cell.count)
        val sample = cell.representatives.single()
        assertEquals(1L, sample.intValue(0))
        assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), sample.exactReals)
        assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(model, sample))
    }

    @Test
    fun `hashed cell should cap distinct projections rather than full witnesses`() {
        val model = Problem(5, 0, emptyArray<IntDomain>(), emptyArray()).bake()
        val context = CellContext.resolve(model, intArrayOf(0, 1), null)
        val hash = Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true)), 0)

        val cell = context.countCell(listOf(hash), cap = 2)

        assertTrue(cell.complete)
        assertFalse(cell.capped)
        val pairs = cell.representatives.map { it.boolValue(0) to it.boolValue(1) }
        assertEquals(setOf(false to false, true to true), pairs.toSet())
    }

    @Test
    fun `mixed projections should match direct integer and Boolean semantics`() {
        val model = intProblem(
            Array(2) { IntDomain(0, 2) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 2),
            numBoolVars = 2,
        ).bake()
        val context = CellContext.resolve(model, intArrayOf(0), intArrayOf(0))
        val expected = listOf(false, true).flatMap { bool -> (0L..2L).map { value -> bool to value } }.toSet()

        val cell = context.countCell(emptyList(), cap = 6)

        assertTrue(cell.complete)
        assertEquals(expected, cell.representatives.map { it.boolValue(0) to it.intValue(0) }.toSet())
        assertTrue(cell.representatives.all { it.ints.sum() == 2L })
    }

    @Test
    fun `distinct projection cap should supply a lower bound without claiming exhaustion`() {
        val model = Problem(4, 0, emptyArray<IntDomain>(), emptyArray()).bake()
        val context = CellContext.resolve(model, intArrayOf(0, 1), null)

        val cell = context.countCell(emptyList(), cap = 1)

        assertTrue(cell.capped)
        assertFalse(cell.complete)
        assertEquals(2, cell.count)
    }

    @Test
    fun `largest integer cap should permit a complete small cell`() {
        val model = Problem(1, 0, emptyArray<IntDomain>(), emptyArray()).bake()
        val context = CellContext.resolve(model, intArrayOf(0), null)

        val cell = context.countCell(emptyList(), cap = Int.MAX_VALUE)

        assertTrue(cell.complete)
        assertFalse(cell.capped)
        assertEquals(2, cell.count)
    }

    @Test
    fun `interrupted projected cell should not be treated as exact`() {
        val model = Problem(4, 0, emptyArray<IntDomain>(), emptyArray()).bake()
        val context = CellContext.resolve(model, intArrayOf(0, 1), null)

        val cell = context.countCell(emptyList(), cap = 4, maxDecisions = 0)

        assertFalse(cell.complete)
        assertFalse(cell.capped)
    }

    @Test
    fun `cancelled projected cell should stay undecided without claiming exhaustion`() {
        val model = Problem(4, 0, emptyArray<IntDomain>(), emptyArray()).bake()
        val context = CellContext.resolve(model, intArrayOf(0, 1, 2, 3), null)
        var polls = 0

        val cell = context.countCell(emptyList(), cap = 16, cancellation = ExecutionControl { ++polls > 2 })

        assertFalse(cell.complete)
        assertFalse(cell.capped)
    }

    @Test
    fun `empty projection should have one representative when any source witness exists`() {
        val model = Problem(4, 0, emptyArray<IntDomain>(), emptyArray()).bake()
        val context = CellContext.resolve(model, intArrayOf(), intArrayOf())

        val cell = context.countCell(emptyList(), cap = 1)

        assertTrue(cell.complete)
        assertEquals(1, cell.count)
    }
}

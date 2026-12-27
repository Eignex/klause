package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.asSampleLift
import com.eignex.klause.presolve.isFeasible
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SingletonInequalityProjectionTest {
    @Test
    fun `interrupted occurrences should publish no projection in either lane`() {
        for (lane in PresolveLane.entries) {
            var rows = 0
            var work = 0L
            val row = Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10)
            val factor = object : Factor by row, Propagator by row.propagatorProjection() {
                override val linearForm: LinearForm? get() {
                    rows++
                    return row.linearForm
                }
            }
            val problem = BakedProblem(
                0, 2, Array(2) { IntDomain(0, 10) }, Array(4096) { factor }, alreadyFolded = true,
            )
            val token = ExecutionControl(Cancellation { rows >= 8 }, WorkMeter { work += it })
            val config = PresolveConfig.parse("off,+singleton-column").withEffort(maxRounds = 1)
            rows = 0

            val empty = when (lane) {
                PresolveLane.SOURCE -> Presolver.runSource(problem, config, cancellation = token).passesFired.isEmpty()
                PresolveLane.FINITE -> Presolver.run(problem, config, cancellation = token).passesFired.isEmpty()
            }

            assertTrue(empty, "$lane")
            assertTrue(rows in 8..1032, "$lane: $rows rows")
            assertTrue(work > 0L, "$lane: $work units")
        }
    }

    @Test
    fun `linear specialization should stop within a long term scan in both lanes`() {
        for (lane in PresolveLane.entries) {
            var refs = 0
            val linear = Linear(LongArray(4096) { 1 }, IntArray(4096) { it }, LinearOp.LE, 100)
            val row = object : LinearRow by linear {
                override fun ref(k: Int): Int {
                    refs++
                    return linear.ref(k)
                }
            }
            val factor = object : Factor by linear, Propagator by linear.propagatorProjection() {
                override val linearForm = LinearForm.Conjunction(listOf(row))
            }
            val problem = BakedProblem(0, 4096, Array(4096) { IntDomain(0, 10) }, arrayOf(factor), alreadyFolded = true)
            val config = PresolveConfig.parse("off,+singleton-column").withEffort(maxRounds = 1)
            val token = ExecutionControl { refs >= 32 }
            refs = 0

            val empty = when (lane) {
                PresolveLane.SOURCE -> Presolver.runSource(problem, config, cancellation = token).passesFired.isEmpty()
                PresolveLane.FINITE -> Presolver.run(problem, config, cancellation = token).passesFired.isEmpty()
            }

            assertTrue(empty, "$lane")
            assertTrue(refs in 32..1056, "$lane: $refs refs")
        }
    }

    @Test
    fun `cancellation before publication should retain only completed rows and their reconstruction`() {
        for (lane in PresolveLane.entries) {
            for (openBelow in listOf(false, true)) {
                val factors = Array<Factor>(2) { index ->
                    Linear(longArrayOf(1, 1), intArrayOf(index, 2), LinearOp.LE, 10)
                }
                val problem = BakedProblem(
                    0,
                    3,
                    arrayOf(IntDomain(2, 9), IntDomain(2, 9), IntDomain(0, 20)),
                    factors,
                    openIntLo = booleanArrayOf(openBelow, openBelow, false),
                    alreadyFolded = true,
                )
                val matrix = if (lane == PresolveLane.FINITE) {
                    assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
                } else {
                    assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
                }
                // Stop after column 0 has been projected (before column 1).
                val budget = PresolveBudget(40L)
                val result = SingletonInequalityProjection.projectOnMatrix(
                    matrix, matrix.newCursor(), setOf(2), budget.orSpent(ExecutionControl.Never),
                )
                assertTrue(result.changed, "$lane $openBelow")
                val free = lane == PresolveLane.SOURCE && openBelow
                val ints = longArrayOf(99, 99, if (free) 15 else 8)
                matrix.composedRebuilds().rebuildInto(BooleanArray(0), ints)
                assertEquals(if (free) -5L else 2L, ints[0], "$lane $openBelow")
                assertEquals(99L, ints[1], "$lane $openBelow")
                assertEquals(2, matrix.rowOrNull(1)?.size, "$lane $openBelow")
            }
        }
    }

    private fun sourceModel(openBelow: Boolean) = Problem(
        numBoolVars = 0,
        numIntVars = 2,
        intDomains = arrayOf(IntDomain(2, 9), IntDomain(0, 20)),
        factors = listOf(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10)),
        openIntLo = booleanArrayOf(openBelow, false),
    )

    @Test
    fun `source projection should pin a column whose relaxing side is closed`() {
        val matrix = assertNotNull(PresolveMatrixCodec.load(sourceModel(openBelow = false), foldSingleVar = false))
        val res = SingletonInequalityProjection.projectOnMatrix(matrix, matrix.newCursor(), emptySet())
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val ints = longArrayOf(0, 8)

        matrix.composedRebuilds().rebuildInto(BooleanArray(0), ints)

        assertTrue(res.changed)
        assertEquals(8L, (materialized.factors.single() as Linear).integerConstants!!.bound, "y <= 10 - 2")
        assertEquals(2L, ints[0])
    }

    @Test
    fun `source projection should retain a large coefficient on an untouched column`() {
        val coefficient = 1L shl 40
        val source = Problem(
            0, 2, arrayOf(IntDomain(2, 9), IntDomain(0, 20)),
            listOf(Linear(longArrayOf(1, coefficient), intArrayOf(0, 1), LinearOp.LE, 10)),
        )

        val matrix = assertNotNull(PresolveMatrixCodec.load(source, foldSingleVar = false))
        val res = SingletonInequalityProjection.projectOnMatrix(matrix, matrix.newCursor(), setOf(1))
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))

        assertTrue(res.changed)
        val row = checkNotNull((materialized.factors.single() as Linear).integerConstants)
        assertEquals(coefficient, row.coeff(0))
        assertEquals(8L, row.bound)
    }

    @Test
    fun `source projection should drop the row of a column free on its relaxing side`() {
        val matrix = assertNotNull(PresolveMatrixCodec.load(sourceModel(openBelow = true), foldSingleVar = false))
        val res = SingletonInequalityProjection.projectOnMatrix(matrix, matrix.newCursor(), emptySet())
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val ints = longArrayOf(0, 15)

        matrix.composedRebuilds().rebuildInto(BooleanArray(0), ints)

        assertTrue(res.changed)
        assertTrue(materialized.factors.isEmpty())
        assertEquals(-5L, ints[0], "x + 15 <= 10")
    }

    @Test
    fun `a declared singleton inequality should reconstruct its projected variable`() {
        val source = Linear(longArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 10)
        val factor = object : Factor by source, Propagator by source.propagatorProjection() {}
        val model = intProblem(arrayOf(IntDomain(0, 5), IntDomain(0, 20)), factor).bake()

        val res = Presolver.run(
            model,
            PresolveConfig.parse("off,+singleton-column").withEffort(maxRounds = 1),
            PresolveContext(objectiveIntCoeffs = mapOf(1 to 1L)),
        )

        assertTrue(res.passesFired.isNotEmpty())
        val sample = res.reconstruct(Sample(bools = booleanArrayOf(), ints = longArrayOf(99, 5)))
        assertEquals(0L, sample.ints[0])
        assertTrue(isFeasible(model, sample))
    }

    @Test
    fun `projection should leave objective variables in place`() {
        val p = intProblem(
            arrayOf(IntDomain(0, 5), IntDomain(0, 20)),
            Linear(longArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 10),
        ).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(p, foldSingleVar = false))
        assertFalse(SingletonInequalityProjection.projectOnMatrix(matrix, matrix.newCursor(), setOf(0, 1)).changed)
    }

    @Test
    fun `a variable used by another constraint should not be projected`() {
        val p = intProblem(
            arrayOf(IntDomain(0, 5), IntDomain(0, 20), IntDomain(0, 20)),
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
            Linear(longArrayOf(1, 1), intArrayOf(0, 2), LinearOp.LE, 10),
        ).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(p, foldSingleVar = false))
        val res = SingletonInequalityProjection.projectOnMatrix(matrix, matrix.newCursor(), emptySet())
        assertTrue(res.changed)
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(listOf(listOf(0), listOf(0)), materialized.factors.map { (it as Linear).vars.toList() })
        val lift = assertNotNull(matrix.composedRebuilds().asSampleLift())
        val rebuilt = lift(Sample(bools = BooleanArray(0), ints = longArrayOf(4, 6, 6)))
        assertEquals(4L, rebuilt.ints[0])
    }

    @Test
    fun `a column should become projectable after its other reader is removed`() {
        val model = intProblem(
            arrayOf(IntDomain(0, 5), IntDomain(0, 20)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4),
        ).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(model, foldSingleVar = false))
        val cursor = matrix.newCursor()
        assertEquals(2, matrix.occurrences.intDegree(0))
        matrix.tombstone(1)
        assertEquals(1, matrix.occurrences.intDegree(0))

        val result = SingletonInequalityProjection.projectOnMatrix(matrix, cursor, setOf(1))

        assertTrue(result.changed)
        assertEquals(0, matrix.occurrences.intDegree(0))
    }

    @Test
    fun `grouped singleton projection should collapse a long inequality in one linear pass`() {
        val count = 5_000
        val bound = count.toLong() * (count + 1L) / 2L
        val model = Problem(
            numBoolVars = 0,
            numIntVars = count,
            intDomains = Array(count) { IntDomain(0L, 2L) },
            factors = listOf(
                Linear(LongArray(count) { it + 1L }, IntArray(count) { it }, LinearOp.LE, bound),
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(model, foldSingleVar = false))
        val budget = PresolveBudget(1_000_000L)

        val result = SingletonInequalityProjection.projectOnMatrix(
            matrix,
            matrix.newCursor(),
            emptySet(),
            budget.orSpent(ExecutionControl.Never),
        )

        assertTrue(result.changed)
        assertFalse(result.interrupted)
        assertEquals(1, matrix.rowOrNull(0)?.size)
        val ints = LongArray(count) { 2L }
        matrix.composedRebuilds().rebuildInto(BooleanArray(0), ints)
        for (i in 0 until count - 1) assertEquals(0L, ints[i])
        assertEquals(2L, ints[count - 1])
    }
}

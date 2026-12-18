package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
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
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.asSampleLift
import com.eignex.klause.presolve.observe
import com.eignex.klause.presolve.presolveSize
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SingletonInequalityProjectionTest {
    @Test
    fun `pre-cancelled dispatch should skip occurrence and row reads in both lanes`() {
        for (lane in PresolveLane.entries) {
            var reads = 0
            var work = 0L
            val row = Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10)
            val factor = object : Factor by row, Propagator by row.propagatorProjection() {
                override val intVars: IntArray get() {
                    reads++
                    return row.intVars
                }
                override val linearForm: LinearForm? get() {
                    reads++
                    return row.linearForm
                }
            }
            val problem = BakedProblem(0, 2, Array(2) { IntDomain(0, 10) }, listOf(factor), alreadyFolded = true)
            val token = object : ExecutionControl() {
                override fun isCancelled(): Boolean = true
                override val accounting: WorkMeter get() = WorkMeter { work += it }
            }
            val config = PresolveConfig.parse("off,+singleton-column").withEffort(maxRounds = 1)
            reads = 0

            val empty = when (lane) {
                PresolveLane.SOURCE -> Presolver.runSource(problem, config, cancellation = token).passesFired.isEmpty()
                PresolveLane.FINITE -> Presolver.run(problem, config, cancellation = token).passesFired.isEmpty()
            }

            assertTrue(empty, "$lane")
            assertEquals(0, reads, "$lane")
            assertEquals(0L, work, "$lane")
        }
    }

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
            val problem = BakedProblem(0, 2, Array(2) { IntDomain(0, 10) }, List(4096) { factor }, alreadyFolded = true)
            val token = object : ExecutionControl() {
                override fun isCancelled(): Boolean = rows >= 8
                override val accounting: WorkMeter get() = WorkMeter { work += it }
            }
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
    fun `row dispatch should stop within one stride of a live cancellation at any model size`() {
        val pass = PresolvePass.PROJECT_SINGLETON_INEQUALITIES
        for (lane in PresolveLane.entries) {
            for (count in listOf(100, 4_096)) {
                var reads = 0
                var work = 0L
                val row = Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10)
                val factor = object : Factor by row, Propagator by row.propagatorProjection() {
                    override val linearForm: LinearForm? get() {
                        reads++
                        return row.linearForm
                    }
                }
                val problem = BakedProblem(
                    0,
                    2,
                    Array(2) { IntDomain(0, 10) },
                    List(count) { factor },
                    alreadyFolded = true,
                )
                val containing = object : ExecutionControl() {
                    override fun isCancelled(): Boolean = reads >= 32
                    override val accounting: WorkMeter get() = WorkMeter { work += it }
                }
                val budget = PresolveBudget(0L)
                val token = budget.preparationCancellation(containing)
                reads = 0

                val empty = budget.observe(pass, lane, { problem.presolveSize() }) { inv ->
                    val matrix = when (lane) {
                        PresolveLane.SOURCE -> PresolveMatrixCodec.load(problem, control = token, foldSingleVar = false)
                        PresolveLane.FINITE ->
                            PresolveMatrixCodec.loadFinite(problem, control = token, foldSingleVar = false)
                    }
                    if (matrix == null) {
                        inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                        true
                    } else {
                        val res = SingletonInequalityProjection.projectOnMatrix(
                            matrix, matrix.newCursor(), emptySet(), token,
                        )
                        if (res.interrupted) inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                        !res.changed
                    }
                }

                assertTrue(empty, "$lane $count")
                assertTrue(reads in 32..1056, "$lane $count: $reads reads")
                assertTrue(work > 0L, "$lane $count: $work units")
                assertEquals(work, budget.invocations.single().nativeWork)
                assertEquals(PresolveInvocationOutcome.INTERRUPTED, budget.invocations.single().outcome)
                assertEquals(0L, budget.spent())
            }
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
            val problem = BakedProblem(0, 4096, Array(4096) { IntDomain(0, 10) }, listOf(factor), alreadyFolded = true)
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
    fun `work exhaustion should interrupt occurrence candidate and rewrite scans in both lanes`() {
        val pass = PresolvePass.PROJECT_SINGLETON_INEQUALITIES
        val width = 512
        val row = Linear(LongArray(width) { 1 }, IntArray(width) { it }, LinearOp.LE, 100)
        val problem = BakedProblem(0, width, Array(width) { IntDomain(0, 10) }, listOf(row), alreadyFolded = true)
        for (lane in PresolveLane.entries) {
            for (phase in listOf("occurrences", "candidates", "rewrite")) {
                val allowance = when (phase) {
                    "occurrences" -> 320L
                    "candidates" -> 320L
                    else -> width.toLong() + 320L
                }
                val budget = PresolveBudget(allowance)
                val token = budget.orSpent(ExecutionControl.Never)
                if (phase == "occurrences") {
                    val loaded = when (lane) {
                        PresolveLane.SOURCE -> PresolveMatrixCodec.load(problem, control = token, foldSingleVar = false)
                        PresolveLane.FINITE ->
                            PresolveMatrixCodec.loadFinite(problem, control = token, foldSingleVar = false)
                    }
                    assertNull(loaded, "$lane $phase")
                } else {
                    val matrix = assertNotNull(
                        when (lane) {
                            PresolveLane.SOURCE -> PresolveMatrixCodec.load(problem, foldSingleVar = false)
                            PresolveLane.FINITE -> PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false)
                        },
                    )
                    val objective = if (phase == "candidates") (0 until width - 1).toSet() else emptySet()
                    val res = SingletonInequalityProjection.projectOnMatrix(
                        matrix, matrix.newCursor(), objective, token,
                    )
                    assertFalse(res.changed, "$lane $phase")
                    assertTrue(res.interrupted, "$lane $phase")
                }

                assertTrue(budget.spent() in allowance..allowance + 640L, "$lane $phase: ${budget.spent()} units")
            }
        }
    }

    @Test
    fun `productive dispatch should forward native work once without spending the elective allowance`() {
        val pass = PresolvePass.PROJECT_SINGLETON_INEQUALITIES
        for (lane in PresolveLane.entries) {
            for (openBelow in listOf(false, true)) {
                val problem = BakedProblem(
                    0,
                    2,
                    arrayOf(IntDomain(2, 9), IntDomain(0, 20)),
                    listOf(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10)),
                    openIntLo = booleanArrayOf(openBelow, false),
                    alreadyFolded = true,
                )
                var work = 0L
                val containing = object : ExecutionControl() {
                    override fun isCancelled(): Boolean = false
                    override val accounting: WorkMeter get() = WorkMeter { work += it }
                }
                val budget = PresolveBudget(0L)
                val token = budget.preparationCancellation(containing)

                val (matrix, materialized) = budget.observe(pass, lane, { problem.presolveSize() }) {
                    val m = assertNotNull(
                        when (lane) {
                            PresolveLane.SOURCE ->
                                PresolveMatrixCodec.load(problem, control = token, foldSingleVar = false)
                            PresolveLane.FINITE ->
                                PresolveMatrixCodec.loadFinite(problem, control = token, foldSingleVar = false)
                        },
                    )
                    val res = SingletonInequalityProjection.projectOnMatrix(m, m.newCursor(), setOf(1), token)
                    assertTrue(res.changed, "$lane $openBelow")
                    m to assertNotNull(PresolveMatrixCodec.materialize(m, control = token))
                }

                val free = lane == PresolveLane.SOURCE && openBelow
                val ints = longArrayOf(99, if (free) 15 else 8)
                matrix.composedRebuilds().rebuildInto(BooleanArray(0), ints)
                assertEquals(if (free) -5L else 2L, ints[0], "$lane $openBelow")
                assertEquals(if (free) 0 else 1, materialized.factors.size, "$lane $openBelow")
                assertTrue(work > 0L)
                assertEquals(work, budget.invocations.single().nativeWork)
                assertEquals(0L, budget.spent())
            }
        }
    }

    @Test
    fun `cancellation before publication should retain only completed rows and their reconstruction`() {
        for (lane in PresolveLane.entries) {
            for (openBelow in listOf(false, true)) {
                val factors = List(2) { index ->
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
        val model = problem(arrayOf(IntDomain(0, 5), IntDomain(0, 20)), factor)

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

    private fun problem(domains: Array<IntDomain>, vararg factors: Factor) =
        Problem(numBoolVars = 0, numIntVars = domains.size, intDomains = domains, factors = factors.toList()).bake()

    private fun isFeasible(p: Problem, s: Sample): Boolean {
        var a = Assumptions.None
        for (v in 0 until p.numIntVars) a = a.withInt(v, s.ints[v])
        return p.propagate(a) !is PropagationResult.Unsat
    }

    @Test
    fun `projection should leave objective variables in place`() {
        val p = problem(
            arrayOf(IntDomain(0, 5), IntDomain(0, 20)),
            Linear(longArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 10),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(p, foldSingleVar = false))
        assertFalse(SingletonInequalityProjection.projectOnMatrix(matrix, matrix.newCursor(), setOf(0, 1)).changed)
    }

    @Test
    fun `a variable used by another constraint should not be projected`() {
        val p = problem(
            arrayOf(IntDomain(0, 5), IntDomain(0, 20), IntDomain(0, 20)),
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
            Linear(longArrayOf(1, 1), intArrayOf(0, 2), LinearOp.LE, 10),
        )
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
        val model = problem(
            arrayOf(IntDomain(0, 5), IntDomain(0, 20)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(model, foldSingleVar = false))
        val cursor = matrix.newCursor()
        assertEquals(2, matrix.occurrences.intDegree(0))
        matrix.tombstone(1)
        assertEquals(1, matrix.occurrences.intDegree(0))

        val result = SingletonInequalityProjection.projectOnMatrix(matrix, cursor, setOf(1))

        assertTrue(result.changed)
        assertEquals(0, matrix.occurrences.intDegree(0))
    }
}

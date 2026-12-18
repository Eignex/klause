package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class StructuralReductionTest {
    private fun runStructural(
        problem: Problem,
        finite: Boolean,
        control: ExecutionControl = ExecutionControl.Never,
    ): Pair<PresolveMatrix, StructuralReductionResult> {
        val matrix = assertNotNull(
            if (finite) {
                val baked = problem as? BakedProblem ?: problem.bake()
                PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false)
            } else {
                PresolveMatrixCodec.load(problem, foldSingleVar = false)
            },
        )
        val result = StructuralReduction.reduceOnMatrix(
            matrix, matrix.newCursor(), isFinite = finite, control = control,
        )
        return matrix to result
    }

    @Test
    fun `clause scan work should be independent of literal count`() {
        for (source in listOf(true, false)) {
            for (width in listOf(1, 64)) {
                val clause = Clause(IntArray(width) { Lit.make(it, true) })
                val problem = BakedProblem(width, 0, emptyArray(), List(3) { clause }, alreadyFolded = true)
                val budget = PresolveBudget(10_000L)
                val token = budget.orSpent(ExecutionControl.Never)

                val (_, result) = runStructural(problem, finite = !source, control = token)

                assertFalse(result.changed)
                assertEquals(30L, budget.spent())
            }
        }
    }

    @Test
    fun `clause scan should stop before a later hook when its budget is spent`() {
        for (source in listOf(true, false)) {
            var called = false
            val clause = Clause(intArrayOf(Lit.make(0, true)))
            val custom = object : Factor by clause, Propagator by clause.propagatorProjection() {
                override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
                    called = true
                    return FactorReduction.Rewrite(emptyList())
                }
            }
            val problem = BakedProblem(1, 0, emptyArray(), List(32) { clause } + custom, alreadyFolded = true)
            val budget = PresolveBudget(80L)
            val token = budget.orSpent(ExecutionControl.Never)

            val (_, result) = runStructural(problem, finite = !source, control = token)

            assertFalse(result.changed)
            assertTrue(result.interrupted)
            assertFalse(called)
            assertEquals(80L, budget.spent())
        }
    }

    @Test
    fun `clauses should leave Boolean global and custom rewrites available`() {
        for (source in listOf(true, false)) {
            val literals = intArrayOf(Lit.make(0, true), Lit.make(1, true))
            val clause = Clause(literals)
            val custom = object : Factor by clause, Propagator by clause.propagatorProjection() {
                override fun structuralReduce(domains: Array<IntDomain>): FactorReduction =
                    FactorReduction.Rewrite(emptyList())
            }
            val factors = listOf(
                clause,
                Cardinality(literals, min = 0, max = 2),
                PseudoBoolean(longArrayOf(1, 1), literals, PbOp.LE, 1),
                Element(idx = 0, result = 1, arr = longArrayOf(10, 20, 30), arrIsVars = false),
                custom,
                clause,
            )
            val problem = BakedProblem(
                2, 2, arrayOf(IntDomain(2, 2), IntDomain(0, 100)), factors, alreadyFolded = true,
            )

            val (matrix, result) = runStructural(problem, finite = !source)

            assertTrue(result.changed)
            val out = assertNotNull(PresolveMatrixCodec.materialize(matrix))
            assertEquals(4, out.factors.size)
            assertEquals(2, out.factors.count { it is Clause })
            val cardinality = out.factors.filterIsInstance<Cardinality>().single()
            assertEquals(0, cardinality.min)
            assertEquals(1, cardinality.max)
            val linear = out.factors.filterIsInstance<Linear>().single()
            assertEquals(20L, checkNotNull(linear.integerConstants).bound)
        }
    }

    @Test
    fun `interruption in a later hook should retain only the complete earlier rewrite`() {
        for (source in listOf(true, false)) {
            var stopped = false
            val first = Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1)
            val second = Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 0)
            val factors = listOf(
                object : Factor by first, Propagator by first.propagatorProjection() {
                    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction =
                        FactorReduction.Rewrite(emptyList(), mapOf(0 to 1..1))
                },
                object : Factor by second, Propagator by second.propagatorProjection() {
                    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
                        stopped = true
                        return FactorReduction.Rewrite(emptyList(), mapOf(1 to 0..0))
                    }
                },
            )
            val problem = BakedProblem(0, 2, Array(2) { IntDomain(0, 3) }, factors, alreadyFolded = true)
            val token = ExecutionControl { stopped }

            val (matrix, result) = runStructural(problem, finite = !source, control = token)

            assertTrue(result.changed)
            assertTrue(result.interrupted)
            assertFalse(matrix.isLive(0))
            assertTrue(matrix.isLive(1))
            assertEquals(1, matrix.liveSlotCount)
            if (source) {
                assertEquals(1L, matrix.columns.intLower(0))
                assertEquals(1L, matrix.columns.intUpper(0))
                assertEquals(0L, matrix.columns.intLower(1))
                assertEquals(3L, matrix.columns.intUpper(1))
            } else {
                assertEquals(IntDomain(1, 1), matrix.columns.closedIntDomainOrNull(0))
                assertEquals(IntDomain(0, 3), matrix.columns.closedIntDomainOrNull(1))
            }
        }
    }

    @Test
    fun `a rewrite requiring an excluded value should refute the finite model`() {
        val factor = Element(idx = 0, result = 1, arr = longArrayOf(42), arrIsVars = false, indexOffset = 1)
        val problem = BakedProblem(
            0, 2, arrayOf(IntDomain(0, 2).excludeValue(1), IntDomain(40, 45)), listOf(factor), alreadyFolded = true,
        )

        val (_, result) = runStructural(problem, finite = true)

        assertTrue(result.infeasible)
    }

    @Test
    fun `a source element rewrite should retain its clipped selector through the finite bake`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(1, 1)),
            factors = listOf(Element(idx = 0, result = 1, arr = longArrayOf(0, 1), arrIsVars = false, indexOffset = 0)),
            modelBounds = IntBounds.fromModelBounds(longArrayOf(1, 1), longArrayOf(1, 1), null, null),
        )

        val res = Presolver.runSource(problem, PresolveConfig.parse("off,+structural").withEffort(maxRounds = 1))

        assertTrue(res.passesFired.isNotEmpty())
        assertTrue(res.problem.factors.none { it is Element })
        val baked = res.problem.bake()
        assertEquals(IntDomain(1, 1), baked.rootIntDomain(0))
    }

    @Test
    fun `interrupted replacement collection should publish no partial rewrite`() {
        for (source in listOf(true, false)) {
            var reads = 0
            val row = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3)
            val replacement = object : Factor by row {
                override val intVars: IntArray
                    get() {
                        reads++
                        return intArrayOf(0, 1)
                    }
            }
            val factor = object : Factor by row, Propagator by row.propagatorProjection() {
                override fun structuralReduce(domains: Array<IntDomain>): FactorReduction =
                    FactorReduction.Rewrite(List(128) { replacement })
            }
            val problem = BakedProblem(0, 2, Array(2) { IntDomain(0, 3) }, listOf(factor), alreadyFolded = true)
            val budget = PresolveBudget(200L)
            val token = budget.orSpent(ExecutionControl.Never)

            val (_, result) = runStructural(problem, finite = !source, control = token)

            assertFalse(result.changed)
            assertTrue(result.interrupted)
            assertTrue(reads in 1..10)
            assertEquals(200L, budget.spent())
        }
    }

    private fun theLinear(problem: Problem): Linear = problem.factors.filterIsInstance<Linear>().single()

    private fun reduced(problem: Problem): Problem {
        val (matrix, _) = runStructural(problem.bake(), finite = true)
        return assertNotNull(PresolveMatrixCodec.materialize(matrix))
    }

    private fun fixedElement(openResult: Boolean) = Problem(
        numBoolVars = 0,
        numIntVars = 2,
        intDomains = arrayOf(IntDomain(2, 2), IntDomain(0, 100)),
        factors = listOf(Element(idx = 0, result = 1, arr = longArrayOf(10, 20, 30), arrIsVars = false)),
        openIntHi = booleanArrayOf(false, openResult),
    )

    @Test
    fun `source reduction should rewrite a global whose columns are all closed`() {
        val (matrix, result) = runStructural(fixedElement(openResult = false), finite = false)

        assertTrue(result.changed)
        assertFalse(matrix.isLive(0))
        val out = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertTrue(out.factors.single() is Linear)
    }

    @Test
    fun `source reduction should leave a global over an open column alone`() {
        val (_, result) = runStructural(fixedElement(openResult = true), finite = false)

        assertFalse(result.changed)
    }

    @Test
    fun `a constant array of one value should fix the result and tighten the index range`() {
        val problem = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 5), IntDomain(0, 10)),
            listOf(Element(idx = 0, result = 1, arr = longArrayOf(7, 7, 7), arrIsVars = false)),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is Element })
        assertEquals(7L, checkNotNull(theLinear(out).integerConstants).bound)
        assertEquals(1L, out.finiteIntDomain(0).min)
        assertEquals(3L, out.finiteIntDomain(0).max)
    }

    @Test
    fun `a two-variable all-different should become a binary disequality`() {
        val problem = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            listOf(AllDifferent(intArrayOf(0, 1), domainMin = 0, domainSize = 4)),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is AllDifferent })
        val ne = theLinear(out)
        assertEquals(LinearOp.NE, ne.op)
        assertEquals(setOf(0, 1), ne.vars.toSet())
        assertEquals(0L, checkNotNull(ne.integerConstants).bound)
    }

    @Test
    fun `an all-different over value-disjoint groups should split into independent all-differents`() {
        val problem = Problem(
            0,
            6,
            arrayOf(
                IntDomain(0, 5),
                IntDomain(0, 5),
                IntDomain(0, 5),
                IntDomain(10, 15),
                IntDomain(10, 15),
                IntDomain(10, 15),
            ),
            listOf(AllDifferent(intArrayOf(0, 1, 2, 3, 4, 5), domainMin = 0, domainSize = 16)),
        )
        val out = reduced(problem)
        val groups = out.factors.filterIsInstance<AllDifferent>().map { it.vars.toSet() }
        assertEquals(setOf(setOf(0, 1, 2), setOf(3, 4, 5)), groups.toSet())
    }

    @Test
    fun `a cumulative whose tasks cannot share the resource should become a disjunctive`() {
        val problem = Problem(
            0,
            3,
            arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10)),
            listOf(
                Cumulative(
                    starts = intArrayOf(0, 1, 2),
                    durations = longArrayOf(2, 2, 2),
                    resources = longArrayOf(3, 3, 3),
                    capacity = 4L,
                ),
            ),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is Cumulative && !it.unary })
        val disj = out.factors.filterIsInstance<Cumulative>().single { it.unary }
        assertEquals(listOf(0, 1, 2), disj.starts.toList())
    }

    private fun coeffOf(linear: Linear, v: Int): Long = checkNotNull(
        linear.integerConstants,
    ).coeffs[linear.vars.indexOf(v)]

    @Test
    fun `a fixed operand should turn a product into a linear equality`() {
        val problem = Problem(
            0,
            3,
            arrayOf(IntDomain(3, 3), IntDomain(0, 10), IntDomain(0, 100)),
            listOf(Product(a = 0, b = 1, result = 2)),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is Product })
        val eq = theLinear(out)
        assertEquals(LinearOp.EQ, eq.op)
        assertEquals(0L, checkNotNull(eq.integerConstants).bound)
        assertEquals(1L, coeffOf(eq, 2))
        assertEquals(-3L, coeffOf(eq, 1))
    }

    @Test
    fun `an nvalue with target equal to arity should become all-different`() {
        val problem = Problem(
            0,
            4,
            arrayOf(IntDomain(0, 5), IntDomain(0, 5), IntDomain(0, 5), IntDomain(3, 3)),
            listOf(NValue(n = 3, xs = intArrayOf(0, 1, 2))),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is NValue })
        val ad = out.factors.filterIsInstance<AllDifferent>().single()
        assertEquals(listOf(0, 1, 2), ad.vars.toList())
    }

    @Test
    fun `an nvalue with target one should force all values equal`() {
        val problem = Problem(
            0,
            4,
            arrayOf(IntDomain(0, 5), IntDomain(0, 5), IntDomain(0, 5), IntDomain(1, 1)),
            listOf(NValue(n = 3, xs = intArrayOf(0, 1, 2))),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is NValue })
        assertEquals(2, out.factors.filterIsInstance<Linear>().size)
    }
}

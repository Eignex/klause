package com.eignex.klause.presolve.structural

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.DEFAULT_PASS_WORK_WEIGHT
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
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
    fun `clauses should leave Boolean global and custom rewrites available`() {
        for (source in listOf(true, false)) {
            val literals = intArrayOf(Lit.make(0, true), Lit.make(1, true))
            val threeLiterals = intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))
            val clause = Clause(literals)
            val custom = object : Factor by clause, Propagator by clause.propagatorProjection() {
                override fun structuralReduce(domains: Array<IntDomain>): FactorReduction =
                    FactorReduction.Rewrite(emptyList())
            }
            val factors = listOf(
                clause,
                Cardinality(literals, min = 0, max = 2),
                PseudoBoolean(longArrayOf(1, 1, 1), threeLiterals, PbOp.LE, 1),
                Element(idx = 0, result = 1, arr = longArrayOf(10, 20, 30), arrIsVars = false),
                custom,
                clause,
            )
            val problem = BakedProblem(
                3, 2, arrayOf(IntDomain(2, 2), IntDomain(0, 100)), factors.toTypedArray(), alreadyFolded = true,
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
            val problem = BakedProblem(0, 2, Array(2) { IntDomain(0, 3) }, factors.toTypedArray(), alreadyFolded = true)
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
            0, 2, arrayOf(IntDomain(0, 2).excludeValue(1), IntDomain(40, 45)), arrayOf(factor), alreadyFolded = true,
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
        val problem = intProblem(
            Element(idx = 0, result = 1, arr = longArrayOf(7, 7, 7), arrIsVars = false),
            IntDomain(0, 5), IntDomain(0, 10),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is Element })
        assertEquals(7L, checkNotNull(theLinear(out).integerConstants).bound)
        assertEquals(1L, out.finiteIntDomain(0).min)
        assertEquals(3L, out.finiteIntDomain(0).max)
    }

    @Test
    fun `a two-variable all-different should become a binary disequality`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1)),
            IntDomain(0, 3), IntDomain(0, 3),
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
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1, 2, 3, 4, 5)),
            IntDomain(0, 5),
            IntDomain(0, 5),
            IntDomain(0, 5),
            IntDomain(10, 15),
            IntDomain(10, 15),
            IntDomain(10, 15),
        )
        val out = reduced(problem)
        val groups = out.factors.filterIsInstance<AllDifferent>().map { it.vars.toSet() }
        assertEquals(setOf(setOf(0, 1, 2), setOf(3, 4, 5)), groups.toSet())
    }

    @Test
    fun `a cumulative whose tasks cannot share the resource should become a disjunctive`() {
        val problem = intProblem(
            Cumulative(
                starts = intArrayOf(0, 1, 2),
                durations = longArrayOf(2, 2, 2),
                resources = longArrayOf(3, 3, 3),
                capacity = 4L,
            ),
            IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is Cumulative && !it.unary })
        val disj = out.factors.filterIsInstance<Cumulative>().single { it.unary }
        assertEquals(listOf(0, 1, 2), disj.starts.toList())
    }

    @Test
    fun `demands that sum past the long range should become a disjunctive`() {
        val problem = intProblem(
            Cumulative(
                starts = intArrayOf(0, 1),
                durations = longArrayOf(2, 2),
                resources = longArrayOf(1L shl 62, 1L shl 62),
                capacity = Long.MAX_VALUE,
            ),
            IntDomain(0, 10), IntDomain(0, 10),
        )

        val out = reduced(problem)

        assertTrue(out.factors.filterIsInstance<Cumulative>().single().unary)
    }

    private fun coeffOf(linear: Linear, v: Int): Long = checkNotNull(
        linear.integerConstants,
    ).coeffs[linear.vars.indexOf(v)]

    @Test
    fun `a fixed operand should turn a product into a linear equality`() {
        val problem = intProblem(
            Product(a = 0, b = 1, result = 2),
            IntDomain(3, 3), IntDomain(0, 10), IntDomain(0, 100),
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
        val problem = intProblem(
            NValue(n = 3, xs = intArrayOf(0, 1, 2)),
            IntDomain(0, 5), IntDomain(0, 5), IntDomain(0, 5), IntDomain(3, 3),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is NValue })
        val ad = out.factors.filterIsInstance<AllDifferent>().single()
        assertEquals(listOf(0, 1, 2), ad.vars.toList())
    }

    @Test
    fun `an nvalue with target one should force all values equal`() {
        val problem = intProblem(
            NValue(n = 3, xs = intArrayOf(0, 1, 2)),
            IntDomain(0, 5), IntDomain(0, 5), IntDomain(0, 5), IntDomain(1, 1),
        )
        val out = reduced(problem)
        assertTrue(out.factors.none { it is NValue })
        assertEquals(2, out.factors.filterIsInstance<Linear>().size)
    }

    @Test
    fun `table structural reduction should run beyond 4096 tuples and honor presolve budget`() {
        val rows = 5000
        val tuples = LongArray(rows * 2) { idx -> if (idx / 2 < 2) (idx / 2).toLong() else 10L }
        val problem = intProblem(Table(intArrayOf(0, 1), tuples), IntDomain(0, 1), IntDomain(0, 1))

        val tight = PresolveBudget(200L)
        val (_, interrupted) = runStructural(problem, finite = true, control = tight.slice(200L))
        assertTrue(interrupted.interrupted)
        assertFalse(interrupted.changed)

        val (matrix, done) = runStructural(problem, finite = true)
        assertTrue(done.changed)
        assertFalse(done.interrupted)
        val out = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(2, out.factors.filterIsInstance<Table>().single().numTuples)
    }

    @Test
    fun `exhausting work mid rewrite should preserve the original row instead of dropping a replacement clause`() {
        val factors = buildList<Factor> {
            for (i in 0 until 5) {
                val lits = intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 5, true))
                add(PseudoBoolean(longArrayOf(1, 1), lits, PbOp.LE, 1))
            }
            val all = IntArray(5) { Lit.make(it, true) }
            add(PseudoBoolean(LongArray(5) { 1 }, all, PbOp.GE, 3))
        }
        val problem = BakedProblem(5, 0, emptyArray(), factors.toTypedArray(), alreadyFolded = true)
        // Leaves work for completeRewrite (6 visits) and tombstoning the row (3), not the replacement clause.
        val limit = 6L * DEFAULT_PASS_WORK_WEIGHT + 3L
        val tight = PresolveBudget(limit)

        val (matrix, result) = runStructural(problem, finite = true, control = tight.slice(limit))

        assertTrue(result.interrupted)
        assertFalse(result.changed)
        assertEquals(6, matrix.liveSlotCount)
        val out = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertIs<SolveResult.Unsat>(BacktrackSolver(out.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }
}

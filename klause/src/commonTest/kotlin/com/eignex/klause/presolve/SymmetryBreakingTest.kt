package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.ValuePrecedeChain
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.Regular
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.intdomain.RunsDomain
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.localsearch.NoInvariant
import com.eignex.klause.localsearch.invariantProjection
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SymmetryBreakingTest {
    private fun broken(problem: Problem): Problem =
        Presolver.run(problem.bake(), symConfig).problem

    private fun checkSound(name: String, problem: Problem, expectReduced: Boolean) {
        val presolved = Presolver.run(problem.bake(), symConfig)
        val broken = presolved.problem
        val orig = countFeasible(problem)
        val after = countFeasible(broken)
        assertTrue(after <= orig, "$name: breaking ADDED solutions ($orig -> $after)")
        assertEquals(orig > 0, after > 0, "$name: breaking changed satisfiability ($orig -> $after)")
        if (expectReduced) {
            assertTrue(after < orig, "$name: expected fewer solutions but $orig -> $after")
        } else {
            assertTrue(presolved.passesFired.isEmpty(), "$name: expected no symmetry detected")
        }
    }

    @Test
    fun `an interrupted active column scan should post no symmetry break`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 2) }, listOf(AllDifferent(intArrayOf(1, 3)))).bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val budget = PresolveBudget(4)

        val result = SymmetryBreaking.breakOnMatrix(
            matrix, matrix.newCursor(), isFinite = true, control = budget.orSpent(ExecutionControl.Never),
        )

        assertFalse(result.changed)
        assertTrue(result.interrupted)
    }

    @Test
    fun `solution set sensitive preparation should retain live symmetry assignments`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 2) }, listOf(AllDifferent(intArrayOf(0, 2)))).bake()

        val result = Presolver.run(
            problem, PresolveConfig.parse("off,+symmetry"), PresolveContext(solutionSetSensitive = true),
        )

        assertTrue(result.passesFired.isEmpty())
        assertEquals(countFeasible(problem), countFeasible(result.problem))
    }

    @Test
    fun `unread domains should neither split value orbits nor enter precedence chains`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 2)),
            IntDomain(0, 2), IntDomain(0, 1), IntDomain(0, 2),
        ).bake()

        val chains = Presolver.run(problem, symConfig).problem.factors.filterIsInstance<ValuePrecedeChain>()

        assertEquals(1, chains.size)
        assertEquals(listOf(0L, 1L, 2L), chains.single().values.toList())
        assertTrue(chains.single().xs.contentEquals(intArrayOf(0, 2)))
    }

    @Test
    fun `domain holes should split value orbits where the containing columns change`() {
        val holed = IntDomain(0, 4).excludeValue(1).excludeValue(3)
        val problem = intProblem(AllDifferent(intArrayOf(0, 1, 2)), holed, holed, IntDomain(0, 4)).bake()

        val chains = Presolver.run(problem, symConfig).problem.factors.filterIsInstance<ValuePrecedeChain>()

        assertEquals(2, chains.size)
        val byValues = chains.associateBy { it.values.toList() }
        assertTrue(byValues.getValue(listOf(0L, 2L, 4L)).xs.contentEquals(intArrayOf(0, 1, 2)))
        assertTrue(byValues.getValue(listOf(1L, 3L)).xs.contentEquals(intArrayOf(2)))
    }

    @Test
    fun `combining variable and value symmetry breaking should preserve satisfiability when wider columns exist`() {
        // Variables: a,b in 1..3 (0,1), c,d in 1..2 (2,3), e,f in 3..4 (4,5).
        val pairs = arrayOf(
            intArrayOf(0, 2),
            intArrayOf(1, 3),
            intArrayOf(2, 3),
            intArrayOf(4, 5),
            intArrayOf(0, 4),
            intArrayOf(0, 5),
            intArrayOf(1, 4),
            intArrayOf(1, 5),
        )
        val problem = intProblem(
            arrayOf(
                IntDomain(1, 3),
                IntDomain(1, 3),
                IntDomain(1, 2),
                IntDomain(1, 2),
                IntDomain(3, 4),
                IntDomain(3, 4),
            ),
            *Array(pairs.size) { AllDifferent(pairs[it]) },
        ).bake()

        val presolved = Presolver.run(problem, symConfig)
        val solved = BacktrackSolver(presolved.problem).solve(BacktrackParams(randomSeed = 0L))
        assertIs<SolveResult.Sat>(solved)
        val lifted = presolved.reconstruct(solved.assignment)
        for (pair in pairs) {
            assertTrue(lifted.ints[pair[0]] != lifted.ints[pair[1]])
        }
        assertTrue(countFeasible(presolved.problem) in 1 until countFeasible(problem))
    }

    @Test
    fun `value orbit wider than containing sequence should not cap columns that admit outside values`() {
        val tuples = longArrayOf(
            10L, 1L, 10L, 2L, 10L, 3L, 10L, 4L,
            1L, 10L, 2L, 10L, 3L, 10L, 4L, 10L,
        )
        val domain = IntDomain(1L, 10L)
            .excludeValue(5L).excludeValue(6L).excludeValue(7L).excludeValue(8L).excludeValue(9L)
        val problem = intProblem(
            arrayOf(domain, domain),
            Table(intArrayOf(0, 1), tuples),
        ).bake()

        val presolved = Presolver.run(problem, symConfig)
        val solved = BacktrackSolver(presolved.problem).solve(BacktrackParams(randomSeed = 0L))
        assertIs<SolveResult.Sat>(solved)
        val lifted = presolved.reconstruct(solved.assignment)
        val valid = (lifted.ints[0] == 10L && lifted.ints[1] in 1L..4L) ||
            (lifted.ints[1] == 10L && lifted.ints[0] in 1L..4L)
        assertTrue(valid)
    }

    @Test
    fun `a value symmetry pin should select a live column`() {
        val problem = intProblem(Table(intArrayOf(1), longArrayOf(0, 1, 2)), *Array(2) { IntDomain(0, 2) }).bake()

        val added = Presolver.run(problem, symConfig).problem.factors.drop(problem.factors.size)

        assertEquals(1, added.size)
        assertTrue(added.single().intVars.contentEquals(intArrayOf(1)))
    }

    @Test
    fun `affine reconstructed columns should stay absent from symmetry factors`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 4) },
            Linear(intArrayOf(1, -1), intArrayOf(0, 2), LinearOp.EQ, 0),
            Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.EQ, 0),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.LE, 2),
        ).bake()
        val affine = Presolver.run(problem, PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1))
        val residual = affine.problem

        val symmetry = Presolver.run(residual, symConfig)

        val rebuilt = affine.mapping.rebuild.steps.filterIsInstance<RebuildStep.AffineValue>()
            .map { it.variable }.toSet()
        assertEquals(setOf(0, 1), rebuilt)
        assertTrue(residual.factors.all { factor -> factor.intVars.all { it == 2 } })
        val added = symmetry.problem.factors.drop(residual.factors.size)
        assertTrue(added.all { factor -> factor.intVars.all { it == 2 } })
    }

    @Test
    fun `symmetry breaking should keep a row-symmetric matrix satisfiable`() {
        // Ordering each column orbit independently would cut both solutions of this single orbit.
        fun eq(a: Int, b: Int) = listOf(
            Clause(intArrayOf(Lit.make(a, false), Lit.make(b, true))),
            Clause(intArrayOf(Lit.make(a, true), Lit.make(b, false))),
        )
        fun neq(a: Int, b: Int) = listOf(
            Clause(intArrayOf(Lit.make(a, true), Lit.make(b, true))),
            Clause(intArrayOf(Lit.make(a, false), Lit.make(b, false))),
        )
        val problem = Problem(4, 0, emptyArray(), eq(0, 3) + eq(1, 2) + neq(0, 1) + neq(2, 3))
        val broken = broken(problem)
        assertEquals(
            countFeasible(problem) > 0,
            countFeasible(broken) > 0,
            "breaking made a satisfiable orbit UNSAT",
        )
    }

    @Test
    fun `generator search should break a composite bool-int symmetry`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            Linear.reified(
                activatorLit = Lit.make(0, true),
                coeffs = intArrayOf(1),
                vars = intArrayOf(0),
                op = LinearOp.EQ,
                bound = 1,
            ),
            Linear.reified(
                activatorLit = Lit.make(1, true),
                coeffs = intArrayOf(1),
                vars = intArrayOf(1),
                op = LinearOp.EQ,
                bound = 1,
            ),
            numBoolVars = 2,
        )
        checkSound("composite bool-int", problem, expectReduced = true)
    }

    @Test
    fun `interchangeable matrix rows should be lex-ordered`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3)),
            Linear(intArrayOf(1, 2), intArrayOf(0, 1), LinearOp.LE, 3),
            Linear(intArrayOf(1, 2), intArrayOf(2, 3), LinearOp.LE, 3),
        )
        checkSound("matrix-rows", problem, expectReduced = true)
    }

    @Test
    fun `interchangeable vars in separate isomorphic factors should be ordered`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 3),
        )
        checkSound("cross-factor", problem, expectReduced = true)
    }

    @Test
    fun `bool row symmetry should be broken by a propagator-only SymmetryHandling factor`() {
        val problem = boolProblem(
            6,
            PseudoBoolean(longArrayOf(1, 2, 4), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 5L),
            PseudoBoolean(longArrayOf(1, 2, 4), intArrayOf(pos(3), pos(4), pos(5)), PbOp.LE, 5L),
        )
        val broken = broken(problem)
        assertEquals(problem.numIntVars, broken.numIntVars)
        val symmetry = broken.factors.filterIsInstance<SymmetryHandling>().single()
        assertSame(NoInvariant, symmetry.invariantProjection())
    }

    @Test
    fun `a non-relabelable table should block symmetry breaking`() {
        val problem = intProblem(Table(intArrayOf(0, 1), longArrayOf(0, 1)), IntDomain(0, 1), IntDomain(0, 1))
        checkSound("table-asymmetric", problem, expectReduced = false)
    }

    @Test
    fun `an asymmetric regular should have no value symmetry`() {
        val problem = intProblem(
            Regular(
                intArrayOf(0),
                numStates = 1,
                alphabetSize = 2,
                transitions = longArrayOf(1, 0),
                q0 = 1,
                accepting = intArrayOf(1),
            ),
            IntDomain(1, 2),
        )
        checkSound("regular-asymmetric", problem, expectReduced = false)
    }

    private fun sourceBroken(problem: Problem): Problem =
        Presolver.runSource(problem, symConfig).problem

    private fun openSum(openX: Boolean, openY: Boolean, yLow: Long = 0) = Problem(
        numBoolVars = 0,
        numIntVars = 2,
        intDomains = arrayOf(IntDomain(0, 4), IntDomain(yLow, 4)),
        factors = listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 4)),
        openIntHi = booleanArrayOf(openX, openY),
    )

    private fun boundedSum(lower: LongArray, upper: LongArray) = Problem(
        numBoolVars = 0,
        numIntVars = 3,
        intDomains = Array(3) { IntDomain(0, 5) },
        factors = listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 5)),
        modelBounds = IntBounds.fromModelBounds(lower, upper, null, Bits(3).also { it.set(2) }),
    )

    private fun openColoring(zLow: Long) = Problem(
        numBoolVars = 0,
        numIntVars = 3,
        intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(zLow, 3)),
        factors = listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.NE, 0),
            Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.NE, 0),
        ),
        openIntHi = booleanArrayOf(false, false, true),
    )

    @Test
    fun `source symmetry breaking should order interchangeable open columns`() {
        val problem = openSum(openX = true, openY = true)

        val after = countFeasible(sourceBroken(problem))

        assertEquals(5, countFeasible(problem))
        assertEquals(3, after, "x <= y keeps one of each swapped pair")
    }

    @Test
    fun `source symmetry breaking should keep columns with different open declarations apart`() {
        listOf(
            openSum(openX = true, openY = false),
            openSum(openX = true, openY = true, yLow = 1),
        ).forEach { problem ->
            assertTrue(Presolver.runSource(problem, symConfig).passesFired.isEmpty())
        }
    }

    @Test
    fun `source symmetry breaking should distinguish model bounds on equal value sets`() {
        val problem = boundedSum(longArrayOf(4, 0, 0), longArrayOf(5, 1, 5))

        assertTrue(Presolver.runSource(problem, symConfig).passesFired.isEmpty())
    }

    @Test
    fun `source symmetry breaking should retain clipped orbit declarations through the finite bake`() {
        val problem = boundedSum(longArrayOf(1, 1, 0), longArrayOf(4, 4, 5))

        val baked = sourceBroken(problem).bake()

        assertEquals(1L, baked.rootIntDomain(0).min)
        assertEquals(4L, baked.rootIntDomain(1).max)
    }

    @Test
    fun `source symmetry breaking should post no propagator-only break over an open column`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            factors = listOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
            ),
            openIntHi = booleanArrayOf(true, true),
        )

        val reduced = sourceBroken(problem)

        assertTrue(reduced.factors.none { it is SymmetryHandling })
    }

    @Test
    fun `an open column admitting part of the values should split their orbit`() {
        assertTrue(Presolver.runSource(openColoring(zLow = 1), symConfig).passesFired.isEmpty())
    }

    @Test
    fun `symmetry breaking should handle exact mixed boolean and integer linear rows`() {
        val rowA = Linear.exact(
            intArrayOf(Term.ofLit(pos(0)), Term.ofIntVar(0)),
            listOf(BigFraction.ONE, BigFraction.ofLong(2)),
            LinearOp.LE,
            BigFraction.ofLong(4),
        )
        val rowB = Linear.exact(
            intArrayOf(Term.ofLit(pos(1)), Term.ofIntVar(1)),
            listOf(BigFraction.ONE, BigFraction.ofLong(2)),
            LinearOp.LE,
            BigFraction.ofLong(4),
        )
        val problem = intProblem(arrayOf(IntDomain(0, 2), IntDomain(0, 2)), rowA, rowB, numBoolVars = 2)

        checkSound("mixed bool-int rows", problem, expectReduced = true)
    }

    @Test
    fun `symmetry breaking should handle verified groups beyond forty members when funded`() {
        val n = 45
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(0L, n.toLong()) },
            factors = listOf(AllDifferent(IntArray(n) { it })),
            openIntHi = BooleanArray(n) { true },
        )
        val matrix = checkNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val res = SymmetryBreaking.breakOnMatrix(matrix, matrix.newCursor(), isFinite = false)

        assertTrue(res.changed)
        assertFalse(res.interrupted)
        val reduced = checkNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(n - 1, reduced.factors.filterIsInstance<Linear>().size)

        val tightMatrix = checkNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val tight = PresolveBudget(50L)
        val stopped = SymmetryBreaking.breakOnMatrix(
            tightMatrix, tightMatrix.newCursor(), isFinite = false, control = tight.orSpent(ExecutionControl.Never),
        )
        assertFalse(stopped.changed)
        assertTrue(stopped.interrupted)
    }

    @Test
    fun `source symmetry should break coupled discrete real nonlinear symmetry without SymmetryHandling`() {
        val problem = realProblem(
            Product.mixed(0, 0, 2),
            Product.mixed(1, 1, 3),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(2, 3), doubleArrayOf(1.0, 1.0), LinearOp.GE, 1.0),
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            realLower = doubleArrayOf(0.0, 0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0, 10.0, 10.0),
        )

        val reduced = Presolver.runSource(problem, symConfig).problem
        val added = reduced.factors.drop(problem.factors.size)

        assertTrue(added.none { it is SymmetryHandling })
        assertTrue(added.filterIsInstance<Linear>().any { it.vars.contentEquals(intArrayOf(0, 1)) })
    }

    @Test
    fun `interval table value symmetry should not certify a swap that changes an interval cell`() {
        val table = Table(
            xs = intArrayOf(0, 1),
            tuples = longArrayOf(2L, 0L, Long.MIN_VALUE, 5L),
            hi = longArrayOf(4L, 0L, Long.MAX_VALUE, 5L),
        )
        val problem = intProblem(
            table,
            IntDomain(1, 4),
            intDomainFromSurvivors(longArrayOf(0L, 5L)),
        ).bake()

        val reduced = Presolver.run(problem, symConfig).problem

        assertEquals(countFeasible(problem), countFeasible(reduced))
        assertTrue(isFeasible(reduced, longArrayOf(3L, 0L)))
    }

    @Test
    fun `sparse full-width domains should not wrap value-symmetry work estimation`() {
        val sparse = intDomainFromSurvivors(longArrayOf(Long.MIN_VALUE, Long.MAX_VALUE))
        val sparseProblem = intProblem(
            AllDifferent(intArrayOf(0, 1)),
            sparse,
            sparse,
        ).bake()
        val sparseMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(sparseProblem, foldSingleVar = false))
        val sparseBudget = PresolveBudget(5_000L)

        val sparseResult = SymmetryBreaking.breakOnMatrix(
            sparseMatrix,
            sparseMatrix.newCursor(),
            isFinite = true,
            control = sparseBudget.orSpent(ExecutionControl.Never),
        )

        assertFalse(sparseResult.infeasible)
        assertTrue(sparseBudget.spent() <= 5_000L)

        val hugeGap = RunsDomain(
            Long.MIN_VALUE,
            Long.MAX_VALUE,
            longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE + 1_000_000L, Long.MAX_VALUE - 1_000_000L, Long.MAX_VALUE),
        )
        val hugeProblem = intProblem(AllDifferent(intArrayOf(0, 1)), hugeGap, hugeGap).bake()
        val hugeMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(hugeProblem, foldSingleVar = false))
        val hugeBudget = PresolveBudget(5_000L)

        val hugeResult = SymmetryBreaking.breakOnMatrix(
            hugeMatrix,
            hugeMatrix.newCursor(),
            isFinite = true,
            control = hugeBudget.orSpent(ExecutionControl.Never),
        )

        assertFalse(hugeResult.infeasible)
        assertTrue(hugeBudget.spent() <= 5_000L)
    }

    @Test
    fun `precedence generation should bound incidences and respect remaining presolve allowance`() {
        val n = 50
        val factors = buildList {
            for (i in 0 until n - 1) add(Linear(longArrayOf(1L, -1L), intArrayOf(i, i + 1), LinearOp.NE, 0L))
            // Break the chain's reversal symmetry so the anonymous value orbit is the only break candidate.
            add(Linear(longArrayOf(1L, -1L), intArrayOf(0, 2), LinearOp.NE, 0L))
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(0L, 4_999L) },
            factors = factors,
        ).bake()

        val fundedMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val fundedBudget = PresolveBudget(Long.MAX_VALUE)
        val funded = SymmetryBreaking.breakOnMatrix(
            fundedMatrix,
            fundedMatrix.newCursor(),
            isFinite = true,
            control = fundedBudget.orSpent(ExecutionControl.Never),
        )
        assertTrue(funded.changed)
        assertFalse(funded.infeasible)
        val reduced = checkNotNull(PresolveMatrixCodec.materialize(fundedMatrix))
        val precedes = reduced.factors.filterIsInstance<ValuePrecedeChain>()
        assertEquals(1, precedes.size)
        assertEquals(n, precedes.single().values.size)
        assertEquals(n, precedes.single().xs.size)

        val tightLimit = fundedBudget.spent() - 10L
        val tightMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val tightBudget = PresolveBudget(tightLimit)
        val tight = SymmetryBreaking.breakOnMatrix(
            tightMatrix,
            tightMatrix.newCursor(),
            isFinite = true,
            control = tightBudget.orSpent(ExecutionControl.Never),
        )
        assertFalse(tight.changed)
        assertFalse(tight.infeasible)
        assertTrue(tight.interrupted)
        assertTrue(tightBudget.spent() <= tightLimit)
        val tightMaterialized = checkNotNull(PresolveMatrixCodec.materialize(tightMatrix))
        assertTrue(tightMaterialized.factors.filterIsInstance<ValuePrecedeChain>().isEmpty())
    }

    @Test
    fun `value orbit verification should settle connected classes in linear sweeps`() {
        val domain = IntDomain(0L, 2_000L)
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1, 2), exceptSet = longArrayOf(0L)),
            domain,
            domain,
            domain,
        ).bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        var polls = 0
        var cancelled = false
        val control = ExecutionControl(
            Cancellation {
                if (++polls >= 100_000) {
                    cancelled = true
                    true
                } else {
                    false
                }
            },
        )

        val result = SymmetryBreaking.breakOnMatrix(matrix, matrix.newCursor(), isFinite = true, control = control)

        assertFalse(result.infeasible)
        assertFalse(result.interrupted)
        assertFalse(cancelled)
        assertTrue(result.changed)
    }

    @Test
    fun `component scoped refinement should finish many disconnected clauses without exhausting work`() {
        val components = 60
        val factors = ArrayList<Clause>(components * 2)
        val objectiveBools = HashSet<Int>(components)
        for (i in 0 until components) {
            val base = 3 * i
            objectiveBools.add(base)
            factors.add(Clause(intArrayOf(pos(base), pos(base + 1), pos(base + 2))))
            factors.add(Clause(intArrayOf(Lit.make(base + 1, false), Lit.make(base + 2, false))))
        }
        val problem = Problem(components * 3, 0, emptyArray(), factors).bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val budget = PresolveBudget(500_000L)

        val result = SymmetryBreaking.breakOnMatrix(
            matrix = matrix,
            cursor = matrix.newCursor(),
            isFinite = true,
            objectiveBoolVars = objectiveBools,
            control = budget.orSpent(ExecutionControl.Never),
        )

        assertFalse(result.infeasible)
        assertFalse(result.interrupted)
        assertTrue(result.changed)
        val reduced = checkNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(components * 3, reduced.factors.count { it is Clause })
    }

    @Test
    fun `split profile mismatch should reject non isomorphic regular components while keeping internal symmetries`() {
        // K_{3,3} (0..5) and the triangular prism (6..11) are both 3-regular with 6 vertices and 9 edges,
        // so they share one base colour cell and identical component sizes, diverging only on refinement splits.
        val edges = listOf(
            0 to 3, 0 to 4, 0 to 5,
            1 to 3, 1 to 4, 1 to 5,
            2 to 3, 2 to 4, 2 to 5,
            6 to 7, 7 to 8, 8 to 6,
            9 to 10, 10 to 11, 11 to 9,
            6 to 9, 7 to 10, 8 to 11,
        )
        val factors = edges.map { (u, v) -> Clause(intArrayOf(pos(u), pos(v))) }
        val problem = Problem(12, 0, emptyArray(), factors).bake()

        val presolved = Presolver.run(problem, symConfig)
        val reduced = presolved.problem

        assertTrue(presolved.passesFired.isNotEmpty())
        assertTrue(countFeasible(reduced) in 1 until countFeasible(problem))
        assertTrue(reduced.factors.none { it is SymmetryHandling })
        val added = reduced.factors.drop(problem.factors.size)
        assertTrue(added.isNotEmpty())
        assertTrue(added.all { it is Clause })
        // Each added lex-leader chain stays within one 6-vertex component (plus its own fresh auxiliaries).
        val components = IntArray(reduced.numBoolVars) { it }
        fun find(x: Int): Int {
            var v = x
            while (components[v] != v) {
                components[v] = components[components[v]]
                v = components[v]
            }
            return v
        }
        for (factor in added) {
            val vars = factor.boolVars
            for (i in 1 until vars.size) components[find(vars[i])] = find(vars[0])
        }
        for (u in 0 until 6) {
            for (v in 6 until 12) assertFalse(find(u) == find(v))
        }
    }
}

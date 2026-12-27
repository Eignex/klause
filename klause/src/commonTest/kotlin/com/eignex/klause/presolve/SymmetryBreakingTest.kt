package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.ValuePrecede
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.Regular
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.intdomain.RunsDomain
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.localsearch.NoInvariant
import com.eignex.klause.localsearch.invariantProjection
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.conditionedRoot
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SymmetryBreakingTest {
    private val symConfig = PresolveConfig.parse("off,+symmetry").withEffort(maxRounds = 1)
    private val objSymConfig = PresolveConfig.parse("off,+objective-symmetry").withEffort(maxRounds = 1)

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

    // Its first and third columns of either kind occur in no factor.
    private val halfRead = intProblem(
        Array(4) { IntDomain(0, 2) },
        Linear(intArrayOf(1, 1), intArrayOf(1, 3), LinearOp.LE, 2),
        Clause(intArrayOf(pos(1), pos(3))),
        numBoolVars = 4,
    ).bake()

    @Test
    fun `live scalar symmetries should exclude unread integer and Boolean columns`() {
        val presolved = Presolver.run(halfRead, symConfig)
        val added = presolved.problem.factors.drop(halfRead.factors.size)

        assertTrue(added.any { it is SymmetryHandling })
        assertTrue(added.any { it is Linear })
        assertTrue(added.any { it is Clause })
        assertTrue(added.all { factor ->
            factor.intVars.all { it == 1 || it == 3 } && factor.boolVars.all { it == 1 || it == 3 }
        })
    }

    @Test
    fun `active objective columns should remain fixed in finite symmetry discovery`() {
        val presolved = Presolver.run(
            halfRead,
            symConfig,
            PresolveContext(objectiveIntCoeffs = mapOf(1 to 1L), objectiveBoolCoeffs = mapOf(1 to 1L)),
        )

        assertTrue(presolved.passesFired.isEmpty())
    }

    @Test
    fun `objective symmetry should prune complete search while retaining each attainable cost`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 1, 2)))).bake()
        for (weight in listOf(-2L, 2L)) {
            val objective = LinearObjective(intCoefficients = LongArray(3) { weight }, constant = 7)
            val context = PresolveContext.of(objective, transformObjective = true)
            val reduced = Presolver.run(problem, objSymConfig, context).problem

            val original = BacktrackSolver(problem).enumerate(BacktrackParams(randomSeed = 0L)).toList()
            val representatives = BacktrackSolver(reduced).enumerate(BacktrackParams(randomSeed = 0L)).toList()

            assertEquals(24, original.size)
            assertEquals(4, representatives.size)
            assertEquals(
                original.map(objective::evaluateLong).toSet(), representatives.map(objective::evaluateLong).toSet(),
            )
            assertTrue(reduced.factors.none { it is ValuePrecede })
        }
    }

    @Test
    fun `objective symmetry should admit the Latin transpose without scalar pair orders`() {
        val factors = (0 until 4).flatMap { i ->
            listOf(
                AllDifferent(IntArray(4) { j -> 4 * i + j }),
                AllDifferent(IntArray(4) { j -> 4 * j + i }),
            )
        }
        val problem = Problem(0, 16, Array(16) { IntDomain(0, 3) }, factors).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(8, 1, 1, 1, 1, 4, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1))
        val context = PresolveContext.of(objective, transformObjective = true)

        val reduced = Presolver.run(problem, objSymConfig, context).problem
        val added = reduced.factors.drop(problem.factors.size)

        val symmetry = added.filterIsInstance<SymmetryHandling>().single()
        val transpose = IntArray(16) { i -> 4 * (i % 4) + i / 4 }
        assertTrue(symmetry.generators.any { it.first.contentEquals(transpose) })
        assertEquals(1, added.size)
        val point = longArrayOf(0, 1, 2, 3, 2, 3, 0, 1, 1, 2, 3, 0, 3, 0, 1, 2)
        val image = LongArray(16) { point[transpose[it]] }
        val singlePair = point.copyOf().apply {
            this[1] = point[4]
            this[4] = point[1]
        }
        assertFalse(isFeasible(problem, singlePair))
        assertTrue(isFeasible(problem, image))
        assertTrue(isFeasible(reduced, point))
        assertFalse(isFeasible(reduced, image))
    }

    @Test
    fun `objective symmetry should retain signed Boolean weights and offset`() {
        val problem = Problem(3, 0, emptyArray(), listOf(Clause(intArrayOf(pos(0), pos(1), pos(2))))).bake()
        for (weight in listOf(-3L, 3L)) {
            val objective = LinearObjective(boolWeights = LongArray(3) { weight }, constant = -5)
            val reduced = Presolver.run(
                problem, objSymConfig, PresolveContext.of(objective, transformObjective = true),
            ).problem
            val original = BacktrackSolver(problem).enumerate(BacktrackParams(randomSeed = 0L)).toList()
            val representatives = BacktrackSolver(reduced).enumerate(BacktrackParams(randomSeed = 0L)).toList()

            assertEquals(7, original.size)
            assertEquals(3, representatives.size)
            assertEquals(
                original.map(objective::evaluateLong).toSet(), representatives.map(objective::evaluateLong).toSet(),
            )
        }
    }

    @Test
    fun `objective symmetry should distinguish signed coefficients`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 1)))).bake()
        for (coefficients in listOf(longArrayOf(-1, 1), longArrayOf(1, 2), longArrayOf(0, 1))) {
            val context = PresolveContext.of(LinearObjective(intCoefficients = coefficients), transformObjective = true)

            assertTrue(Presolver.run(problem, objSymConfig, context).passesFired.isEmpty())
        }
    }

    @Test
    fun `objective symmetry should require exact nonsensitive unannotated admission`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 1, 2)))).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val exact = PresolveContext.of(objective, transformObjective = true)
        val pass = PresolvePass.BREAK_OBJECTIVE_SYMMETRIES

        for (context in listOf(
            PresolveContext.of(objective),
            exact.copy(solutionSetSensitive = true),
            exact.copy(modelBreaksSymmetry = true),
        )) {
            assertTrue(Presolver.run(problem, objSymConfig, context).passesFired.isEmpty())
        }
        assertTrue(PresolveConfig.DEFAULT.resolved(pass, exact))
        assertFalse(PresolveConfig.parse("default,+objective-symmetry").forLocalSearch().resolved(pass, exact))
        assertFalse(PresolveConfig.parse("off,+objective-symmetry").resolved(
            pass, exact.copy(solutionSetSensitive = true),
        ))
    }

    @Test
    fun `automatic optimization should schedule only one symmetry scan`() {
        val context = PresolveContext.of(
            LinearObjective(intCoefficients = longArrayOf(1, 1)), transformObjective = true,
        )

        val automatic = PresolveConfig.DEFAULT.problemPasses(context)
        val protected = PresolveConfig.parse("default,-objective-symmetry").problemPasses(context)

        assertTrue(PresolvePass.BREAK_OBJECTIVE_SYMMETRIES in automatic)
        assertFalse(PresolvePass.BREAK_SYMMETRIES in automatic)
        assertFalse(PresolvePass.BREAK_OBJECTIVE_SYMMETRIES in protected)
        assertTrue(PresolvePass.BREAK_SYMMETRIES in protected)
        assertFalse(PresolvePass.BREAK_OBJECTIVE_SYMMETRIES in PresolveConfig.DEFAULT.problemPasses(context,
            PresolvePass.Capability.SOURCE))
    }

    @Test
    fun `objective symmetry should preserve root holes and opening pins`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        val context = PresolveContext.of(objective, transformObjective = true)
        val factors = listOf(AllDifferent(intArrayOf(0, 1)))
        val pinned = Problem(0, 2, Array(2) { IntDomain(0, 3) }, factors).bake()
            .conditionedRoot(Assumptions.None.withInt(0, 3), ExecutionControl.Never)
        val holes = Problem(0, 2, arrayOf(IntDomain(0, 3).excludeValue(1), IntDomain(0, 3)), factors).bake()

        for (problem in listOf(pinned, holes)) {
            assertTrue(Presolver.run(problem, objSymConfig, context).passesFired.isEmpty())
        }
    }

    @Test
    fun `value protection should follow the exact objective rather than stale support metadata`() {
        val problem = Problem(
            0, 3, arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(5, 7)),
            listOf(AllDifferent(intArrayOf(0, 1)), Table(intArrayOf(2), longArrayOf(5, 6, 7))),
        ).bake()
        val context = PresolveContext(
            objectiveIntCoeffs = mapOf(0 to 1L),
            linearObjective = LinearObjective(intCoefficients = longArrayOf(0, 0, -1)),
        )

        val reduced = Presolver.run(problem, objSymConfig, context).problem

        assertTrue(isFeasible(reduced, longArrayOf(0, 1, 7)))
    }

    @Test
    fun `objective symmetry should keep unread objective columns fixed`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 2)))).bake()
        val context = PresolveContext.of(
            LinearObjective(intCoefficients = longArrayOf(1, 1, 1)), transformObjective = true,
        )

        val reduced = Presolver.run(problem, objSymConfig, context).problem
        val added = reduced.factors.drop(problem.factors.size)

        assertTrue(added.any { it is SymmetryHandling })
        assertTrue(added.all { 1 !in it.intVars })
    }

    @Test
    fun `an interrupted objective symmetry scan should post no break`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 1, 2)))).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, objective = objective, foldSingleVar = false))
        val budget = PresolveBudget(1)

        val result = SymmetryBreaking.breakOnMatrix(
            matrix = matrix,
            cursor = matrix.newCursor(),
            isFinite = true,
            objective = objective,
            useObjectiveSymmetry = true,
            control = budget.orSpent(ExecutionControl.Never),
        )

        assertFalse(result.changed)
        assertTrue(result.interrupted)
        assertTrue(budget.spent() > 0)
    }

    @Test
    fun `newly exposed value orbits should retain an optimal objective assignment`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(1, 2, 3)),
            IntDomain(1, 1), IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2),
        ).bake()
        val optimal = longArrayOf(1, 0, 1, 2)

        val reduced = Presolver.run(problem, symConfig, PresolveContext(objectiveIntCoeffs = mapOf(1 to 1L))).problem

        assertTrue(isFeasible(reduced, optimal))
    }

    @Test
    fun `unread domains should neither split value orbits nor enter precedence chains`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 2)),
            IntDomain(0, 2), IntDomain(0, 1), IntDomain(0, 2),
        ).bake()

        val chains = Presolver.run(problem, symConfig).problem.factors.filterIsInstance<ValuePrecede>()

        assertEquals(setOf(0L to 1L, 1L to 2L), chains.map { it.s to it.t }.toSet())
        assertTrue(chains.all { it.xs.contentEquals(intArrayOf(0, 2)) })
    }

    @Test
    fun `domain holes should split value orbits where the containing columns change`() {
        val holed = IntDomain(0, 4).excludeValue(1).excludeValue(3)
        val problem = intProblem(AllDifferent(intArrayOf(0, 1, 2)), holed, holed, IntDomain(0, 4)).bake()

        val chains = Presolver.run(problem, symConfig).problem.factors.filterIsInstance<ValuePrecede>()

        assertEquals(setOf(0L to 2L, 2L to 4L), chains.map { it.s to it.t }.toSet())
        assertTrue(chains.all { it.xs.contentEquals(intArrayOf(0, 1)) })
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

    private fun twoPumpMilp(
        secondRealUpper: Double = 10.0,
        secondRealCoeff: Double = 1.0,
    ): Problem = realProblem(
        Linear(intArrayOf(0), doubleArrayOf(-10.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
        Linear(intArrayOf(1), doubleArrayOf(-10.0), intArrayOf(1), doubleArrayOf(secondRealCoeff), LinearOp.LE, 0.0),
        Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 12.0),
        intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
        realLower = doubleArrayOf(0.0, 0.0),
        realUpper = doubleArrayOf(10.0, secondRealUpper),
    )

    @Test
    fun `mixed integer objective symmetry should detect coupled real and integer symmetries`() {
        val objective = LinearObjective(
            intCoefficients = longArrayOf(5L, 5L),
            realCoefficients = doubleArrayOf(2.5, 2.5),
        )
        val context = PresolveContext.of(objective, transformObjective = true)
        val exact = twoPumpMilp()
        val numerical = exact.withSourceSemantics(tolerantSemantics(SourceFormat.MPS, absolute = 1_000_000L))

        for (problem in listOf(exact, numerical)) {
            val reduced = Presolver.run(problem.bake(), objSymConfig, context).problem
            val added = reduced.factors.drop(problem.factors.size)
            val symmetry = added.filterIsInstance<SymmetryHandling>().single()

            assertTrue(symmetry.generators.any { it.first.contentEquals(intArrayOf(1, 0)) })
            assertTrue(added.filterIsInstance<Linear>().any { row ->
                row.vars.contentEquals(intArrayOf(0, 1)) && row.op == LinearOp.LE
            })
        }
    }

    @Test
    fun `mixed integer symmetry should reject asymmetric real bounds coefficients or objective`() {
        val equalObjective = LinearObjective(
            intCoefficients = longArrayOf(5L, 5L),
            realCoefficients = doubleArrayOf(2.5, 2.5),
        )
        val unequalObjective = LinearObjective(
            intCoefficients = longArrayOf(5L, 5L),
            realCoefficients = doubleArrayOf(2.5, 3.5),
        )
        val cases = listOf(
            twoPumpMilp(secondRealUpper = 8.0) to equalObjective,
            twoPumpMilp(secondRealCoeff = 2.0) to equalObjective,
            twoPumpMilp() to unequalObjective,
        )

        for ((problem, objective) in cases) {
            val context = PresolveContext.of(objective, transformObjective = true)
            assertTrue(Presolver.run(problem.bake(), objSymConfig, context).passesFired.isEmpty())
        }
    }

    @Test
    fun `mixed integer protection mode should keep real objective columns fixed`() {
        val problem = twoPumpMilp().bake()
        val base = PresolveContext.of(
            LinearObjective(realCoefficients = doubleArrayOf(2.5, 5.0)),
            transformObjective = false,
        )
        val copied = base.copy(modelBreaksSymmetry = false)

        for (context in listOf(base, copied)) {
            assertTrue(Presolver.run(problem, symConfig, context).passesFired.isEmpty())
        }
    }

    @Test
    fun `three way coupled mixed integer symmetry should emit full scalar chain`() {
        val problem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-10.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(1), doubleArrayOf(-10.0), intArrayOf(1), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(2), doubleArrayOf(-10.0), intArrayOf(2), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), LinearOp.GE, 15.0),
            intDomains = Array(3) { IntDomain(0, 1) },
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0, 10.0),
        )

        val reduced = Presolver.run(problem.bake(), symConfig).problem
        val added = reduced.factors.drop(problem.factors.size)
        val linearOrders = added.filterIsInstance<Linear>().map { it.vars.toList() }.toSet()

        assertTrue(added.any { it is SymmetryHandling })
        assertTrue(listOf(0, 1) in linearOrders)
        assertTrue(listOf(1, 2) in linearOrders)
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
    fun `finite pipeline should post SymmetryHandling for bounded mixed integer feasibility models`() {
        val problem = realProblem(
            Linear(intArrayOf(0, 1), doubleArrayOf(-2.0, -3.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(2, 3), doubleArrayOf(-2.0, -3.0), intArrayOf(1), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 2.0),
            intDomains = Array(4) { IntDomain(0, 1) },
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )

        val outcome = PresolvePipeline.run(
            problem, null, symConfig, solutionSetSensitive = false, presolveBudget = PresolveBudget(Long.MAX_VALUE),
        )
        val added = outcome.problem.factors.drop(problem.factors.size)
        val symmetry = added.filterIsInstance<SymmetryHandling>().single()

        assertTrue(symmetry.generators.any { it.first.contentEquals(intArrayOf(2, 3, 0, 1)) })
        assertTrue(added.none { it is Linear })
    }

    @Test
    fun `pure continuous models should skip discrete symmetry breaking`() {
        val problem = realProblem(
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 5.0),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )

        assertTrue(Presolver.runSource(problem, symConfig).passesFired.isEmpty())
        assertTrue(Presolver.run(problem.bake(), symConfig).passesFired.isEmpty())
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
        val precedes = reduced.factors.filterIsInstance<ValuePrecede>()
        assertEquals(n - 1, precedes.size)

        val tightLimit = fundedBudget.spent() - 1_000L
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
        assertTrue(tightMaterialized.factors.filterIsInstance<ValuePrecede>().isEmpty())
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
        val symmetry = reduced.factors.filterIsInstance<SymmetryHandling>().single()
        for ((_, boolMap) in symmetry.generators) {
            for (v in 0 until 6) assertTrue(boolMap[v] in 0 until 6)
            for (v in 6 until 12) assertTrue(boolMap[v] in 6 until 12)
        }
    }
}

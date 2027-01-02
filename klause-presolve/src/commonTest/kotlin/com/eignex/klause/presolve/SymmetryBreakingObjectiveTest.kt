package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.ValuePrecedeChain
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.conditionedRoot
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SymmetryBreakingObjectiveTest {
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
            assertTrue(reduced.factors.none { it is ValuePrecedeChain })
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
        val pass = PresolvePass.BREAK_SYMMETRIES

        for (context in listOf(
            PresolveContext.of(objective),
            exact.copy(solutionSetSensitive = true),
            exact.copy(modelBreaksSymmetry = true),
        )) {
            assertTrue(Presolver.run(problem, objSymConfig, context).passesFired.isEmpty())
        }
        assertTrue(PresolveConfig.DEFAULT.resolved(pass, exact))
        assertFalse(PresolveConfig.parse("default,+symmetry").forLocalSearch().resolved(pass, exact))
        assertFalse(PresolveConfig.parse("off,+symmetry").resolved(
            pass, exact.copy(solutionSetSensitive = true),
        ))
    }

    @Test
    fun `automatic optimization should enable objective symmetry unless protected for incomplete routes`() {
        val context = PresolveContext.of(
            LinearObjective(intCoefficients = longArrayOf(1, 1)), transformObjective = true,
        )

        val automatic = PresolveConfig.DEFAULT
        val protected = automatic.withoutAutomaticObjectiveSymmetry()
        val explicit = PresolveConfig.parse("default,+symmetry").withoutAutomaticObjectiveSymmetry()
        val disabled = PresolveConfig.parse("default,-symmetry")

        assertTrue(PresolvePass.BREAK_SYMMETRIES in automatic.problemPasses(context))
        assertTrue(automatic.usesObjectiveSymmetry(context))
        assertTrue(PresolvePass.BREAK_SYMMETRIES in protected.problemPasses(context))
        assertFalse(protected.usesObjectiveSymmetry(context))
        assertTrue(explicit.usesObjectiveSymmetry(context))
        assertFalse(PresolvePass.BREAK_SYMMETRIES in disabled.problemPasses(context))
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
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, objective = objective))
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
    fun `channel coupled binary objective symmetry should lower to clauses without SymmetryHandling`() {
        val objective = LinearObjective(boolWeights = longArrayOf(1, 1, 1))
        val context = PresolveContext.of(objective, transformObjective = true)
        for (channelValue in listOf(1, 0)) {
            val problem = Problem(
                3,
                4,
                arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3)),
                listOf(
                    Linear(intArrayOf(1, 1, 1, -1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 0),
                    Linear.reified(pos(0), intArrayOf(1), intArrayOf(0), LinearOp.EQ, channelValue),
                    Linear.reified(pos(1), intArrayOf(1), intArrayOf(1), LinearOp.EQ, channelValue),
                    Linear.reified(pos(2), intArrayOf(1), intArrayOf(2), LinearOp.EQ, channelValue),
                ),
            ).bake()

            val reduced = Presolver.run(problem, objSymConfig, context).problem
            val added = reduced.factors.drop(problem.factors.size)
            val original = BacktrackSolver(problem).enumerate(BacktrackParams(randomSeed = 0L)).toList()
            val representatives = BacktrackSolver(reduced).enumerate(BacktrackParams(randomSeed = 0L)).toList()

            assertTrue(added.none { it is SymmetryHandling })
            assertEquals(2, added.count { it is Clause })
            assertEquals(8, original.size)
            assertEquals(4, representatives.size)
            assertEquals(
                original.map(objective::evaluateLong).toSet(),
                representatives.map(objective::evaluateLong).toSet(),
            )
        }
    }

    @Test
    fun `fixed discrete columns should not emit symmetry breaks`() {
        val problem = Problem(
            2,
            1,
            arrayOf(IntDomain(0, 2)),
            listOf(
                Clause(intArrayOf(pos(0))),
                Clause(intArrayOf(pos(1))),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            ),
        ).bake()

        assertTrue(Presolver.run(problem, symConfig).passesFired.isEmpty())
    }
}

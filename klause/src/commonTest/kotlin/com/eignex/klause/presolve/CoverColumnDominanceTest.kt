package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CoverColumnDominanceTest {
    private fun pins(
        problem: Problem,
        costs: Map<Int, Long>,
        control: ExecutionControl = ExecutionControl.Never,
    ): List<Clause> {
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, control = ExecutionControl.Never, foldSingleVar = false),
        )
        val result = CoverColumnDominance.pinOnMatrix(matrix, costs, control)
        if (!result.changed) return emptyList()
        val out = ArrayList<Clause>()
        for (b in 0 until matrix.numBoolVars) {
            if (matrix.columns.isNewlyPinnedBool(b)) {
                out.add(Clause(intArrayOf(Lit.make(b, false))))
            }
        }
        return out
    }

    @Test
    fun `a strictly cheaper covering column should replace the expensive column in both lanes`() {
        val problem = Problem(2, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))))
        val context = PresolveContext(objectiveBoolCoeffs = mapOf(0 to 2L, 1 to 1L))
        val config = PresolveConfig.parse("off,+dual-fix").withEffort(maxRounds = 1)

        val source = Presolver.runSource(problem, config, context)
        val finite = Presolver.run(problem.bake(), config, context)

        assertTrue(source.problem.factors.any {
            it is Clause &&
                it.literals.contentEquals(intArrayOf(Lit.make(0, false)))
        })
        assertEquals(false, (finite.problem.rootDeductions as? PropagationResult.Implied)?.boolValueOrNull(0))
    }

    @Test
    fun `a tight budget slice should interrupt before upfront column buffer allocation`() {
        val numBools = 512
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(numBools, 0, emptyArray(), listOf(clause))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val costs = mapOf(0 to 2L, 1 to 1L)
        val budget = PresolveBudget(64)

        val result = CoverColumnDominance.pinOnMatrix(matrix, costs, budget.orSpent(ExecutionControl.Never))

        assertFalse(result.changed)
        assertTrue(result.interrupted)
        assertTrue(budget.spent() <= 2L)
    }

    @Test
    fun `indexed weights should fund comparisons for a wide positive cover`() {
        val negativeCount = 128
        val width = 90
        val widthEnd = negativeCount + width
        val cheapest = widthEnd - 1
        val clause = Clause(IntArray(width) { Lit.make(negativeCount + it, true) })
        val problem = Problem(widthEnd, 0, emptyArray(), listOf(clause))
        val weights = LongArray(widthEnd) { if (it < negativeCount) -1 else 2 }
        weights[cheapest] = 1
        val context = PresolveContext.of(LinearObjective(boolWeights = weights))

        val pins = pins(problem, context.objectiveBoolCoeffs, ExecutionControl.Never)

        assertEquals(
            (negativeCount until cheapest).map { Lit.make(it, false) },
            pins.map { it.literals.single() },
        )
    }

    @Test
    fun `cover dominance should ignore a dropped unsupported reader`() {
        val blocker = Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true)))
        val covered = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val privateReader = Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true)))
        val problem = Problem(3, 0, emptyArray(), listOf(blocker, covered, privateReader))
        val costs = mapOf(0 to 2L, 1 to 1L)
        val token = ExecutionControl.Never
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        assertFalse(CoverColumnDominance.pinOnMatrix(matrix, costs, token).changed)
        matrix.tombstone(0)

        val result = CoverColumnDominance.pinOnMatrix(matrix, costs, token)

        assertTrue(result.changed)
        assertEquals(false, matrix.columns.boolValueOrNull(0))
    }

    @Test
    fun `source dual fixing should pin cheaply without acquiring cover readers for negative costs`() {
        val row = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(row))
        val context = PresolveContext(objectiveBoolCoeffs = mapOf(0 to -1L, 1 to 0L))

        val reduced = Presolver.runSource(
            problem, PresolveConfig.parse("off,+dual-fix").withEffort(maxRounds = 1), context,
        )

        assertTrue(reduced.problem.factors.any {
            it is Clause &&
                it.literals.contentEquals(intArrayOf(Lit.make(0, true)))
        })
    }

    @Test
    fun `strict replacement chains should retain a covering terminal regardless of column order`() {
        for (costs in listOf(mapOf(0 to 3L, 1 to 2L, 2 to 1L), mapOf(0 to 1L, 1 to 2L, 2 to 3L))) {
            val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)))
            val problem = Problem(3, 0, emptyArray(), listOf(clause))

            val pins = pins(problem, costs, ExecutionControl.Never)

            assertEquals(2, pins.size)
            val remaining = (0 until 8).filter { mask -> holds(clause, mask) && pins.all { holds(it, mask) } }
            assertEquals(1, remaining.size)
            assertEquals(1L, costs.entries.sumOf { (v, c) -> if (remaining.single() and (1 shl v) != 0) c else 0L })
        }
    }

    @Test
    fun `ties negative replacements and maximization should not admit cost dominance`() {
        val problem = Problem(2, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))))
        for (objective in listOf(
            LinearObjective(boolWeights = longArrayOf(2, 2)),
            LinearObjective(boolWeights = longArrayOf(2, -1)),
            LinearObjective(boolWeights = longArrayOf(2, 1)).negated(),
        )) {
            val context = PresolveContext.of(objective)

            val pins = pins(problem, context.objectiveBoolCoeffs, ExecutionControl.Never)

            assertTrue(pins.isEmpty())
        }
    }

    @Test
    fun `an absent replacement cost should mean zero`() {
        val problem = Problem(2, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))))

        val pins = pins(problem, mapOf(0 to 2L), ExecutionControl.Never)

        assertEquals(listOf(Lit.make(0, false)), pins.map { it.literals.single() })
    }

    @Test
    fun `negative literals conditional rows and other readers should exclude either column`() {
        for (v in 0..1) {
            val literal = Lit.make(v, true)
            val readers = listOf(
                Clause(intArrayOf(Lit.make(v, false), Lit.make(2, true))),
                Clause(intArrayOf(literal)),
                Cardinality(intArrayOf(literal, Lit.make(2, true)), min = 1, max = 1),
                PseudoBoolean(longArrayOf(1), intArrayOf(literal), PbOp.GE, 0),
                ReifiedPseudoBoolean(2, longArrayOf(1), intArrayOf(literal), PbOp.GE, 1),
            )
            for (reader in readers) {
                val problem = boolProblem(3, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))), reader)

                assertTrue(pins(problem, mapOf(0 to 2L, 1 to 1L), ExecutionControl.Never).isEmpty())
            }
        }
    }

    @Test
    fun `signature collisions should still require exact incidence inclusion`() {
        val factors = ArrayList<Factor>()
        factors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))
        repeat(63) { factors.add(Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true)))) }
        factors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))))
        factors.add(Clause(intArrayOf(Lit.make(1, true), Lit.make(3, true))))
        val problem = Problem(4, 0, emptyArray(), factors)

        val pins = pins(problem, mapOf(0 to 2L, 1 to 1L, 2 to 3L, 3 to 3L), ExecutionControl.Never)

        assertTrue(pins.isEmpty())
    }

    @Test
    fun `interruption at every work boundary should keep only sound completed pins`() {
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true))),
        )
        val problem = Problem(4, 0, emptyArray(), clauses)
        val costs = mapOf(0 to 3L, 1 to 2L, 2 to 1L, 3 to 1L)
        var completePins = false
        for (limit in 0L..100L) {
            val budget = PresolveBudget(limit)

            val pins = pins(problem, costs, budget.orSpent(ExecutionControl.Never))

            assertTrue(budget.spent() <= limit)
            val feasible = (0 until 16).filter { mask -> clauses.all { holds(it, mask) } }
            val reduced = feasible.filter { mask -> pins.all { holds(it, mask) } }
            fun cost(mask: Int) = costs.entries.sumOf { (v, c) -> if (mask and (1 shl v) != 0) c else 0L }
            assertEquals(feasible.minOf(::cost), reduced.minOf(::cost))
            if (budget.spent() < limit) completePins = pins.isNotEmpty()
        }
        assertTrue(completePins)
    }

    @Test
    fun `an interrupted index should not overlook a late unsupported reader`() {
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
        )
        for (limit in 0L..40L) {
            val budget = PresolveBudget(limit)

            val pins = pins(
                problem,
                mapOf(0 to 2L, 1 to 1L),
                budget.orSpent(ExecutionControl.Never),
            )

            assertTrue(pins.isEmpty())
        }
    }

    @Test
    fun `broad candidate scans should be bounded by presolve budget and resume across slices`() {
        val width = 48
        val factors = (0 until width).map { row ->
            Clause((0 until width).filter { it != row }.map { Lit.make(it, true) }.toIntArray())
        } + listOf(
            Clause(intArrayOf(Lit.make(width, true), Lit.make(width + 1, true))),
            Clause(intArrayOf(Lit.make(width + 1, true), Lit.make(width + 2, true))),
        )
        val problem = Problem(width + 3, 0, emptyArray(), factors)
        val costs = (0 until width).associateWith { it.toLong() + 1L } +
            mapOf(width to 5L, width + 1 to 1L, width + 2 to 1L)
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val resume = PassResume()

        val firstBudget = PresolveBudget(6_000L)
        val first = CoverColumnDominance.pinOnMatrix(
            matrix, costs, firstBudget.orSpent(ExecutionControl.Never), resume,
        )
        assertTrue(first.interrupted)
        assertTrue(firstBudget.spent() in 6_000L..6_200L)

        val secondBudget = PresolveBudget(Long.MAX_VALUE)
        val second = CoverColumnDominance.pinOnMatrix(
            matrix, costs, secondBudget.orSpent(ExecutionControl.Never), resume,
        )
        assertTrue(second.changed)
        assertFalse(second.interrupted)
        assertEquals(false, matrix.columns.boolValueOrNull(width))
    }

    @Test
    fun `an original WCNF optimum should retain its source witness and objective after cover fixing`() {
        val document = Dimacs.parseWcnf("p wcnf 2 4 10\n10 1 2 0\n1 -1 0\n1 -1 0\n1 -2 0\n")
        val shape = com.eignex.klause.solver.source.SourceSetup.prepare(
            com.eignex.klause.solver.source.SourceSetupRequest(
                com.eignex.klause.solver.source.SourceAttachment(document),
                com.eignex.klause.solver.plan.ExecutionOperation.OPTIMIZE,
                com.eignex.klause.solver.plan.FiniteEngine.BACKTRACK,
            ),
        ).finiteShape()
        val objective = assertNotNull(shape.linearObjective)

        val prepared = PresolvePipeline.run(shape.problem, objective, PresolveConfig.parse("off,+dual-fix"), false)
        val result = BacktrackSolver(prepared.problem.bake()).minimize(
            prepared.objective ?: objective,
            BacktrackParams(randomSeed = 0L),
        )
        val witness = prepared.reconstruct(assertNotNull(result.assignment))

        assertTrue(prepared.changed)
        assertFalse(witness.boolValue(0))
        assertTrue(witness.boolValue(1))
        assertEquals(1L, objective.evaluateLong(witness))
        val mask = (if (witness.boolValue(0)) 1 else 0) or (if (witness.boolValue(1)) 2 else 0)
        assertTrue(document.hardClauses.all { holds(Clause(it), mask) })
        assertEquals(
            objective.evaluateLong(witness),
            document.fixedCost + document.softClauses
                .filter { !holds(Clause(it.literals), mask) }.sumOf { it.weight }
        )
        val assumptions = Assumptions.None.withBool(0, witness.boolValue(0)).withBool(1, witness.boolValue(1))
        assertFalse(shape.problem.propagate(assumptions) is PropagationResult.Unsat)
    }

    @Test
    fun `direct non uniform WCNF should apply cover column dominance through priced unit channels`() {
        val document = Dimacs.parseWcnf(
            """
            p wcnf 2 3 10
            10 1 2 0
            2 -1 0
            1 -2 0
            """.trimIndent(),
        )
        val shape = com.eignex.klause.solver.source.SourceSetup.prepare(
            com.eignex.klause.solver.source.SourceSetupRequest(
                com.eignex.klause.solver.source.SourceAttachment(document),
                com.eignex.klause.solver.plan.ExecutionOperation.OPTIMIZE,
                com.eignex.klause.solver.plan.FiniteEngine.BACKTRACK,
            ),
        ).finiteShape()
        val objective = assertNotNull(shape.linearObjective)

        val prepared = PresolvePipeline.run(shape.problem, objective, PresolveConfig.parse("off,+dual-fix"), false)
        val result = BacktrackSolver(prepared.problem.bake()).minimize(
            prepared.objective ?: objective,
            BacktrackParams(randomSeed = 0L),
        )
        val witness = prepared.reconstruct(assertNotNull(result.assignment))

        assertTrue(prepared.changed)
        assertFalse(witness.boolValue(0))
        assertTrue(witness.boolValue(1))
        assertEquals(1L, objective.evaluateLong(witness))
    }

    @Test
    fun `multiple positive equivalence channels should sum into the covered column cost`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(0, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(0, false))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(0, true))),
        )

        val pins = pins(problem, mapOf(1 to 4L, 2 to 2L, 3 to 3L))

        assertEquals(
            setOf(Lit.make(0, false), Lit.make(2, false), Lit.make(3, false)),
            pins.map { it.literals.single() }.toSet(),
        )
    }

    @Test
    fun `an opposite polarity equivalence channel should not admit cover dominance`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, false))),
        )

        assertTrue(pins(problem, mapOf(0 to 2L, 1 to 1L, 2 to 5L)).isEmpty())
    }

    @Test
    fun `a shared guard channel should not admit cover dominance`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(0, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        )

        assertTrue(pins(problem, mapOf(1 to 1L, 2 to 5L)).isEmpty())
    }

    @Test
    fun `a negative cost equivalence channel should not admit cover dominance`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(0, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, true))),
        )

        assertTrue(pins(problem, mapOf(0 to 10L, 1 to 6L, 2 to -5L)).isEmpty())
    }

    @Test
    fun `an overflowing equivalence channel cost should not admit cover dominance`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(0, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, true))),
        )

        assertTrue(pins(problem, mapOf(0 to Long.MAX_VALUE, 1 to 1L, 2 to 1L)).isEmpty())
    }

    @Test
    fun `complete solution queries should retain every assignment despite an explicit dual fix override`() {
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause))
        val objective = LinearObjective(boolWeights = longArrayOf(2, 1))
        val context = PresolveContext.of(objective, solutionSetSensitive = true)
        for (config in listOf(
            PresolveConfig.DEFAULT,
            PresolveConfig.parse("off,+dual-fix"),
            PresolveConfig.parse("all"),
        )) {
            assertFalse(config.resolved(PresolvePass.DUAL_FIX, context))
        }
        val config = PresolveConfig.parse("off,+dual-fix")

        val source = Presolver.runSource(problem, config, context)
        val finite = PresolvePipeline.run(problem, objective, config, solutionSetSensitive = true)

        assertTrue(source.passesFired.isEmpty())
        assertFalse(finite.changed)
        assertEquals(
            listOf(1, 2, 3),
            (0 until 4).filter { mask ->
                finite.problem.factors.all { holds(it as Clause, mask) }
            }
        )
    }

    private fun holds(clause: Clause, mask: Int): Boolean = clause.literals.any {
        (mask and (1 shl Lit.variable(it)) != 0) == Lit.isPositive(it)
    }
}

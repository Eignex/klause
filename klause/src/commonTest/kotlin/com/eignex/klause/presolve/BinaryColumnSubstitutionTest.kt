package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.values
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.TableauCutRequest
import com.eignex.klause.lp.engine.integerTableauCuts
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BinaryColumnSubstitutionTest {
    @Test
    fun `a declared binary row should become a clause with a feasible reconstruction`() {
        val source = Linear(longArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 1)
        val model = problem(3, listOf(object : Factor by source, Propagator by source.propagatorProjection() {}))

        val result = checkNotNull(substitute(model))

        assertEquals(3, result.columns)
        assertEquals(1, result.problem.factors.count { it is Clause })
        val sample = result.reconstruct(Sample(booleanArrayOf(true, false, false), longArrayOf(0, 0, 0)))
        assertTrue(isFeasible(model, sample))
    }

    @Test
    fun `unary binary inequalities and disequalities should preserve their source assignments`() {
        for ((op, coefficient, bound) in listOf(
            Triple(LinearOp.LE, 2L, 0L),
            Triple(LinearOp.GE, -2L, -1L),
            Triple(LinearOp.NE, 2L, 2L),
            Triple(LinearOp.EQ, Long.MIN_VALUE, Long.MIN_VALUE),
        )) {
            val model = intProblem(
                binary(1),
                Linear.reified(Lit.make(0, true), longArrayOf(coefficient), intArrayOf(0), op, bound),
                numBoolVars = 1,
            )
            val result = checkNotNull(substitute(model))
            val expected = buildSet {
                for (indicator in listOf(false, true)) {
                    for (value in 0L..1L) {
                        if (isFeasible(model, longArrayOf(value), booleanArrayOf(indicator))) add(indicator to value)
                    }
                }
            }

            val assignments = BacktrackSolver(result.problem).enumerate(BacktrackParams(randomSeed = 0L))
                .map(result.reconstruct).map { it.bools.single() to it.ints.single() }.toList()

            assertEquals(expected, assignments.toSet())
            assertEquals(expected.size, assignments.size)
        }
    }

    @Test
    fun `multiple binary indicators should retain their shared integer meaning`() {
        val model = intProblem(
            binary(1),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
            numBoolVars = 2,
        )

        val result = checkNotNull(substitute(model))
        val assignments = BacktrackSolver(result.problem).enumerate(BacktrackParams(randomSeed = 0L))
            .map(result.reconstruct).map { it.bools.toList() to it.ints.single() }.toSet()

        assertEquals(setOf(listOf(true, false) to 1L, listOf(false, true) to 0L), assignments)
    }

    @Test
    fun `signed binary rows should preserve source assignments with reused and fresh literals`() {
        for (bound in listOf(0, 1)) {
            val model = intProblem(
                binary(2),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, bound),
                Linear(longArrayOf(3, -2), intArrayOf(0, 1), LinearOp.LE, 1L),
                numBoolVars = 1,
            )
            val result = checkNotNull(substitute(model))
            val expected = buildSet {
                for (indicator in listOf(false, true)) {
                    for (x in 0L..1L) {
                        for (y in 0L..1L) {
                            if (isFeasible(model, longArrayOf(x, y), booleanArrayOf(indicator))) {
                                add(listOf(indicator) to listOf(x, y))
                            }
                        }
                    }
                }
            }

            val assignments = BacktrackSolver(result.problem).enumerate(BacktrackParams(randomSeed = 0L))
                .map(result.reconstruct).map { it.bools.toList() to it.ints.toList() }.toList()

            assertEquals(expected, assignments.toSet())
            assertEquals(expected.size, assignments.size)
        }
    }

    @Test
    fun `columns sharing an indicator should preserve cardinality multiplicity and source assignments`() {
        for (bound in listOf(0, 1)) {
            val model = intProblem(
                binary(2),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, bound),
                Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 1L),
                numBoolVars = 1,
            )
            val result = checkNotNull(substitute(model))

            val assignments = BacktrackSolver(result.problem).enumerate(BacktrackParams(randomSeed = 0L))
                .map(result.reconstruct).map { it.bools.toList() to it.ints.toList() }.toList()

            val expected = if (bound == 0) {
                setOf(listOf(true) to listOf(1L, 0L), listOf(false) to listOf(0L, 1L))
            } else {
                emptySet()
            }
            assertEquals(expected, assignments.toSet())
            assertEquals(expected.size, assignments.size)
        }
    }

    private fun binary(n: Int) = Array<IntDomain>(n) { IntDomain(0, 1) }

    private fun problem(numIntVars: Int, factors: List<Factor>, domains: Array<IntDomain> = binary(numIntVars)) =
        Problem(numBoolVars = 0, numIntVars = numIntVars, intDomains = domains, factors = factors)

    private class Substituted(
        val problem: BakedProblem,
        val columns: Int,
        val reconstruct: (Sample) -> Sample,
    )

    private fun substitute(problem: Problem, objectiveIntVars: Set<Int> = emptySet()): Substituted? {
        val baked = problem.bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false))
        val res = BinaryColumnSubstitution.substituteOnMatrix(matrix, objectiveIntVars = objectiveIntVars)
        if (!res.changed) return null
        val materialized = checkNotNull(PresolveMatrixCodec.materialize(matrix))
        val domains = Array(matrix.numIntVars) { v ->
            matrix.columns.closedIntDomainOrNull(v) ?: baked.rootIntDomain(v)
        }
        val transformed = PresolveShared.rebuildProblem(
            problem = baked,
            factors = materialized.factors.asList(),
            intDomains = domains,
            bakeConfig = BakeConfig.NONE,
            numBoolVars = matrix.numBoolVars,
            seedDeductions = matrix.columns.boolFixings(),
        )
        val lift = matrix.composedRebuilds().asSampleLift() ?: { it }
        return Substituted(transformed, res.substitutedColumns, lift)
    }

    @Test
    fun `a weighted row over binary columns should become a pseudo-boolean with positive weights`() {
        val model = problem(2, listOf(Linear(longArrayOf(3, -2), intArrayOf(0, 1), LinearOp.LE, 1)))

        val result = substitute(model)

        // -3x0 + 2x1 >= -1 normalises to 3*!x0 + 2x1 >= 2.
        val pb = result?.problem?.factors?.filterIsInstance<PseudoBoolean>()?.single()
        assertEquals(listOf(3L, 2L), pb?.weights?.toList())
        assertEquals(2L, pb?.bound)
    }

    @Test
    fun `a column the objective reads should not be substituted`() {
        val model = problem(2, listOf(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1)))

        assertNull(substitute(model, objectiveIntVars = setOf(1)))
    }

    @Test
    fun `a column read by a non-linear factor should stay in the integer lane`() {
        val model = problem(
            2,
            listOf(
                Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Product(a = 0, b = 1, result = 1),
            ),
        )

        assertNull(substitute(model))
    }

    @Test
    fun `composed preparation should preserve the source objective through a Boolean view`() {
        val model = problem(
            5,
            listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 1),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 0, 2), constant = 11)
        val first = PresolvePipeline.run(model, objective, PresolveConfig.parse("binary-columns"), false)
        val adjusted = checkNotNull(first.objective)
        val second = PresolvePipeline.run(first.problem, adjusted, PresolveConfig.NONE, false)
        val chain = first.mapping.then(second.mapping)

        val values = BacktrackSolver(second.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).map { sample ->
            chain.requireObjectivePreserved(objective, adjusted, sample)
            objective.evaluateLong(chain.reconstructFrom(second.problem, sample))
        }.toSet()

        assertEquals(setOf(11L, 13L), values)
        assertEquals(first.problem.numBoolVars, adjusted.boolWeights.size)
        assertTrue(adjusted.boolWeights.any { it == 2L })
        assertTrue(adjusted.intCoefficients.all { it == 0L })
    }

    @Test
    fun `implied linear rows over binary columns should substitute into clauses and pseudo booleans`() {
        for (positive in listOf(true, false)) {
            val guard = Lit.make(0, positive)
            val model = intProblem(
                binary(2),
                Linear.implied(guard, longArrayOf(1L), intArrayOf(0), LinearOp.EQ, 1L),
                Linear.implied(guard, longArrayOf(2L, 1L), intArrayOf(0, 1), LinearOp.LE, 2L),
                numBoolVars = 1,
            )

            val sub = checkNotNull(substitute(model))
            assertEquals(2, sub.columns)
            assertTrue(sub.problem.factors.none { it is Linear })

            val actual = BacktrackSolver(sub.problem).enumerate(BacktrackParams(randomSeed = 0L)).map { sample ->
                val lifted = sub.reconstruct(sample)
                Triple(lifted.bools[0], lifted.ints[0], lifted.ints[1])
            }.toSet()
            val expected = buildSet {
                for (g in listOf(false, true)) {
                    for (x in 0L..1L) {
                        for (y in 0L..1L) {
                            if (isFeasible(model, longArrayOf(x, y), booleanArrayOf(g))) {
                                add(Triple(g, x, y))
                            }
                        }
                    }
                }
            }

            assertEquals(expected, actual, "positive=$positive")
        }
    }

    @Test
    fun `interrupted binary substitution under bounded polling should roll back added booleans`() {
        val count = 70
        val rows = Array<Factor>(count) { i ->
            Linear(longArrayOf(1L, 1L), intArrayOf(i, (i + 1) % count), LinearOp.GE, 1L)
        }
        val model = intProblem(binary(count), *rows, numBoolVars = 1)
        val baked = model.bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(baked))
        val budget = PresolveBudget(1_000_000L)
        val control = budget.orSpent(ExecutionControl { matrix.numBoolVars > 1 }).withBoundedPolling()

        val result = BinaryColumnSubstitution.substituteOnMatrix(matrix, control = control)

        assertTrue(result.interrupted)
        assertFalse(result.changed)
        assertEquals(1, matrix.numBoolVars)
        assertFalse(matrix.modified)
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val mapping = SourceMapping(
            baked,
            materialized,
            TransformationGuarantees.IDENTITY,
            matrix.composedRebuilds(),
        )
        val sample = Sample(booleanArrayOf(false), LongArray(count) { 1L })
        val lifted = mapping.reconstructFrom(materialized, sample)
        assertEquals(1, lifted.numBoolVars)
        assertTrue(isFeasible(model, lifted))
    }

    @Test
    fun `exhausting work during clause ingestion should roll back binary substitution`() {
        val model = intProblem(
            binary(2),
            Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.GE, 1L),
        )
        val baked = model.bake()
        val unlimitedMatrix = assertNotNull(PresolveMatrixCodec.loadFinite(baked))
        val probe = PresolveBudget(10_000L)
        val full = BinaryColumnSubstitution.substituteOnMatrix(unlimitedMatrix, control = probe.slice(10_000L))
        assertTrue(full.changed)
        val totalSpent = probe.spent()
        // Short of the full rewrite by a few units so the final clause ingest hits quota exhaustion.
        val tightLimit = totalSpent - 4L
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(baked))
        val tight = PresolveBudget(tightLimit)

        val result = BinaryColumnSubstitution.substituteOnMatrix(matrix, control = tight.slice(tightLimit))

        assertTrue(result.interrupted)
        assertFalse(result.changed)
        assertEquals(1, matrix.liveSlotCount)
        val out = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertFalse(isFeasible(out, longArrayOf(0L, 0L), booleanArrayOf()))
    }

    @Test
    fun `binary substitution of set partitioning rows preserves equality LP shape and root tableau cut`() {
        // Odd cycle with slacks: x0 + x1 + x3 = 1, x1 + x2 + x4 = 1, x0 + x2 + x5 = 1; min x3 + x4 + x5.
        // LP optimum is x0 = x1 = x2 = 0.5 (obj 0); integer optimum is 1.
        val model = intProblem(
            binary(6),
            Linear(longArrayOf(1L, 1L, 1L), intArrayOf(0, 1, 3), LinearOp.EQ, 1L),
            Linear(longArrayOf(1L, 1L, 1L), intArrayOf(1, 2, 4), LinearOp.EQ, 1L),
            Linear(longArrayOf(1L, 1L, 1L), intArrayOf(0, 2, 5), LinearOp.EQ, 1L),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 0L, 1L, 1L, 1L))
        val presolved = PresolvePipeline.run(
            model, objective, PresolveConfig.parse("off,+binary-columns"), solutionSetSensitive = false,
        )
        val subObjective = assertNotNull(presolved.objective)
        assertEquals(3, presolved.problem.factors.count { it is Cardinality })

        val relaxation = CpToLpRelaxation(presolved.problem, subObjective).build(RootDomains(presolved.problem))
        assertEquals(3, relaxation.model.m)
        for (r in 0 until relaxation.model.m) {
            assertTrue(relaxation.model.hasFiniteUpper(relaxation.model.slackCol(r)))
        }
        val rootSol = assertNotNull(RevisedSimplex(relaxation.model).solve())
        assertEquals(0.0, rootSol.objective, 1e-6)

        val cuts = integerTableauCuts(
            model = relaxation.model,
            basis = assertNotNull(rootSol.basis),
            primal = rootSol.primal,
            request = TableauCutRequest(gomoryCuts = 4, mirCuts = 4),
        )
        val generated = cuts.gomory + cuts.mir
        assertTrue(generated.isNotEmpty())
        val tightened = CpToLpRelaxation(presolved.problem, subObjective).build(
            RootDomains(presolved.problem), extraCuts = generated,
        )
        val tightenedSol = assertNotNull(RevisedSimplex(tightened.model).solve())
        assertEquals(1.0, tightenedSol.objective, 1e-6)
    }

    @Test
    fun `fresh binary substitution alone should skip redundant root construction in finite materialization`() {
        val model = intProblem(
            binary(6),
            Linear(longArrayOf(1L, 1L, 1L), intArrayOf(0, 1, 3), LinearOp.EQ, 1L),
            Linear(longArrayOf(1L, 1L, 1L), intArrayOf(1, 2, 4), LinearOp.EQ, 1L),
            Linear(longArrayOf(1L, 1L, 1L), intArrayOf(0, 2, 5), LinearOp.EQ, 1L),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 0L, 1L, 1L, 1L))
        val freshBudget = PresolveBudget(1_000_000L)

        val freshOutcome = PresolvePipeline.run(
            model,
            objective,
            PresolveConfig.parse("off,+binary-columns"),
            solutionSetSensitive = false,
            cancellation = freshBudget.orSpent(ExecutionControl.Never),
            presolveBudget = freshBudget,
        )

        assertTrue(freshOutcome.changed)
        assertTrue((freshOutcome.problem as BakedProblem).rootBakeComplete)
        assertEquals(0L, freshBudget.rootConstructionEntries)
    }

    @Test
    fun `binary substitution consuming an existing boolean channel should still rebake in finite materialization`() {
        val channeled = intProblem(
            binary(2),
            Linear.reified(Lit.make(0, true), longArrayOf(1L), intArrayOf(0), LinearOp.EQ, 1L),
            Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.EQ, 1L),
            numBoolVars = 1,
        ).bake()
        val channelBudget = PresolveBudget(1_000_000L)

        val channelOutcome = PresolvePipeline.run(
            channeled,
            null,
            PresolveConfig.parse("off,+binary-columns"),
            solutionSetSensitive = false,
            cancellation = channelBudget.orSpent(ExecutionControl.Never),
            presolveBudget = channelBudget,
        )

        assertTrue(channelOutcome.changed)
        assertTrue(channelBudget.rootConstructionEntries > 0L)
        assertTrue(channelOutcome.problem.baked is PropagationResult.Implied)
    }
}

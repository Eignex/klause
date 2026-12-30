package com.eignex.klause.presolve.structural

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.asSampleLift
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ComparisonClauseFoldTest {
    private class FoldOutcome(
        val matrix: PresolveMatrix,
        val changed: Boolean,
    ) {
        val problem: Problem get() = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val reconstruct: ((Sample) -> Sample)? get() = matrix.composedRebuilds().asSampleLift()
    }

    private fun foldSource(
        problem: Problem,
        objectiveBoolVars: Set<Int> = emptySet(),
        keepBinary: Boolean = false,
    ): FoldOutcome {
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val res = ComparisonClauseFold.foldOnMatrix(
            matrix, matrix.newCursor(), objectiveBoolVars = objectiveBoolVars, keepBinary = keepBinary,
        )
        return FoldOutcome(matrix, res.changed)
    }

    private fun foldFinite(
        problem: BakedProblem,
        objectiveBoolVars: Set<Int> = emptySet(),
        keepBinary: Boolean = false,
    ): FoldOutcome {
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val res = ComparisonClauseFold.foldOnMatrix(
            matrix, matrix.newCursor(), objectiveBoolVars = objectiveBoolVars, keepBinary = keepBinary,
        )
        return FoldOutcome(matrix, res.changed)
    }

    private fun keptBinaryFolds(model: Problem): List<FoldOutcome> =
        listOf(foldSource(model, keepBinary = true), foldFinite(model.bake(), keepBinary = true))

    // A clause over x0 >= 1 and x1 <= 1, each reified by its own Boolean, beside `others`.
    private fun reifiedPair(domains: Array<IntDomain>, vararg others: Factor) = problemOf(
        2,
        domains,
        listOf(
            reif(0, 0, LinearOp.GE, 1),
            reif(1, 1, LinearOp.LE, 1),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            *others,
        ),
    )

    // A clause over the Booleans that imply x0 <= 1 and x1 = 2; the two flags are the first one's sign in each role.
    private fun impliedPair(implying: Boolean, claused: Boolean) = problemOf(
        2,
        Array(2) { IntDomain(0, 2) },
        listOf(
            Linear.implied(Lit.make(0, implying), longArrayOf(1L), intArrayOf(0), LinearOp.LE, 1L),
            Linear.implied(Lit.make(1, true), longArrayOf(1L), intArrayOf(1), LinearOp.EQ, 2L),
            Clause(intArrayOf(Lit.make(0, claused), Lit.make(1, true))),
        ),
    )

    @Test
    fun `source and finite folding should restore every original comparison independently of clause polarity`() {
        for (op in LinearOp.entries) {
            for (positive in listOf(false, true)) {
                val model = problemOf(
                    2,
                    Array(2) { IntDomain(0, 2) },
                    listOf(
                        reif(0, 0, op, 1),
                        reif(1, 1, LinearOp.EQ, 1),
                        Clause(intArrayOf(Lit.make(0, positive), Lit.make(1, true))),
                    ),
                )
                val source = foldSource(model)
                val finite = foldFinite(model.bake())
                for (x in 0L..2L) {
                    val expected = when (op) {
                        LinearOp.LE -> x <= 1L
                        LinearOp.EQ -> x == 1L
                        LinearOp.GE -> x >= 1L
                        LinearOp.NE -> x != 1L
                    }
                    val sample = Sample(booleanArrayOf(!expected, false), longArrayOf(x, 1))
                    val restored = listOf(
                        assertNotNull(source.reconstruct)(sample),
                        assertNotNull(finite.reconstruct)(sample),
                    )

                    for (point in restored) {
                        assertContentEquals(booleanArrayOf(expected, true), point.bools, "$op $positive $x")
                        assertContentEquals(sample.ints, point.ints)
                    }
                    assertContentEquals(booleanArrayOf(!expected, false), sample.bools)
                }
            }
        }
    }

    @Test
    fun `folding should reconstruct indicators from every consumed clause with signed coefficients and constants`() {
        val model = problemOf(
            4,
            arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(1, 1)),
            listOf(
                Linear.reified(Lit.make(0, true), intArrayOf(-1, 1), intArrayOf(0, 2), LinearOp.LE, 0),
                reif(1, 1, LinearOp.EQ, 1),
                reif(2, 0, LinearOp.NE, 1),
                reif(3, 1, LinearOp.GE, 2),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(2, true), Lit.make(3, false))),
            ),
        )
        val sample = Sample(booleanArrayOf(true, false, false, true), longArrayOf(0, 1, 1))
        val source = foldSource(model)
        val finite = foldFinite(model.bake())

        val restored = listOf(
            assertNotNull(source.reconstruct)(sample),
            assertNotNull(finite.reconstruct)(sample),
        )

        for (point in restored) {
            assertContentEquals(booleanArrayOf(false, true, true, false), point.bools)
            assertContentEquals(sample.ints, point.ints)
        }
    }

    @Test
    fun `finite folding should reconstruct comparisons simplified by root fixings`() {
        val model = constantShifted(openConstants = false)
        val unfixed = Problem(
            2,
            4,
            Array(4) { IntDomain(0, 3) },
            model.factors + arrayOf(
                Linear(intArrayOf(1), intArrayOf(2), LinearOp.EQ, 1),
                Linear(intArrayOf(1), intArrayOf(3), LinearOp.EQ, 1),
            ),
        )
        val sample = Sample(booleanArrayOf(false, true), longArrayOf(0, 2, 1, 1))
        assertFalse(foldSource(unfixed).changed)

        val folded = foldFinite(unfixed.bake())
        val restored = assertNotNull(folded.reconstruct)(sample)

        assertContentEquals(booleanArrayOf(true, false), restored.bools)
        assertContentEquals(sample.ints, restored.ints)
    }

    @Test
    fun `declared reified comparisons should fold without changing integer solutions`() {
        val first = reif(0, 0, LinearOp.LE, 1)
        val second = reif(1, 1, LinearOp.LE, 1)
        val model = problemOf(
            2,
            Array(2) { IntDomain(0, 2) },
            listOf(
                object : Factor by first, Propagator by first.propagatorProjection() {},
                object : Factor by second, Propagator by second.propagatorProjection() {},
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            ),
        )
        val baked = model.bake()

        val res = Presolver.run(baked, PresolveConfig.parse("off,+comparison-clause").withEffort(maxRounds = 1))

        assertTrue(res.passesFired.isNotEmpty())
        assertIs<ComparisonClause>(res.problem.factors.single())
        assertEquals(intSolutions(model), intSolutions(res.problem))
    }

    @Test
    fun `kept binary comparisons should leave a clause over a convertible 0-1 column reified in either lane`() {
        val model = reifiedPair(arrayOf(IntDomain(0, 1), IntDomain(0, 3)))

        assertTrue(keptBinaryFolds(model).none { it.changed })
    }

    @Test
    fun `kept binary comparisons should still fold a 0-1 column that substitution cannot convert in either lane`() {
        val model = reifiedPair(
            arrayOf(IntDomain(0, 1), IntDomain(0, 3), IntDomain(0, 3)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.LE, 2),
        )

        for (outcome in keptBinaryFolds(model)) {
            assertTrue(outcome.changed)
            val clause = outcome.problem.factors.filterIsInstance<ComparisonClause>().single()
            assertContentEquals(intArrayOf(0, 1), clause.vars)
        }
    }

    private fun reif(aux: Int, v: Int, op: LinearOp, bound: Int) = Linear.reified(
        activatorLit = Lit.make(aux, true),
        coeffs = intArrayOf(1),
        vars = intArrayOf(v),
        op = op,
        bound = bound,
    )

    private fun problemOf(
        numBool: Int,
        domains: Array<IntDomain>,
        factors: List<Factor>,
        openHi: BooleanArray? = null,
    ) = Problem(numBool, domains.size, domains, factors.toTypedArray(), openIntHi = openHi)

    private fun constantShifted(openConstants: Boolean) = problemOf(
        numBool = 2,
        domains = arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(1, 1), IntDomain(1, 1)),
        factors = listOf(
            Linear.reified(Lit.make(0, true), intArrayOf(1, -1), intArrayOf(0, 2), LinearOp.LE, 0),
            Linear.reified(Lit.make(1, true), intArrayOf(1, -1), intArrayOf(1, 3), LinearOp.LE, 0),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
        ),
        openHi = booleanArrayOf(false, false, openConstants, openConstants),
    )

    @Test
    fun `source folding should fold comparisons over open columns`() {
        val problem = problemOf(
            numBool = 2,
            domains = arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            factors = listOf(
                reif(0, 0, LinearOp.LE, 1),
                reif(1, 1, LinearOp.GE, 2),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            ),
            openHi = booleanArrayOf(true, true),
        )

        val outcome = foldSource(problem)

        assertTrue(outcome.changed)
        val folded = assertIs<ComparisonClause>(outcome.problem.factors.single())
        assertContentEquals(intArrayOf(0, 1), folded.vars)
        assertContentEquals(arrayOf(LinearOp.LE, LinearOp.LE), folded.ops)
        assertContentEquals(longArrayOf(1, 1), folded.consts)
    }

    @Test
    fun `source folding should keep a term over an open column out of the bound`() {
        assertFalse(foldSource(constantShifted(openConstants = true)).changed)
    }

    @Test
    fun `an indicator the objective weighs should keep its reified definition`() {
        val problem = constantShifted(openConstants = false)

        assertFalse(foldSource(problem, objectiveBoolVars = setOf(1)).changed)
    }

    private fun intSolutions(problem: Problem): HashSet<List<Long>> = BacktrackSolver(problem.bake())
        .enumerate(BacktrackParams(randomSeed = 1L)).take(10_000).map { it.ints.toList() }.toHashSet()

    @Test
    fun `a negated indicator should fold as the complement comparison`() {
        val domains = arrayOf(IntDomain(0, 3), IntDomain(0, 3))
        val problem = problemOf(
            numBool = 2,
            domains = domains,
            factors = listOf(
                reif(0, 0, LinearOp.LE, 1),
                reif(1, 1, LinearOp.LE, 1),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            ),
        )
        val baked = problem.bake()
        val res = Presolver.run(baked, PresolveConfig.parse("off,+comparison-clause").withEffort(maxRounds = 1))
        assertTrue(res.problem.factors.single() is ComparisonClause)
        val brute = HashSet<List<Long>>()
        for (a in 0..3) for (b in 0..3) if (a >= 2 || b <= 1) brute.add(listOf(a.toLong(), b.toLong()))
        assertEquals(brute, intSolutions(res.problem))
    }

    @Test
    fun `an indicator shared by another factor should not fold`() {
        val domains = arrayOf(IntDomain(0, 3), IntDomain(0, 3))
        val problem = problemOf(
            numBool = 2,
            domains = domains,
            factors = listOf(
                reif(0, 0, LinearOp.LE, 1),
                reif(1, 1, LinearOp.LE, 1),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, true))),
            ),
        )
        assertFalse(foldFinite(problem.bake()).changed)
    }

    @Test
    fun `an indicator shared by an arithmetic only factor should not fold`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 3) },
            Linear.reified(
                Lit.make(0, true), intArrayOf(0), doubleArrayOf(0.5), intArrayOf(), doubleArrayOf(),
                LinearOp.LE, 1.0,
            ),
            reif(0, 0, LinearOp.LE, 1),
            reif(1, 1, LinearOp.LE, 1),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            numBoolVars = 2,
        )

        assertFalse(foldFinite(problem.bake()).changed)
    }

    @Test
    fun `sole use implied comparisons with matching polarity should fold and reconstruct soundly`() {
        for (positive in listOf(true, false)) {
            val model = impliedPair(implying = positive, claused = positive)

            val outcome = foldFinite(model.bake())
            assertTrue(outcome.changed)
            assertEquals(1, outcome.problem.factors.size)
            assertIs<ComparisonClause>(outcome.problem.factors.single())
            val lift = assertNotNull(outcome.reconstruct)
            val solved = BacktrackSolver(outcome.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
            assertTrue(solved.isNotEmpty())
            for (sample in solved) {
                val restored = lift(sample)
                val b0Active = restored.bools[0] == positive
                val b1Active = restored.bools[1]
                assertTrue(b0Active || b1Active)
                assertTrue(!b0Active || restored.ints[0] <= 1L)
                assertTrue(!b1Active || restored.ints[1] == 2L)
            }
        }
    }

    @Test
    fun `an indicator that only implies its comparison should stay when every solution must remain reachable`() {
        val model = impliedPair(implying = true, claused = true)
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(model.bake(), foldSingleVar = false))

        val result = ComparisonClauseFold.foldOnMatrix(
            matrix, matrix.newCursor(), objectiveBoolVars = emptySet(), foldImplied = false,
        )

        assertFalse(result.changed)
    }

    @Test
    fun `sole use implied comparison with opposite clause polarity should not fold`() {
        val model = impliedPair(implying = true, claused = false)

        assertFalse(foldFinite(model.bake()).changed)
    }

    @Test
    fun `incremental fold detects an indicator dropping to degree two after a tombstone`() {
        val extra = Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true)))
        val model = problemOf(
            3,
            Array(2) { IntDomain(0, 3) },
            listOf(
                reif(0, 0, LinearOp.GE, 1),
                reif(1, 1, LinearOp.LE, 1),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                extra,
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(model, foldSingleVar = false))
        val cursor = matrix.newCursor()

        assertFalse(ComparisonClauseFold.foldOnMatrix(matrix, cursor).changed)

        matrix.tombstone(3)
        val second = ComparisonClauseFold.foldOnMatrix(matrix, cursor)

        assertTrue(second.changed)
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertTrue(reduced.factors.any { it is ComparisonClause })
    }

    @Test
    fun `tombstoning an unrelated slot does not rescan the entire matrix`() {
        val fillers = List(128) { i ->
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10 + i)
        }
        val model = problemOf(
            2,
            Array(2) { IntDomain(0, 10) },
            fillers + listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(model, foldSingleVar = false))
        val cursor = matrix.newCursor()
        assertFalse(ComparisonClauseFold.foldOnMatrix(matrix, cursor).changed)

        matrix.tombstone(0)
        val budget = PresolveBudget(64L)
        val res = ComparisonClauseFold.foldOnMatrix(matrix, cursor, control = budget.orSpent(ExecutionControl.Never))

        assertFalse(res.changed)
        assertFalse(res.interrupted)
    }

    @Test
    fun `a pinned reified indicator should not fold and must keep its fixed constraint`() {
        for (pinned in listOf(true, false)) {
            val model = problemOf(
                2,
                Array(2) { IntDomain(0, 3) },
                listOf(
                    reif(0, 0, LinearOp.GE, 2),
                    reif(1, 1, LinearOp.GE, 2),
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                ),
            )
            val matrix = assertNotNull(PresolveMatrixCodec.load(model, foldSingleVar = false))
            matrix.pinBool(0, pinned)

            val res = ComparisonClauseFold.foldOnMatrix(matrix, matrix.newCursor())
            val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))

            assertFalse(res.changed, "pinned=$pinned")
            val solutions = intSolutions(reduced)
            assertTrue(solutions.isNotEmpty(), "pinned=$pinned")
            if (pinned) {
                assertEquals(2L, solutions.minOf { it[0] })
            } else {
                assertTrue(solutions.all { it[0] <= 1L && it[1] >= 2L })
            }
        }
    }

    @Test
    fun `a pinned implied indicator should not fold and must keep its fixed constraint`() {
        val model = impliedPair(implying = true, claused = true)
        val matrix = assertNotNull(PresolveMatrixCodec.load(model, foldSingleVar = false))
        matrix.pinBool(0, true)

        val res = ComparisonClauseFold.foldOnMatrix(matrix, matrix.newCursor())
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))

        assertFalse(res.changed)
        val solutions = intSolutions(reduced)
        assertTrue(solutions.isNotEmpty())
        assertTrue(solutions.all { it[0] <= 1L })
    }

    @Test
    fun `interrupted strengthen followed by comparison clause folding should preserve fixed indicator optimum`() {
        val fillers = List(30) {
            Linear(IntArray(10) { 1 }, IntArray(10) { it + 2 }, LinearOp.LE, 25)
        }
        val model = problemOf(
            numBool = 2,
            domains = Array(12) { IntDomain(0, 3) },
            factors = listOf(PseudoBoolean(longArrayOf(1L), intArrayOf(Lit.make(0, true)), PbOp.GE, 1L)) +
                fillers +
                listOf(
                    reif(0, 0, LinearOp.GE, 2),
                    reif(1, 1, LinearOp.GE, 2),
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                ),
        )
        val objective = LinearObjective(intCoefficients = LongArray(12) { if (it == 0) 1L else 0L })
        val config = PresolveConfig.parse("off,+strengthen,+comparison-clause").withEffort(maxRounds = 1)
        val context = PresolveContext.of(objective).withPresolveBudget(PresolveBudget(2_800L))

        val presolved = Presolver.runSource(model, config, context)
        val result = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(presolved.problem.bake()).minimize(objective, BacktrackParams(randomSeed = 0L)),
        )
        val restored = presolved.rebuild.asSampleLift()?.invoke(result.sample) ?: result.sample

        assertEquals(2L, restored.ints[0])
        assertTrue(restored.bools[0])
    }
}

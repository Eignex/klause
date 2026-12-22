package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class MatrixSessionTest {

    @Test
    fun `zero presolve passes override source or finite hooks`() {
        for (pass in PresolvePass.entries) {
            assertEquals(PresolvePass::class, pass::class, pass.id)
        }
    }

    @Test
    fun `productive multi round finite presolve bakes once after rounds`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 5,
            intDomains = arrayOf(
                IntDomain(0, 1),
                IntDomain(0, 10),
                IntDomain(0, 10),
                IntDomain(0, 10),
                IntDomain(0, 10),
            ),
            factors = listOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.EQ, 2),
                Linear(intArrayOf(1, 1), intArrayOf(1, 3), LinearOp.LE, 9),
                Linear(intArrayOf(1, 1), intArrayOf(1, 4), LinearOp.LE, 9),
                Linear(intArrayOf(2, 2), intArrayOf(2, 3), LinearOp.LE, 15),
            ),
        )
        val baked = problem.bake()
        val budget = PresolveBudget(Long.MAX_VALUE)
        val ctx = PresolveContext(presolveBudget = budget)
        val config = PresolveConfig.parse("default")

        val presolved = Presolver.runInternal(
            baked,
            config,
            ctx,
            budget.orSpent(ExecutionControl.Never),
            runBinarySubstitution = true,
        )

        assertFalse(presolved.infeasible)
        assertTrue(presolved.passesFired.size >= 2, "expected multiple productive passes: ${presolved.passesFired}")
        assertEquals(
            1,
            budget.preparationStages.count { it.stage == PresolvePreparationStage.FINITE_MATERIALIZATION },
        )
        assertTrue(
            budget.invocations.all { it.nativeWork == 0L },
            "default non-probing rounds should perform zero intermediate propagator bakes",
        )
        assertEquals(
            budget.spent(),
            budget.invocations.sumOf { it.work } + budget.preparationStages.sumOf { it.work },
        )
        val reducedPoint = Sample(
            bools = BooleanArray(presolved.problem.numBoolVars) { true },
            ints = LongArray(presolved.problem.numIntVars) { v -> presolved.problem.rootIntDomain(v).min },
        )
        val lifted = presolved.reconstruct(reducedPoint)
        assertEquals(lifted.ints[1] - lifted.ints[2], 2L)
        assertTrue(lifted.ints[1] + lifted.ints[3] <= 9L)
        assertTrue(lifted.ints[1] + lifted.ints[4] <= 9L)
    }

    @Test
    fun `standard presolve leaves zero surviving unconditional single variable linear rows`() {
        val exactSource = Problem(
            numBoolVars = 2,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10)),
            factors = listOf(
                PseudoBoolean(longArrayOf(2L), intArrayOf(Lit.make(0, true)), PbOp.GE, 2L),
                Linear(intArrayOf(2), intArrayOf(0), LinearOp.LE, 9),
                Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 12),
                Linear.realInterval(
                    intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(2.0), lower = 1.0, upper = 5.0,
                ),
                Linear.realInterval(
                    intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0),
                    lower = null, upper = 10.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(20.0, 20.0),
            semantics = SourceSemantics(
                format = SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(),
            ).resolve(),
        )

        val srcPresolved = Presolver.runSource(exactSource, PresolveConfig(PresolveEmphasis.DEFAULT))

        assertFalse(srcPresolved.infeasible)
        assertEquals(0, countUnconditionalSingleVarLinearRows(srcPresolved.problem))
        assertEquals(4L, srcPresolved.problem.intBounds.upper(0))
        assertEquals(0.5, srcPresolved.problem.realLower[0])
        assertEquals(2.5, srcPresolved.problem.realUpper[0])

        val finiteSource = Problem(
            numBoolVars = 2,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10)),
            factors = listOf(
                PseudoBoolean(longArrayOf(2L), intArrayOf(Lit.make(0, true)), PbOp.GE, 2L),
                Linear(intArrayOf(2), intArrayOf(0), LinearOp.LE, 9),
                Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 12),
            ),
        )
        val finitePresolved = Presolver.run(finiteSource.bake(), PresolveConfig(PresolveEmphasis.DEFAULT))

        assertFalse(finitePresolved.infeasible)
        assertEquals(0, countUnconditionalSingleVarLinearRows(finitePresolved.problem))
        assertEquals(4L, finitePresolved.problem.rootIntDomain(0).max)
    }

    @Test
    fun `numerical tolerance retains single variable real rows without exact fallback`() {
        val tolSource = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Linear.realInterval(
                    intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(2.0), lower = 1.0, upper = 5.0,
                ),
                Linear.realInterval(
                    intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0),
                    lower = null, upper = 10.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(20.0, 20.0),
            semantics = SourceSemantics(
                format = SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(
                    absolute = SemanticRational.of(BIG_ONE, bigIntOf(1_000_000L)),
                ),
            ).resolve(),
        )

        val presolved = Presolver.runSource(tolSource, PresolveConfig(PresolveEmphasis.DEFAULT))

        assertFalse(presolved.infeasible)
        assertTrue(countUnconditionalSingleVarLinearRows(presolved.problem) >= 1)
    }

    @Test
    fun `xor units non pivot columns charge scan work without allowance overspend`() {
        val cols = 64
        val factors = buildList {
            for (r in 0 until 8) {
                val lits = IntArray(4) { k -> Lit.make((r * 7 + k) % cols, true) }
                add(Xor(lits, r and 1))
            }
            add(Clause(intArrayOf(Lit.make(0, true))))
            add(Clause(intArrayOf(Lit.make(1, false))))
        }
        val problem = Problem(cols, 0, emptyArray(), factors)
        val fullBudget = PresolveBudget(Long.MAX_VALUE)
        val fullMatrix = PresolveMatrixCodec.load(problem, control = fullBudget.orSpent(ExecutionControl.Never))!!
        XorUnits.deriveOnMatrix(fullMatrix, fullMatrix.newCursor(), fullBudget.orSpent(ExecutionControl.Never))

        for (fraction in listOf(1L, 4L, 16L, 64L)) {
            val allowance = (fullBudget.spent() / fraction).coerceAtLeast(1L)
            val budget = PresolveBudget(allowance)
            val token = budget.orSpent(ExecutionControl.Never)
            val matrix = PresolveMatrixCodec.load(problem, control = token)
            if (matrix != null) {
                XorUnits.deriveOnMatrix(matrix, matrix.newCursor(), token)
            }
            assertTrue(
                budget.spent() <= allowance + (allowance / 100L) + 64L,
                "spent=${budget.spent()} exceeded allowance=$allowance",
            )
        }
    }

    @Test
    fun `finite presolve skips untouched root deduction unit clauses and enforces folded bool pins`() {
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                PseudoBoolean(longArrayOf(2L), intArrayOf(Lit.make(2, true)), PbOp.GE, 2L),
                Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.LE, 15),
            ),
        )
        val baked = problem.bake()
        val presolved = Presolver.run(baked, PresolveConfig.parse("off,+strengthen"))

        assertFalse(presolved.infeasible)
        val unitClauses = presolved.problem.factors.filterIsInstance<Clause>().filter { it.literals.size == 1 }
        // b1 is an untouched root deduction implied by surviving clauses, so no unit clause is fabricated;
        // b2's 1-var PseudoBoolean row was folded and tombstoned, so its unit clause is emitted and enforced.
        assertEquals(
            setOf(Lit.make(0, true), Lit.make(2, true)),
            unitClauses.map { it.literals[0] }.toSet(),
        )
        val solved = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(presolved.problem)
                .minimize(LinearObjective(boolWeights = longArrayOf(0L, 1L, 1L)), BacktrackParams(randomSeed = 0L)),
        )
        assertTrue(solved.sample.boolValue(1))
        assertTrue(solved.sample.boolValue(2))
    }

    @Test
    fun `finite presolve preserves consumed initial bool pin after multi var row fold`() {
        val baked = BakedProblem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                PseudoBoolean(longArrayOf(1L, 1L), intArrayOf(Lit.make(0, true), Lit.make(1, true)), PbOp.GE, 1L),
                PseudoBoolean(longArrayOf(1L, 1L), intArrayOf(Lit.make(0, true), Lit.make(1, false)), PbOp.GE, 1L),
            ),
            seedDeductions = PropagationResult.Implied(
                intArrayOf(0), booleanArrayOf(true), intArrayOf(), longArrayOf(),
            ),
        )
        val presolved = Presolver.run(baked, PresolveConfig.parse("off,+strengthen"))

        assertFalse(presolved.infeasible)
        val solved = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(presolved.problem)
                .minimize(LinearObjective(boolWeights = longArrayOf(1L, 0L)), BacktrackParams(randomSeed = 0L)),
        )
        assertTrue(solved.sample.boolValue(0))
    }

    @Test
    fun `source bve does not resurrect eliminated initial unit clause`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            ),
        )
        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+bve"))

        assertFalse(presolved.infeasible)
        assertFalse(
            presolved.problem.factors.filterIsInstance<Clause>().any { c ->
                c.literals.size == 1 && Lit.variable(c.literals[0]) == 0
            },
            "eliminated initial unit clause for b0 should not be resurrected",
        )
    }

    @Test
    fun `matrix row sweep cascades unit propagation across matrix row clause and matrix row`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 10)),
            factors = listOf(
                PseudoBoolean(longArrayOf(2L), intArrayOf(Lit.make(0, true)), PbOp.GE, 2L),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 4),
            ),
        )
        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+strengthen"))

        assertFalse(presolved.infeasible)
        assertEquals(4L, presolved.problem.intBounds.upper(0))
    }

    private fun countUnconditionalSingleVarLinearRows(problem: Problem): Int {
        var count = 0
        for (factor in problem.factors) {
            if (factor is Clause) continue
            val rows = (factor.linearForm as? LinearForm.Conjunction)?.rows ?: continue
            if (rows.isNotEmpty() && rows.all { it.activator == LinearRow.ALWAYS && it.size <= 1 }) count++
        }
        return count
    }
}

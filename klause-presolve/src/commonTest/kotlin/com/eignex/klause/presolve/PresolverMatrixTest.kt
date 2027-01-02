package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PresolverMatrixTest {

    private val realRows = listOf(
        Linear.realInterval(
            intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(2.0), lower = 1.0, upper = 5.0,
        ),
        Linear.realInterval(
            intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0),
            lower = null, upper = 10.0,
        ),
    )

    @Test
    fun `numerical tolerance retains single variable real rows without exact fallback`() {
        val tolSource = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = realRows,
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(20.0, 20.0),
            semantics = tolerantSemantics(SourceFormat.MPS, absolute = 1_000_000L),
        )

        val presolved = Presolver.runSource(tolSource, PresolveConfig(PresolveEmphasis.DEFAULT))

        assertFalse(presolved.infeasible)
        assertTrue(countUnconditionalSingleVarLinearRows(presolved.problem) >= 1)
    }

    @Test
    fun `buildLocalProbeProblem skips unbudgeted rebuild when estimated construction exceeds half the pass slice`() {
        val clauses = List(60) { i ->
            Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 60, false), Lit.make((i + 2) % 60, true)))
        }
        val problem = Problem(60, 0, emptyArray(), clauses)
        val baked = problem.bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(baked))
        matrix.pinBool(0, true)
        val tightBudget = PresolveBudget(Long.MAX_VALUE)
        val tightSlice = tightBudget.passSlice(1_000L, ExecutionControl.Never)

        val res = ImplicationGraph.reduceOnMatrix(
            matrix, matrix.newCursor(), isFinite = true, finiteProblem = baked, control = tightSlice,
        )

        assertTrue(res.interrupted)
        // Fallback binary scan stops within one poll stride rather than paying the ~16k unbudgeted RootBaker.rebuild.
        assertTrue(tightBudget.spent() < 3_000L, "spent=${tightBudget.spent()} should skip unbudgeted rebuild")
    }

    @Test
    fun `finite presolve skips untouched root deduction unit clauses and enforces folded bool pins`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            PseudoBoolean(longArrayOf(2L), intArrayOf(Lit.make(2, true)), PbOp.GE, 2L),
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.LE, 15),
            numBoolVars = 3,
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
            factors = arrayOf(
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
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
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

    private val wideClauseLinearModel = Problem(
        160, 1, arrayOf(IntDomain(0, 10)),
        List(80) { i ->
            Clause(intArrayOf(Lit.make(i * 2, true), Lit.make(i * 2 + 1, false), Lit.make((i * 2 + 2) % 160, true)))
        } + Linear(intArrayOf(2), intArrayOf(0), LinearOp.LE, 3),
    )

    @Test
    fun `matrix load should complete when pass work limit is smaller than load cost`() {
        val config = PresolveConfig.parse("off,+strengthen")
            .withTuning(PresolveTuning.DEFAULT.copy(fastPassWorkLimit = 100L))
        val loaded = Presolver.runSource(
            wideClauseLinearModel, config, PresolveContext.EMPTY.withPresolveBudget(PresolveBudget(Long.MAX_VALUE)),
        )
        assertTrue(PresolvePass.STRENGTHEN_COEFFICIENTS in loaded.passesFired)
        assertEquals(1L, loaded.problem.finiteIntDomain(0).max)
    }

    @Test
    fun `matrix load should not retry after an aborted load`() {
        val budget = PresolveBudget(Long.MAX_VALUE)
        var abortedOnce = false
        val onceStop = ExecutionControl {
            val fire = !abortedOnce && budget.spent() > 0L
            if (fire) abortedOnce = true
            fire
        }
        val aborted = Presolver.runSource(
            wideClauseLinearModel, PresolveConfig.parse("off,+subsume,+strengthen"),
            PresolveContext.EMPTY.withPresolveBudget(budget), onceStop,
        )
        assertTrue(abortedOnce)
        assertTrue(aborted.passesFired.isEmpty())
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

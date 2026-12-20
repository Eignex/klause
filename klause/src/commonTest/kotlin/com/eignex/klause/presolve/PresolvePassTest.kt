package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class PresolvePassTest {
    private fun applyFiniteMatrix(
        pass: PresolvePass,
        problem: BakedProblem,
        context: PresolveContext = PresolveContext.EMPTY,
    ): Pair<MatrixPassResult, PresolveMatrix?> {
        val control = context.cancellation
        if (control()) return MatrixPassResult(changed = false, infeasible = false, interrupted = true) to null
        val matrix = PresolveMatrixCodec.loadFinite(
            problem, objective = context.linearObjective, control = control, foldSingleVar = false,
        ) ?: return MatrixPassResult(changed = false, infeasible = false, interrupted = true) to null
        val state = MatrixPassState(isFinite = true, passes = listOf(pass), finiteBase = problem)
        return pass.applyMatrix(matrix, state, context, control) to matrix
    }

    private fun applySourceMatrix(
        pass: PresolvePass,
        problem: Problem,
        context: PresolveContext = PresolveContext.EMPTY,
    ): Pair<MatrixPassResult, PresolveMatrix?> {
        val control = context.cancellation
        if (control()) return MatrixPassResult(changed = false, infeasible = false, interrupted = true) to null
        val matrix = PresolveMatrixCodec.load(
            problem, objective = context.linearObjective, control = control, foldSingleVar = false,
        ) ?: return MatrixPassResult(changed = false, infeasible = false, interrupted = true) to null
        val state = MatrixPassState(isFinite = false, passes = listOf(pass))
        return pass.applyMatrix(matrix, state, context, control) to matrix
    }

    @Test
    fun `SAT passes should retain typed reconstruction under the same source and finite currency`() {
        val source = Problem(
            2, 0, emptyArray(),
            listOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(1, 3))),
        )
        val finite = source.bake()
        for (pass in listOf(PresolvePass.ELIMINATE_BOOL_VARS, PresolvePass.ELIMINATE_BLOCKED_CLAUSES)) {
            val sourceBudget = PresolveBudget(10_000L)
            val finiteBudget = PresolveBudget(10_000L)

            val (sourceRes, sourceMatrix) = applySourceMatrix(
                pass, source, PresolveContext(cancellation = sourceBudget.orSpent(ExecutionControl.Never)),
            )
            val (finiteRes, finiteMatrix) = applyFiniteMatrix(
                pass, finite, PresolveContext(cancellation = finiteBudget.orSpent(ExecutionControl.Never)),
            )

            assertTrue(sourceRes.changed)
            val sourceRebuild = checkNotNull(sourceMatrix).composedRebuilds()
            assertFalse(sourceRebuild.isEmpty)
            assertTrue(finiteRes.changed)
            val finiteRebuild = checkNotNull(finiteMatrix).composedRebuilds()
            assertFalse(finiteRebuild.isEmpty)
            assertEquals(sourceBudget.spent(), finiteBudget.spent())
            assertTrue(sourceBudget.spent() in 1L..999L)
            for (mask in 0 until 4) {
                val point = BooleanArray(2) { mask and (1 shl it) != 0 }
                for (rebuild in listOf(sourceRebuild, finiteRebuild)) {
                    val lifted = point.copyOf()
                    rebuild.rebuildInto(lifted)
                    assertTrue(source.factors.filterIsInstance<Clause>().all { clause ->
                        clause.literals.any { Lit.evaluate(it, lifted[Lit.variable(it)]) }
                    })
                }
            }
        }
    }

    @Test
    fun `scheduled source probing should close an open integer side`() {
        val problem = Problem(
            0, 1, arrayOf(IntDomain(0, 10)),
            listOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7)),
            openIntHi = booleanArrayOf(true),
        )
        val budget = PresolveBudget(Long.MAX_VALUE)

        val prepared = Presolver.runSource(problem, PresolveConfig.parse("off,+probe-open"),
            PresolveContext(presolveBudget = budget), budget.orSpent(ExecutionControl.Never))

        assertEquals(listOf(PresolvePass.PROBE_OPEN_RANGES), prepared.passesFired)
        assertEquals(7L, prepared.problem.intBounds.upper(0))
        assertEquals(PresolveInvocationOutcome.CHANGED, budget.invocations.single().outcome)
    }

    @Test
    fun `source probing should derive Boolean units beside real rows with no open integer`() {
        for (integers in 0..1) {
            val problem = Problem(
                2, integers, Array(integers) { IntDomain(0, 2) },
                listOf(
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
                    Linear(
                        intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                        realVars = intArrayOf(0), realCoeffs = doubleArrayOf(1.0),
                        op = LinearOp.GE, bound = 0.0,
                    ),
                ),
                numRealVars = 1,
                realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
                realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            )

            val prepared = Presolver.runSource(problem, PresolveConfig.parse("off,+probe-open"))

            assertEquals(listOf(PresolvePass.PROBE_OPEN_RANGES), prepared.passesFired)
            assertTrue(prepared.problem.factors.filterIsInstance<Clause>().any {
                it.literals.contentEquals(intArrayOf(Lit.make(0, true)))
            })
        }
    }

    @Test
    fun `source symmetry should order Booleans beside real rows with no open integer`() {
        for (integers in 0..1) {
            val problem = Problem(
                2, integers, Array(integers) { IntDomain(0, 2) },
                listOf(
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                    Linear(
                        intVars = intArrayOf(), intCoeffs = doubleArrayOf(),
                        realVars = intArrayOf(0), realCoeffs = doubleArrayOf(1.0),
                        op = LinearOp.GE, bound = 0.0,
                    ),
                ),
                numRealVars = 1,
                realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
                realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            )

            val prepared = Presolver.runSource(problem, PresolveConfig.parse("off,+symmetry"))

            assertEquals(listOf(PresolvePass.BREAK_SYMMETRIES), prepared.passesFired)
            assertTrue(prepared.problem.factors.filterIsInstance<Clause>().any {
                it.literals.contentEquals(intArrayOf(Lit.make(0, false), Lit.make(1, true)))
            })

            val sensitive = Presolver.runSource(
                problem, PresolveConfig.parse("off,+symmetry"), PresolveContext(solutionSetSensitive = true),
            )
            assertTrue(sensitive.passesFired.isEmpty())
        }
    }
}

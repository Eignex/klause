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
    fun `finite passes should poll the supplied cancellation before making reductions`() {
        val probing = Problem(
            2, 0, emptyArray(),
            listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            ),
        ).bake()
        val implications = Problem(
            2, 0, emptyArray(),
            listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            ),
        ).bake()
        for ((pass, problem) in listOf(
            PresolvePass.PROBE to probing,
            PresolvePass.IMPLICATION_GRAPH to implications,
        )) {
            assertTrue(applyFiniteMatrix(pass, problem).first.changed, pass.id)
            var polls = 0
            val context = PresolveContext(cancellation = ExecutionControl {
                polls++
                true
            })

            val (result, _) = applyFiniteMatrix(pass, problem, context)

            assertFalse(result.changed, pass.id)
            assertTrue(polls > 0, pass.id)
        }
    }

    @Test
    fun `finite probing passes should bill native construction and propagation to the supplied budget`() {
        val problem = Problem(
            2, 0, emptyArray(),
            listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            ),
        ).bake()

        for (pass in listOf(PresolvePass.PROBE, PresolvePass.IMPLICATION_GRAPH)) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val context = PresolveContext(cancellation = budget.orSpent(ExecutionControl.Never))

            applyFiniteMatrix(pass, problem, context)

            assertTrue(budget.rootConstructionEntries > 0, pass.id)
            assertTrue(budget.rootPropagationWork > 0, pass.id)
            assertTrue(budget.spent() >= 53 * (budget.rootConstructionEntries + budget.rootPropagationWork), pass.id)
        }
    }

    @Test
    fun `native work exhaustion should stop finite probing before the next candidate`() {
        val problem = Problem(
            3, 0, emptyArray(),
            listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)))),
        ).bake()

        for (pass in listOf(PresolvePass.PROBE, PresolvePass.IMPLICATION_GRAPH)) {
            val limited = PresolveBudget(1)
            val unlimited = PresolveBudget(Long.MAX_VALUE)

            applyFiniteMatrix(pass, problem, PresolveContext(cancellation = limited.orSpent(ExecutionControl.Never)))
            applyFiniteMatrix(pass, problem, PresolveContext(cancellation = unlimited.orSpent(ExecutionControl.Never)))

            assertTrue(limited.remaining() == 0L, pass.id)
            assertEquals(0L, limited.rootConstructionEntries, pass.id)
            assertTrue(limited.spent() in 1L..10L, pass.id)
            assertTrue(limited.rootConstructionEntries < unlimited.rootConstructionEntries, pass.id)
        }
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

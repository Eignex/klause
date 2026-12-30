package com.eignex.klause.factor.arithmetic

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class PowerTest {
    @Test
    fun `signed endpoint powers should distinguish overflow from exact minimum`() {
        for ((base, exponent, expected) in listOf(
            Triple(0L, 0, 1L),
            Triple(Long.MIN_VALUE, 1, Long.MIN_VALUE),
            Triple(-2L, 63, Long.MIN_VALUE),
            Triple(-1L, Int.MAX_VALUE, -1L),
            Triple(1L, Int.MAX_VALUE, 1L),
            Triple(-3L, 3, -27L),
        )) {
            assertEquals(expected, integerPowerOrNull(base, exponent))
        }
        for ((base, exponent) in listOf(2L to 63, Long.MIN_VALUE to 2, Long.MAX_VALUE to 2)) {
            assertNull(integerPowerOrNull(base, exponent))
        }
    }

    @Test
    fun `integer remapping should preserve an aliased power relation`() {
        val mapped = Power(1, 3, 2).remap(VarRemap(intArrayOf(), intArrayOf(9, 4, 4)))

        assertEquals(Power(4, 3, 4).structuralKey(), mapped.structuralKey())
        assertEquals(listOf(4), mapped.intVars.toList())
    }

    @Test
    fun `real coordinates should have distinct structural identity`() {
        val real = Power(Power.Coordinate.Real(SourceRealId(0)), 2, Power.Coordinate.Real(SourceRealId(1)))

        assertNotEquals(Power(0, 2, 1).structuralKey(), real.structuralKey())
        assertEquals(listOf(0, 1), real.variables.reals.toList())
    }

    @Test
    fun `even inverse filtering should preserve both roots and domain holes`() {
        val problem = intProblem(Power(0, 2, 1), IntDomain(-5, 5).excludeValue(-2), IntDomain(4, 4))
        val session = PropagationSession(problem)

        assertIs<PropagationResult.Implied>(session.seed(Assumptions.None))

        assertEquals(IntDomain(2, 2), session.intDomain(0))
    }

    @Test
    fun `nonpowers should be rejected without enumerating a wide operand domain`() {
        val problem = intProblem(Power(0, 2, 1), IntDomain(Long.MIN_VALUE, Long.MAX_VALUE), IntDomain(5, 5))

        val result = PropagationSession(problem).seed(Assumptions.None)

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `power aliases should retain exactly the integer fixed points`() {
        for ((exponent, expected) in listOf(
            0 to setOf(1L),
            1 to (-2L..2L).toSet(),
            2 to setOf(0L, 1L),
            3 to setOf(-1L, 0L, 1L),
        )) {
            val problem = Problem(0, 1, arrayOf(IntDomain(-2, 2)), arrayOf<Factor>(Power(0, exponent, 0)))

            val values = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L, maxDecisions = 50))
                .map { it.intValue(0) }.toSet()

            assertEquals(expected, values, "exponent $exponent")
        }
    }

    @Test
    fun `retracted inverse bounds should admit the opposite sign sibling`() {
        val problem = Problem(0, 2, arrayOf(IntDomain(-3, 3), IntDomain(0, 9)), arrayOf<Factor>(Power(0, 2, 1)))
        val session = PropagationSession(problem)
        session.seed(Assumptions.None)
        session.pinInt(1, 4)
        session.pinIntAtLeast(0, 0)
        assertEquals(IntDomain(2, 2), session.intDomain(0))

        session.popLast()
        val result = session.pinInt(0, -2)

        assertIs<PropagationResult.Implied>(result)
        assertEquals(IntDomain(-2, -2), session.intDomain(0))
    }

    @Test
    fun `overflowing powers should not satisfy a saturated endpoint`() {
        val problem = intProblem(
            Power(0, 2, 1),
            IntDomain(3037000500L, 3037000500L),
            IntDomain(Long.MAX_VALUE, Long.MAX_VALUE),
        )

        val result = BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L, maxDecisions = 0))

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `power result bound explanations should include holes crossed while tightening the base`() {
        val cases = listOf<Triple<String, Problem, (PropagationState) -> Boolean>>(
            Triple(
                "even lower crossing hole",
                intProblem(Power(0, 2, 1), IntDomain(0, 10), IntDomain(0, 100)),
                { it.excludeIntValue(0, 3L) && it.tightenIntMin(1, 9L) },
            ),
            Triple(
                "even upper crossing hole",
                intProblem(Power(0, 2, 1), IntDomain(0, 10), IntDomain(0, 100)),
                { it.excludeIntValue(0, 4L) && it.tightenIntMax(1, 16L) },
            ),
            Triple(
                "even symmetric upper crossing both holes",
                intProblem(Power(0, 2, 1), IntDomain(-5, 5), IntDomain(0, 25)),
                { it.excludeIntValue(0, -3L) && it.excludeIntValue(0, 3L) && it.tightenIntMax(1, 9L) },
            ),
            Triple(
                "odd lower crossing hole",
                intProblem(Power(0, 3, 1), IntDomain(-5, 5), IntDomain(-125, 125)),
                { it.excludeIntValue(0, -2L) && it.tightenIntMin(1, -8L) },
            ),
            Triple(
                "odd upper crossing hole",
                intProblem(Power(0, 3, 1), IntDomain(-5, 5), IntDomain(-125, 125)),
                { it.excludeIntValue(0, 2L) && it.tightenIntMax(1, 8L) },
            ),
        )
        for ((label, problem, narrow) in cases) {
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, label, narrow = narrow)
            assertEquals(Outcome.DEDUCTION, outcome, label)
        }
    }

    @Test
    fun `power value exclusions at a narrowed edge should keep valid explanations`() {
        val cases = listOf<Triple<String, Problem, (PropagationState) -> Boolean>>(
            Triple(
                "aliased base edge exclusion",
                Problem(0, 1, arrayOf(IntDomain(0, 4)), arrayOf<Factor>(Power(0, 2, 0))),
                { it.tightenIntMin(0, 1L) },
            ),
            Triple(
                "base edge exclusion from result hole",
                intProblem(Power(0, 2, 1), IntDomain(0, 5), IntDomain(0, 25)),
                { it.excludeIntValue(1, 9L) && it.tightenIntMin(0, 3L) },
            ),
            Triple(
                "result exclusion from base holes",
                intProblem(Power(0, 2, 1), IntDomain(-4, 4), IntDomain(0, 16)),
                { it.excludeIntValue(0, -2L) && it.excludeIntValue(0, 2L) },
            ),
        )
        for ((label, problem, narrow) in cases) {
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, label, narrow = narrow)
            assertEquals(Outcome.DEDUCTION, outcome, label)
        }
    }

    @Test
    fun `power optimization under fixed search should not lose the optimum past a skipped base hole`() {
        val model = parseFlatZinc(
            """
            var bool: b :: output_var;
            var bool: c :: output_var;
            var bool: d :: output_var;
            var bool: g :: output_var;
            var 0..1000: x :: output_var;
            var 0..1000000: z :: output_var;
            var 0..1: ci :: output_var;
            constraint int_ne_imp(x,3,b);
            constraint int_le_imp(9,z,c);
            constraint int_le_imp(z,15,d);
            constraint int_pow(x,2,z);
            constraint bool_clause([d,g],[c]);
            constraint bool_clause([d],[c,g]);
            constraint bool2int(c,ci);
            solve :: seq_search([bool_search([b,c,d,g], input_order, indomain_max, complete)]) maximize ci;
            """.trimIndent(),
        )

        val ciVar = model.intVarsByName.getValue("ci")
        val objective = LinearObjective(
            intCoefficients = LongArray(model.problem.numIntVars) { if (it == ciVar) 1L else 0L },
        )
        val invocation = prepareSource(
            model.sourceAttachment(),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
            objective,
            maximize = true,
        )
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        val sample = assertNotNull(completed.bestSample)

        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        assertEquals(1L, sample.intValue(ciVar))
        assertEquals(3L, sample.intValue(model.intVarsByName.getValue("x")))
        assertEquals(9L, sample.intValue(model.intVarsByName.getValue("z")))
    }
}

package com.eignex.klause.bnb.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NumericalLinearHeuristicsTest {
    private val numericalSemantics = SourceSemantics(
        SourceFormat.FLATZINC,
        feasibilityTolerance = SourceTolerance(
            absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(1_000_000L)),
        ),
    ).resolve()

    @Test
    fun `numerical MIP heuristics find valid mixed integer witness at root via continuous completion`() {
        // Fixed-charge mixed-integer problem with open integer upper bounds (routes to numerical open linear):
        // min 4*x0 + 4*x1 + y0 + 2*y1
        // s.t. y0 + y1 == 3, y0 <= 4*x0, y1 <= 4*x1, x0, x1 >= 0 (open hi), y0, y1 >= 0.
        // Root LP puts x0 = 0.75, y0 = 3, x1 = 0, y1 = 0; rounding x0 -> 1 with continuous completion
        // yields a valid mixed-integer witness (objective = 7) at the root node (maxLeaves = 1).
        val model = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 1) },
            factors = listOf(
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
                    listOf(BigFraction.ONE, BigFraction.ONE),
                    LinearOp.EQ,
                    BigFraction.ofLong(3L),
                ),
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0), Term.ofIntVar(0)),
                    listOf(BigFraction.ONE, BigFraction.ofLong(-4L)),
                    LinearOp.LE,
                    BigFraction.ZERO,
                ),
                Linear.exact(
                    intArrayOf(Term.ofRealVar(1), Term.ofIntVar(1)),
                    listOf(BigFraction.ONE, BigFraction.ofLong(-4L)),
                    LinearOp.LE,
                    BigFraction.ZERO,
                ),
            ),
            openIntHi = booleanArrayOf(true, true),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        ).withSourceSemantics(numericalSemantics)
        val objective = LinearObjective(
            intCoefficients = longArrayOf(4L, 4L),
            realCoefficients = doubleArrayOf(1.0, 2.0),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(model),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
            ),
        )
        assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
        assertEquals(SourceArithmetic.NUMERICAL, invocation.arithmetic)

        val execution = assertLinear(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    theory = TheoryParams(maxLeaves = 1L),
                    presolveConfig = PresolveConfig.NONE,
                ),
            ),
        )

        val opt = assertIs<OpenTheoryExecution.Optimize>(execution).result
        val (incumbent, value) = when (opt) {
            is OpenTheoryOptimum.Optimal -> opt.assignment to opt.value
            is OpenTheoryOptimum.Bounded -> assertNotNull(opt.incumbent) to assertNotNull(opt.value)
            else -> error("expected a feasible incumbent, got $opt")
        }
        val sample = assertIs<OpenTheoryAssignment.Sampled>(incumbent).sample
        assertTrue(sample.approximateRealValue(0) + sample.approximateRealValue(1) >= 3.0 - 1e-5)
        assertTrue(sample.approximateRealValue(0) <= 4.0 * sample.intValue(0) + 1e-5)
        assertTrue(sample.approximateRealValue(1) <= 4.0 * sample.intValue(1) + 1e-5)
        assertEquals(7.0, value.toDouble(), 1e-4)
    }

    @Test
    fun `numerical mixed integer component splitting solves independent blocks jointly`() {
        // Two completely independent mixed-integer blocks with open integer upper bounds:
        // Block 0: min 3*x0 + y0 s.t. 2*x0 + y0 >= 3, y0 <= 2*x0, x0 >= 0, y0 >= 0 => x0=1, y0=1, obj=4.
        // Block 1: min 5*x1 + 2*y1 s.t. 2*x1 + y1 >= 3, y1 <= 2*x1, x1 >= 0, y1 >= 0 => x1=1, y1=1, obj=7.
        // Joint optimum = 11.
        val model = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 1) },
            factors = listOf(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                    listOf(BigFraction.ofLong(2L), BigFraction.ONE),
                    LinearOp.GE,
                    BigFraction.ofLong(3L),
                ),
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0), Term.ofIntVar(0)),
                    listOf(BigFraction.ONE, BigFraction.ofLong(-2L)),
                    LinearOp.LE,
                    BigFraction.ZERO,
                ),
                Linear.exact(
                    intArrayOf(Term.ofIntVar(1), Term.ofRealVar(1)),
                    listOf(BigFraction.ofLong(2L), BigFraction.ONE),
                    LinearOp.GE,
                    BigFraction.ofLong(3L),
                ),
                Linear.exact(
                    intArrayOf(Term.ofRealVar(1), Term.ofIntVar(1)),
                    listOf(BigFraction.ONE, BigFraction.ofLong(-2L)),
                    LinearOp.LE,
                    BigFraction.ZERO,
                ),
            ),
            openIntHi = booleanArrayOf(true, true),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        ).withSourceSemantics(numericalSemantics)
        val objective = LinearObjective(
            intCoefficients = longArrayOf(3L, 5L),
            realCoefficients = doubleArrayOf(1.0, 2.0),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(model),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
            ),
        )
        assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
        assertEquals(SourceArithmetic.NUMERICAL, invocation.arithmetic)

        val execution = assertLinear(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    presolveConfig = PresolveConfig.NONE,
                ),
            ),
        )

        val optimal = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(11.0, optimal.value.toDouble(), 1e-4)
        assertEquals("1", optimal.assignment.intValue(0))
        assertEquals("1", optimal.assignment.intValue(1))
        assertTrue(abs(optimal.assignment.realValue(0).toDouble() - 1.0) <= 1e-4)
        assertTrue(abs(optimal.assignment.realValue(1).toDouble() - 1.0) <= 1e-4)
    }

    @Test
    fun `numerical mixed integer splitting preserves parent row tolerance scaling across blocks`() {
        // Absolute tolerance t = 2^-20 with open integer upper bounds (routes to numerical open linear):
        // Block 0: 2*y + x <= 0, x >= 0, y >= 3*t/4 (full source row exponent -1 admits 2*y = 3*t/2 <= 2*t, x = 0;
        // unscaled alone Block 0 has exponent 0 and rejects 3*t/2 > t).
        // Block 1: 2^30*z + j <= 0, j >= 0, z >= 0 (pulls whole model outside no-scaling window).
        val tDen = 1L shl 20
        val semantics = SourceSemantics(
            SourceFormat.FLATZINC,
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(tDen)),
            ),
        ).resolve()
        val yLo = 3.0 / (4.0 * tDen.toDouble())
        val model = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 1) },
            factors = listOf(
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0), Term.ofIntVar(0)),
                    listOf(BigFraction.ofLong(2L), BigFraction.ONE),
                    LinearOp.LE,
                    BigFraction.ZERO,
                ),
                Linear.exact(
                    intArrayOf(Term.ofRealVar(1), Term.ofIntVar(1)),
                    listOf(BigFraction.ofLong(1L shl 30), BigFraction.ONE),
                    LinearOp.LE,
                    BigFraction.ZERO,
                ),
            ),
            openIntHi = booleanArrayOf(true, true),
            numRealVars = 2,
            realLower = doubleArrayOf(yLo, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        ).withSourceSemantics(semantics)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(model),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ),
        )
        assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
        assertEquals(SourceArithmetic.NUMERICAL, invocation.arithmetic)

        val execution = assertLinear(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.NONE),
            ),
        )

        assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(execution).result)
    }
}

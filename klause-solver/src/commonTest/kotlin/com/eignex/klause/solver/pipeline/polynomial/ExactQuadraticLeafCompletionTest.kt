package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ExactQuadraticLeafCompletionTest {
    private val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

    @Test
    fun `unconstrained 50 binary variable quadratic LP in exact mode produces verified incumbent`() {
        val n = 50
        val linear = IntArray(n) { i -> if (i % 3 == 0) -5 else 3 }
        val cross = buildList {
            for (i in 0 until n) {
                for (j in i + 1 until minOf(n, i + 6)) {
                    val weight = if ((i + j) % 2 == 0) -4 else 6
                    add(Triple(i, j, weight))
                }
            }
        }
        val lpText = buildString {
            appendLine("Minimize")
            append(" obj: ")
            for (i in 0 until n) {
                val c = linear[i]
                append(if (c >= 0) "+ $c x${i + 1} " else "- ${-c} x${i + 1} ")
            }
            append("+ [ ")
            for ((i, j, w) in cross) {
                val doubled = 2 * w
                val sign = if (doubled >= 0) "+" else "-"
                append("$sign ${kotlin.math.abs(doubled)} x${i + 1} * x${j + 1} ")
            }
            appendLine("] / 2")
            appendLine("Subject To")
            appendLine("Binary")
            for (i in 0 until n) append(" x${i + 1}")
            appendLine()
            appendLine("End")
        }
        val model = Lp.parse(lpText, exact)
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK,
        )
        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                polynomial = PolynomialTheoryParams(maximumWork = 50_000L),
            ),
        )

        val incumbent = assertIs<SourceAnswer.Incumbent>(result.answer)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(incumbent.point).sample
        assertEquals(n, sample.numIntVars)
        var expected = 0L
        for (i in 0 until n) {
            val xi = sample.intValue(i)
            assertTrue(xi == 0L || xi == 1L)
            expected += linear[i] * xi
        }
        for ((i, j, w) in cross) {
            expected += w * sample.intValue(i) * sample.intValue(j)
        }
        assertEquals(BigFraction.ofLong(expected), exactValue(incumbent.value))
    }

    @Test
    fun `small unconstrained binary quadratic LP in exact mode proves exact optimum`() {
        val lpText = """
            Minimize
             obj: - 2 x1 - 3 x2 + 4 x3 + [ 10 x1 * x2 - 8 x2 * x3 ] / 2
            Subject To
            Binary
             x1 x2 x3
            End
        """.trimIndent()
        val model = Lp.parse(lpText, exact)
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK,
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        // Best over {0,1}^3: x = (0, 1, 0) gives -3, x = (0, 1, 1) gives -3 + 4 - 4 = -3.
        assertEquals(BigFraction.ofLong(-3), exactValue(optimal.value))
    }

    @Test
    fun `continuous five real variable HS51 convex quadratic MPS in exact mode proves exact optimum`() {
        val hs51 = """
            NAME          HS51
            ROWS
             N  OBJ
             E  C1
             E  C2
             E  C3
            COLUMNS
                X1        OBJ       0.0
                X1        C1        1.0
                X2        OBJ      -4.0
                X2        C1        3.0
                X2        C3        1.0
                X3        OBJ      -4.0
                X3        C2        1.0
                X4        OBJ      -2.0
                X4        C2        1.0
                X5        OBJ      -2.0
                X5        C2       -2.0
                X5        C3       -1.0
            RHS
                RHS       OBJ      -6.0
                RHS       C1        4.0
                RHS       C2        0.0
                RHS       C3        0.0
            BOUNDS
             FR BND       X1
             FR BND       X2
             FR BND       X3
             FR BND       X4
             FR BND       X5
            QUADOBJ
                X1        X1        2.0
                X1        X2       -2.0
                X2        X2        4.0
                X2        X3        2.0
                X3        X3        2.0
                X4        X4        2.0
                X5        X5        2.0
            ENDATA
        """.trimIndent()
        val model = Mps.parse(hs51, exact)
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK,
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        assertEquals(BigFraction.ZERO, exactValue(optimal.value))
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimal.point).sample
        val x = List(5) { requireNotNull(sample.algebraicReals?.get(it)?.rational) }
        assertEquals(List(5) { BigFraction.ONE }, x)
    }

    @Test
    fun `inequality constrained convex quadratic MPS with multiple active bounds proves exact optimum`() {
        val mps = """
            NAME          MULTIACT
            ROWS
             N  OBJ
             L  C1
            COLUMNS
                X1        OBJ      -8.0
                X1        C1        1.0
                X2        OBJ      -6.0
                X2        C1        1.0
                X3        OBJ      -4.0
                X3        C1        2.0
            RHS
                RHS       OBJ      -9.0
                RHS       C1        3.0
            BOUNDS
             LO BND       X1        0.0
             LO BND       X2        0.0
             LO BND       X3        0.0
            QUADOBJ
                X1        X1        4.0
                X1        X2        2.0
                X1        X3        2.0
                X2        X2        4.0
                X3        X3        2.0
            ENDATA
        """.trimIndent()
        val model = Mps.parse(mps, exact)
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK,
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        assertEquals(BigFraction.of(1L, 9L), exactValue(optimal.value))
    }

    @Test
    fun `nonconvex continuous quadratic LP in exact mode publishes verified feasible incumbent`() {
        val lpText = """
            Minimize
             obj: [ - 2 x1 ^ 2 - 2 x2 ^ 2 - 2 x3 ^ 2 - 2 x4 ^ 2 - 2 x5 ^ 2 - 2 x6 ^ 2 ] / 2
            Subject To
             c1: x1 + x2 + x3 + x4 + x5 + x6 = 6
            Bounds
             0 <= x1 <= 2
             0 <= x2 <= 2
             0 <= x3 <= 2
             0 <= x4 <= 2
             0 <= x5 <= 2
             0 <= x6 <= 2
            End
        """.trimIndent()
        val model = Lp.parse(lpText, exact)
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                polynomial = PolynomialTheoryParams(maximumWork = 10_000L),
            ),
        )

        val answer = assertIs<SourceAnswer.Incumbent>(result.answer)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(answer.point).sample
        val reals = List(6) { requireNotNull(sample.algebraicReals?.get(it)?.rational) }
        assertEquals(BigFraction.ofLong(6), reals.fold(BigFraction.ZERO) { acc, v -> acc + v })
        for (v in reals) {
            assertTrue(v >= BigFraction.ZERO && v <= BigFraction.ofLong(2))
        }
        val expectedObj = reals.fold(BigFraction.ZERO) { acc, v -> acc - v * v }
        assertEquals(expectedObj, exactValue(answer.value))
    }

    @Test
    fun `lifted product constraints over binary variables collapse on fixed discrete leaf`() {
        val semantics = SourceSemantics(SourceFormat.IR, feasibilityTolerance = SourceTolerance()).resolve()
        val factors = arrayOf(
            Linear.exact(
                intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                LinearOp.EQ,
                BigFraction.ZERO,
            ),
            Linear.exact(
                intArrayOf(Term.ofLit(Lit.make(1, true)), Term.ofRealVar(1)),
                listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                LinearOp.EQ,
                BigFraction.ZERO,
            ),
            Product.real(0, 1, 2),
        )
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
            numRealVars = 3,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            semantics = semantics,
        )
        val objective = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ofLong(-5), QuadraticVariable.Real(SourceRealId(2)))),
        )

        val execution = OpenTheoryPipeline.minimize(
            problem.pipelineRequest(),
            objective,
            engine = FiniteEngine.BACKTRACK,
            sense = ObjectiveSense.MINIMIZE,
        )

        val optimal = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(BigFraction.ofLong(-5), optimal.incumbent.value.rational)
        assertTrue(optimal.incumbent.sample.boolValue(0))
        assertTrue(optimal.incumbent.sample.boolValue(1))
    }

    @Test
    fun `convex quadratic over reals with pinned boolean proves exact optimum without CAD`() {
        val semantics = SourceSemantics(SourceFormat.IR, feasibilityTolerance = SourceTolerance()).resolve()
        val factors: Array<Factor> = arrayOf(
            Linear.exact(
                intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
                listOf(BigFraction.ONE, BigFraction.ofLong(3)),
                LinearOp.EQ,
                BigFraction.ofLong(4),
            ),
            Linear.exact(
                intArrayOf(Term.ofRealVar(2), Term.ofRealVar(3), Term.ofRealVar(4)),
                listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.ofLong(-2)),
                LinearOp.EQ,
                BigFraction.ZERO,
            ),
            Linear.exact(
                intArrayOf(Term.ofRealVar(1), Term.ofRealVar(4)),
                listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                LinearOp.EQ,
                BigFraction.ZERO,
            ),
        )
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
            numRealVars = 5,
            realLower = DoubleArray(5) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(5) { Double.POSITIVE_INFINITY },
            semantics = semantics,
        )
        val r = Array(5) { QuadraticVariable.Real(SourceRealId(it)) }
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ofLong(1), r[0], r[0]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), r[0], r[1]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(2), r[1], r[1]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(2), r[1], r[2]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(1), r[2], r[2]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(1), r[3], r[3]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(1), r[4], r[4]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-4), r[1]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-4), r[2]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), r[3]),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), r[4]),
            ),
            constant = SemanticRational.ofLong(6),
        )

        val execution = OpenTheoryPipeline.minimize(
            problem.pipelineRequest(),
            objective,
            params = PolynomialTheoryParams(maximumWork = 10_000L),
            engine = FiniteEngine.BACKTRACK,
            sense = ObjectiveSense.MINIMIZE,
        )

        val optimal = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(BigFraction.ZERO, optimal.incumbent.value.rational)
        val reals = List(5) { requireNotNull(optimal.incumbent.sample.algebraicReals?.get(it)?.rational) }
        assertEquals(List(5) { BigFraction.ONE }, reals)
    }

    @Test
    fun `unconstrained exact quadratic exceeding matrix cell limit returns feasible incumbent`() {
        val n = 600
        val lpText = buildString {
            appendLine("Minimize")
            append(" obj: [ ")
            for (i in 1..n) {
                append("- 2 x$i ^ 2 ")
            }
            appendLine("] / 2")
            appendLine("Subject To")
            appendLine("Bounds")
            for (i in 1..n) appendLine(" x$i free")
            appendLine("End")
        }
        val model = Lp.parse(lpText, exact)
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                polynomial = PolynomialTheoryParams(maximumWork = 50_000L),
            ),
        )

        val incumbent = assertIs<SourceAnswer.Incumbent>(result.answer)
        assertEquals(BigFraction.ZERO, exactValue(incumbent.value))
    }

    private fun exactValue(value: SourceValue): BigFraction = when (value) {
        is SourceValue.Rational -> value.value
        is SourceValue.Algebraic -> requireNotNull(value.value.rational)
        is SourceValue.Extension -> error("unexpected extension value: $value")
    }
}

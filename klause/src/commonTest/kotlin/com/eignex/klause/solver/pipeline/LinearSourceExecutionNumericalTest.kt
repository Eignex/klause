package com.eignex.klause.solver.pipeline

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.mpsMagnitudes
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FinitePipelinePreparation
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FinitePipelineRequest
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.pipeline.finite.leafToleranceModel
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.requestsFiniteNumericalCompanions
import com.eignex.klause.solver.source.requestsNumericalJointRepair
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LinearSourceExecutionNumericalTest {
    // Column 1 is at least 1 when column 0 is 1.
    private val guardedRow = LinearSourceRow(
        sourceTerms(1 to 1L), lower = SemanticRational.ONE, indicator = LinearSourceIndicator(0, true),
    )

    @Test
    fun `numerical mixed MPS presolve should retain a tolerated integer equality`() {
        val preparation = prepareMixedMpsIntegerEquality(y = 9)

        assertFalse(assertNotNull(preparation.presolve).infeasible)
    }

    @Test
    fun `numerical mixed MPS presolve should refute an equality outside relative tolerance`() {
        val tolerance = SourceTolerance(relative = oneOver(10_000_000L))

        val preparation = prepareMixedMpsIntegerEquality(y = 8, tolerance)

        assertTrue(assertNotNull(preparation.presolve).infeasible)
    }

    @Test
    fun `relative tolerance should admit a point with an empty source row`() {
        val source = assertNotNull(Mps.parse(
            """
            ROWS
             G EMPTY
             G MARK
            COLUMNS
             M0 'MARKER' 'INTORG'
             I MARK 1
             M1 'MARKER' 'INTEND'
            RHS
             B EMPTY 1
            BOUNDS
             FX B I 0
            ENDATA
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance(relative = SemanticRational.ONE)),
        ).toLinearSourceProblem())
        val points = prepareSource(source, engine = FiniteEngine.FIXED).publishedValues()

        assertEquals(listOf(BigFraction.ZERO), points)
    }

    @Test
    fun `relative tolerance should enumerate the discrete projection once per accepted point`() {
        val source = assertNotNull(Mps.parse(
            """
            ROWS
             L LIMIT
            COLUMNS
             M0 'MARKER' 'INTORG'
             X LIMIT 1
             M1 'MARKER' 'INTEND'
            RHS
             B LIMIT 1
            BOUNDS
             LI B X -2
             UI B X 2
            ENDATA
            """.trimIndent(),
            relativeSlack(2L),
        ).toLinearSourceProblem())
        val points = prepareSource(source, ExecutionOperation.ENUMERATE, FiniteEngine.FIXED).publishedValues()

        assertEquals((-3L..2L).map(BigFraction::ofLong), points.sortedWith(BigFraction::compareTo))
    }

    // The values of a single column in each point published within 100 nodes.
    private fun PreparedSourceInvocation.publishedValues(): List<BigFraction> {
        val points = ArrayList<BigFraction>()
        SourceSetup.execute(SourceExecutionRequest(this, ExecutionOptions(), nodeBudget = NodeBudget(100)),
            SourceExecutionCallbacks(onLinearSourceIncumbent = { points += it.values.single() }))
        return points
    }

    private fun prepareMixedMpsIntegerEquality(
        y: Int,
        tolerance: SourceTolerance? = null,
    ): FinitePipelinePreparation {
        val source = assertNotNull(Mps.parse(
            """
            ROWS
             E BALANCE
             G FLOOR
            COLUMNS
             M0 'MARKER' 'INTORG'
             X BALANCE 0.9
             Y BALANCE -1
             M1 'MARKER' 'INTEND'
             R FLOOR 1 BALANCE 0
            BOUNDS
             FX B X 10
             FX B Y $y
             UP B R 1
            ENDATA
            """.trimIndent(),
            SemanticOverrides(
                feasibilityTolerance = tolerance,
                magnitudes = mpsMagnitudes.copy(smallCoefficient = SemanticRational.ZERO),
            ),
        ).toLinearSourceProblem())
        return prepareSource(source).prepareNumerically()
    }

    private fun PreparedSourceInvocation.prepareNumerically(): FinitePipelinePreparation {
        val shape = finiteShape()
        return FinitePipeline.prepare(FinitePipelineRequest(
            shape.problem, FiniteEngine.BACKTRACK, preparedPlan = shape.preparedPlan, numericalLp = true,
        ))
    }

    @Test
    fun `ordinary presolve should find a witness for scaled integer rows within absolute tolerance`() {
        fun tenth(numerator: Long) = SemanticRational.of(bigIntOf(numerator), bigIntOf(10))
        val variables = List(3) { id ->
            sourceVariable("x" + id, true, 0L, 10L)
        }
        fun terms(vararg columns: Int) = columns.map { LinearSourceTerm(it, tenth(1)) }
        val rows = listOf(
            LinearSourceRow(terms(0, 1), lower = tenth(3)),
            LinearSourceRow(terms(1, 2), lower = tenth(3)),
            LinearSourceRow(terms(0, 2), lower = tenth(3)),
            LinearSourceRow(terms(0, 1, 2), upper = tenth(4)),
        )
        // Equilibration scales these rows by 2^3, so 8/10 admits a source residual of 1/10.
        val semantics = SourceSemantics(
            SourceFormat.IR, floats = FloatSemantics.Continuous, feasibilityTolerance = SourceTolerance(tenth(8)),
        ).resolve()
        val source = LinearSourceProblem(variables, rows, semantics = semantics)
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)

        val config = PresolveConfig.parse("off,+lp-harvest")
        val result = invocation.solveFinite { shape ->
            finiteRequest(
                shape,
                presolveConfig = config,
                explicitPresolveConfig = true,
                presolveBudget = PresolveBudget(8_000_000L),
                randomSeed = 1L,
                nodeBudget = NodeBudget(100),
            )
        }

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.SATISFIABLE, outcome.conclusion)
        assertFalse(assertNotNull(outcome.incumbent).exact)
    }

    @Test
    fun `an integer tolerance envelope should solve when its LP projection underflows`() {
        val tiny = SemanticRational.of(BIG_ONE, parseBigInt("1" + "0".repeat(400)))
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", true, -1L, 1L)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, tiny)), lower = SemanticRational.ZERO)),
            LinearSourceObjective(sourceTerms(0 to 1L)),
            SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous,
                feasibilityTolerance = SourceTolerance(oneOver(10))).resolve(),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = invocation.solveUnpresolved()

        assertEquals(BigFraction.MINUS_ONE, assertNotNull(result.linearSource).incumbent?.objective)
    }

    @Test
    fun `numerical MPS admits witness only repair for a continuous objective backing`() {
        val coefficient = assertNotNull(BigFraction.ofDouble(3e-9))
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", true, 0L, 1L)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.of(coefficient.num, coefficient.den)))),
            mpsSemantics(SourceTolerance(absolute = oneOver(10_000_000))),
        )

        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED)

        assertTrue(invocation.requestsNumericalJointRepair)
        assertFalse(invocation.requestsFiniteNumericalCompanions)
    }

    @Test
    fun `nonzero numerical underflow should decline the linear source`() {
        val tiny = SemanticRational.of(BIG_ONE, parseBigInt("1" + "0".repeat(400)))
        for (tolerance in listOf(SourceTolerance(), SourceTolerance(oneOver(10_000_000), oneOver(10_000_000)))) {
            val source = LinearSourceProblem(
                listOf(sourceVariable("x", false, 0L, 1L)),
                listOf(LinearSourceRow(listOf(LinearSourceTerm(0, tiny)), lower = oneOver(10))),
                LinearSourceObjective(sourceTerms(0 to 1L)),
                mpsSemantics(tolerance),
            )
            val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED)

            val result = invocation.solveFinite { error("a wide source row cannot construct a finite consumer") }

            assertEquals(SourceExecutionKind.LINEAR, invocation.executionKind)
            assertEquals(TerminationReason.Unsupported, assertDeclined(result))
            assertEquals(LinearSourceConclusion.UNKNOWN, assertNotNull(result.linearSource).conclusion)
        }
    }

    @Test
    fun `exact integer indicators should retain their admitted numerical source execution`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("guard", true, 0L, 1L), sourceVariable("x", false, 0L, 2L)),
            listOf(guardedRow),
            LinearSourceObjective(sourceTerms(1 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = invocation.solveFinite()

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ZERO, outcome.incumbent?.objective)
        assertEquals(2, assertNotNull(outcome.incumbent).values.size)
        assertSame(source, invocation.source.originalSource)
    }

    @Test
    fun `tolerance bands should be unavailable where an indicator channel outgrows the pose`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("guard", true, 1L, 3L), sourceVariable("x", false, 0L, 2L)),
            listOf(guardedRow),
            semantics = mpsSemantics(SourceTolerance(absolute = oneOver(10_000_000))),
        )
        val invocation = prepareSource(source)
        val preparation = invocation.prepareNumerically()

        val bands = assertNotNull(assertNotNull(invocation.linearSource).leafToleranceModel(preparation, false))

        assertNull(bands(ExecutionControl.Never))
    }

    @Test
    fun `finite MPS should retain an integer point within tolerance of a binary64 equality`() {
        val source = assertNotNull(Mps.parse(
            "ROWS\n N COST\n E BALANCE\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                " X COST 1 BALANCE 1\n Y BALANCE -0.2\n M1 'MARKER' 'INTEND'\n" +
                "BOUNDS\n FX B X 1\n FX B Y 5\nENDATA\n",
        ).toLinearSourceProblem())
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = invocation.solveUnpresolved()

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val witness = assertNotNull(outcome.incumbent)
        assertEquals(listOf(BigFraction.ONE, BigFraction.ofLong(5)), witness.values)
        assertFalse(witness.exact)
    }

    @Test
    fun `integer rows no slack can move should keep their source bound under relative tolerance`() {
        val source = assertNotNull(Mps.parse(
            """
            ROWS
             N COST
             G R
            COLUMNS
             M0 'MARKER' 'INTORG'
             X COST 1 R 2
             Y COST 3 R 1
             M1 'MARKER' 'INTEND'
            RHS
             RHS R 5
            BOUNDS
             UP B X 2
             UP B Y 4
            ENDATA
            """.trimIndent(),
            relativeSlack(1_000_000_000L),
        ).toLinearSourceProblem())
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()))

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ofLong(5), outcome.incumbent?.objective)
        assertTrue(outcome.nominalSourceExact)
    }

    @Test
    fun `numerical MPS should find the optimum in both directions after presolve shifts the objective`() {
        val options = ExecutionOptions(ExecutionOption.reproducible(true))
        val cases = listOf(
            Triple("MIN", 1L, BigFraction.ofLong(9)),
            Triple("MAX", 2L, BigFraction.ofLong(13)),
        )
        for ((sense, seed, expected) in cases) {
            val source = assertNotNull(Mps.parse(
                """
                NAME PRIMAL
                OBJSENSE
                 $sense
                ROWS
                 N COST
                 E COUPLED
                COLUMNS
                 M0 'MARKER' 'INTORG'
                 I COST 1 COUPLED 1
                 M1 'MARKER' 'INTEND'
                 X COST 10 COUPLED 2
                RHS
                 RHS COUPLED 2 COST -3
                BOUNDS
                 BV B I
                 LO B X 0.25
                 UP B X 1.25
                ENDATA
                """.trimIndent(),
            ).toLinearSourceProblem())
            val invocation = prepareSource(
                source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, maximize = sense == "MAX",
            )
            val result = SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    options,
                    cores = 1,
                    randomSeed = seed,
                    nodeBudget = NodeBudget(10_000),
                ),
            )

            val outcome = assertNotNull(result.linearSource)
            assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion, "$sense seed=$seed")
            assertEquals(expected, outcome.incumbent?.objective, "$sense seed=$seed")
        }
    }

    @Test
    fun `numerical piecewise jump should recover the upper branch optimum after bound rounding`() {
        val segments = listOf(
            LinearSourceExtension.Piecewise.Segment(null, BigFraction.ONE, BigFraction.ofLong(2), BigFraction.ZERO),
            LinearSourceExtension.Piecewise.Segment(
                BigFraction.ONE, null, BigFraction.ZERO, BigFraction.MINUS_ONE,
            ),
        )
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, -2, 3), sourceVariable("y", false, -10, 10)),
            emptyList(),
            LinearSourceObjective(sourceTerms(1 to 1L), sense = ObjectiveSense.MAXIMIZE),
            mpsSemantics(SourceTolerance(absolute = oneOver(10_000_000))),
            emptySet(),
            listOf(LinearSourceExtension.Piecewise(0, 1, segments)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, maximize = true)
        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                ExecutionOptions(ExecutionOption.reproducible(true)),
                cores = 1,
                randomSeed = 1L,
                nodeBudget = NodeBudget(10_000),
            ),
        )

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val witness = assertNotNull(outcome.incumbent)
        assertEquals(1.0, witness.values[0].toDouble(), 1e-6)
        assertEquals(2.0, witness.values[1].toDouble(), 1e-6)
    }
}

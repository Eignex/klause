package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.mpsMagnitudes
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceRow
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FinitePipelinePreparation
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.LinearSourceOutcome
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FinitePipelineRequest
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.pipeline.finite.leafToleranceModel
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.DeferredSource
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.requestsFiniteNumericalCompanions
import com.eignex.klause.solver.source.requestsNumericalJointRepair
import com.eignex.klause.solver.source.sourceObjective
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.math.abs
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LinearSourceExecutionTest {
    // Column 1 is at least 1 when column 0 is 1.
    private val guardedRow = LinearSourceRow(
        sourceTerms(1 to 1L), lower = SemanticRational.ONE, indicator = LinearSourceIndicator(0, true),
    )

    @Test
    fun `a fixed zero should not contribute to a numerical nonzero count`() {
        val source = Lp.parse(
            """
            Subject To
            Bounds
                x = 0
                n = 1
            General Constraints
                n = NORM ( 0 ) ( x )
            Generals
                n
            End
            """.trimIndent(),
            relativeSlack(16L),
        )
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()))

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(),
            nodeBudget = NodeBudget(100)))

        assertEquals(LinearSourceConclusion.UNSATISFIABLE, result.linearSource?.conclusion)
    }

    @Test
    fun `a fractional LP power should accept the relative result limit`() {
        val source = Lp.parse(
            """
            Subject To
            Bounds
                x = 9
                y = 2.75
            General Constraints
                y = POW ( x ^ 0.5 )
            Generals
                x
            End
            """.trimIndent(),
            relativeSlack(23L),
        )
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()), engine = FiniteEngine.FIXED)
        val point = Sample(booleanArrayOf(), longArrayOf(9L), doubleArrayOf(2.75))

        assertIs<LinearSourceCheck.Accepted>(
            assertNotNull(invocation.linearSource).check(point, ExecutionControl.Never),
        )
    }

    @Test
    fun `a numerical MPS power should retain its reciprocal root witness`() {
        val source = Mps.parse(
            """
            NAME FUNCTION
            ROWS
             N OBJ
            COLUMNS
             X OBJ 0
             Y OBJ 0
            BOUNDS
             FX B X 4
             FX B Y 0.5
            GENCONS
             POW RECIPROOT
                X Y
                -0.5
            ENDATA
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(4.0, 0.5))

        val checked = assertIs<LinearSourceCheck.Accepted>(
            assertNotNull(invocation.linearSource).check(point, ExecutionControl.Never),
        )
        assertTrue(checked.witness.exact)
    }

    @Test
    fun `a bounded wide dyadic power should return an original source witness`() {
        val slack = BigFraction.ofLong(10_000_000L).reciprocal()
        val two = BigFraction.ofLong(2L)
        for ((writtenExponent, writtenResult) in listOf("0.1" to "1.0717734625", "0.2" to "1.148698354997035")) {
            val nominalResult = assertNotNull(BigFraction.ofDouble(writtenResult.toDouble()))
            for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
                val outcome = boundedPower(format, "2", writtenResult, writtenExponent)

                val context = "${format.name} exponent $writtenExponent"
                val expected = if (format == SourceFormat.LP) LinearSourceConclusion.SATISFIABLE
                else LinearSourceConclusion.OPTIMAL
                assertEquals(expected, outcome.conclusion, context)
                val (base, result) = assertNotNull(outcome.incumbent, context).values
                assertTrue(base >= two - slack && base <= two + slack, context)
                assertTrue(result >= nominalResult - slack && result <= nominalResult + slack, context)
                assertTrue(abs(base.toDouble().pow(writtenExponent.toDouble()) - result.toDouble()) <= 1e-7, context)
            }
        }
    }

    @Test
    fun `a fixed power result should recover a bounded base witness`() {
        val slack = BigFraction.ofLong(10_000_000L).reciprocal()
        val nominalResult = assertNotNull(BigFraction.ofDouble(1.0717734625))
        val lower = BigFraction.ofLong(3L) * BigFraction.ofLong(2L).reciprocal() - slack
        val upper = BigFraction.ofLong(5L) * BigFraction.ofLong(2L).reciprocal() + slack
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "1.5", "1.0717734625", "0.1", upperBase = "2.5")

            val expected = if (format == SourceFormat.LP) LinearSourceConclusion.SATISFIABLE
            else LinearSourceConclusion.OPTIMAL
            assertEquals(expected, outcome.conclusion, format.name)
            val (base, result) = assertNotNull(outcome.incumbent, format.name).values
            assertTrue(base >= lower && base <= upper, format.name)
            assertTrue(result >= nominalResult - slack && result <= nominalResult + slack, format.name)
            assertTrue(abs(base.toDouble().pow(0.1) - result.toDouble()) <= 1e-7, format.name)
        }
    }

    @Test
    fun `a bounded wide dyadic power should admit relative result slack`() {
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "2", "1.073", "0.1", relativeSlack(1000L))

            val (base, result) = assertNotNull(outcome.incumbent, format.name).values
            val power = base.toDouble().pow(0.1)
            val y = result.toDouble()
            val residual = y - power
            assertTrue(residual > 0.0 && residual <= 0.001 * (power + y), format.name)
        }
    }

    @Test
    fun `a bounded wide dyadic power should refute a result beyond its band`() {
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "2", "1.071774", "0.1")

            assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion, format.name)
        }
    }

    @Test
    fun `a positive wide dyadic power should include the zero base`() {
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "0", "0", "0.1", nodes = 20)

            assertEquals(listOf(BigFraction.ZERO, BigFraction.ZERO), outcome.incumbent?.values, format.name)
        }
    }

    @Test
    fun `a negative wide dyadic power should exclude the zero base`() {
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "0", "1", "-0.1", relativeSlack(100_000L))

            assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion, format.name)
        }
    }

    private fun relativeSlack(denominator: Long) =
        SemanticOverrides(feasibilityTolerance = SourceTolerance(relative = oneOver(denominator)))

    private fun boundedPower(
        format: SourceFormat,
        base: String,
        result: String,
        exponent: String,
        overrides: SemanticOverrides = SemanticOverrides(),
        nodes: Long = 40,
        upperBase: String = base,
    ): LinearSourceOutcome {
        val source: DeferredSource = if (format == SourceFormat.LP) {
            val baseBounds = if (base == upperBase) "x = $base" else "$base <= x <= $upperBase"
            Lp.parse(
                """
                Subject To
                Bounds
                 $baseBounds
                 y = $result
                General Constraints
                 y = POW ( x ^ $exponent )
                End
                """.trimIndent(),
                overrides,
            )
        } else {
            val baseLower = if (base == upperBase) "FX B X $base" else "LO B X $base"
            val baseUpper = if (base == upperBase) "" else "UP B X $upperBase"
            Mps.parse(
                """
                NAME POWER
                ROWS
                 N OBJ
                COLUMNS
                 X OBJ 0
                 Y OBJ 0
                BOUNDS
                 $baseLower
                 $baseUpper
                 FX B Y $result
                GENCONS
                 POW CURVE
                    X Y
                    $exponent
                ENDATA
                """.trimIndent(),
                overrides,
            )
        }
        val operation = if (format == SourceFormat.LP) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()), operation, FiniteEngine.FIXED)
        return assertNotNull(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(),
            nodeBudget = NodeBudget(nodes))).linearSource)
    }

    @Test
    fun `a numerical quadratic incumbent should omit zero norm selectors`() {
        val source = Mps.parse(
            """
            NAME COUNTQ
            ROWS
             N OBJ
            COLUMNS
             MARK0 'MARKER' 'INTORG'
             X OBJ 1
             MARK1 'MARKER' 'INTEND'
             N OBJ 1
            BOUNDS
             FX BND X 1
             FX BND N 1
            GENCONS
             NORM 0 count
              N
              X
            QUADOBJ
             X X 2
            ENDATA
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val publications = ArrayList<SourceIncumbentPublication>()

        SourceSetup.execute(
            SourceExecutionRequest(invocation, polynomial = PolynomialTheoryParams(maximumWork = 100_000)),
            SourceExecutionCallbacks(onLinearIncumbent = publications::add),
        )

        val sample = publications.last().sample
        assertEquals(0, sample.numBoolVars)
        assertEquals(1, sample.numIntVars)
        assertEquals(1, sample.numRealVars)
    }

    @Test
    fun `assumptions should withhold the source optimum of a polynomial run`() {
        val source = Mps.parse(
            """
            NAME QP
            ROWS
             N OBJ
            COLUMNS
             M0 'MARKER' 'INTORG'
             X OBJ -4
             M1 'MARKER' 'INTEND'
            BOUNDS
             UP B X 4
            QUADOBJ
             X X 2
            ENDATA
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        assertIs<SourceProblemRoute.Polynomial>(invocation.route)

        val whole = invocation.solveUnder(Assumptions.None)
        val pinned = invocation.solveUnder(Assumptions.None.withInt(0, 1L))

        assertEquals(LinearSourceConclusion.OPTIMAL, whole.conclusion)
        assertEquals(LinearSourceConclusion.OPTIMAL, pinned.nativeConclusion)
        assertEquals(LinearSourceConclusion.SATISFIABLE, pinned.conclusion)
    }

    private fun PreparedSourceInvocation.solveUnder(assumptions: Assumptions): LinearSourceOutcome {
        val polynomial = PolynomialTheoryParams(
            maximumWork = 100_000, strategy = PolynomialStrategyParams(assumptions = assumptions),
        )
        return assertNotNull(SourceSetup.execute(SourceExecutionRequest(this, polynomial = polynomial)).linearSource)
    }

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
    fun `finite companions should retain finite source completion when numerical funding is disabled`() {
        val source = halfCover(LinearSourceObjective(sourceTerms(0 to 1L)))
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED)
        assertIs<SourceProblemRoute.Finite>(invocation.route)

        val result = invocation.solveUnpresolved(ExecutionOptions(ExecutionOption.sourceLpWorkLimit(0)))

        assertEquals(LinearSourceConclusion.OPTIMAL, result.linearSource?.conclusion)
        assertEquals(BigFraction.ZERO, result.linearSource?.incumbent?.objective)
        val completed = assertIs<FiniteSolveOutcome.Completed>(assertFinite(result).outcome)
        assertEquals(0L, completed.stats.smt.completeSearchStages?.get("finiteNumericalCompanionOptimal"))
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
    fun `linear source finite companions should consume checked numerical completion`() {
        for (sense in ObjectiveSense.entries) {
            val source = halfCover(LinearSourceObjective(sourceTerms(0 to 1L, 1 to 1L), sense = sense))
            val invocation = prepareSource(
                source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, maximize = sense == ObjectiveSense.MAXIMIZE,
            )

            val result = invocation.solveUnpresolved()

            assertEquals(LinearSourceConclusion.OPTIMAL, result.linearSource?.conclusion)
            val expected = if (sense == ObjectiveSense.MAXIMIZE) BigFraction.ofLong(2)
            else BigFraction.of(BIG_ONE, bigIntOf(2))
            assertEquals(expected, result.linearSource?.incumbent?.objective)
            val completed = assertIs<FiniteSolveOutcome.Completed>(assertFinite(result).outcome)
            assertEquals(1L, completed.stats.smt.completeSearchStages?.get("finiteNumericalCompanionOptimal"))
        }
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
    fun `an integral real backing should reconstruct an optimized original source point`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("z", false), sourceVariable("x", true, 0L, 1L)),
            listOf(sourceRow(0 to 1L, 1 to -3L, lower = 2L, upper = 2L)),
            LinearSourceObjective(sourceTerms(0 to 1L), sense = ObjectiveSense.MAXIMIZE),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, maximize = true)

        val result = invocation.solveFinite {
            finiteRequest(it, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig(), nodeBudget = NodeBudget(100))
        }

        val finite = assertFinite(result)
        val completed = assertIs<FiniteSolveOutcome.Completed>(finite.outcome)
        val outcome = assertNotNull(result.linearSource)
        val diagnostic = "native=${outcome.nativeConclusion}, source=${outcome.conclusion}, " +
            "nominal=${outcome.nominalSourceExact}, " +
            "unrestricted=${outcome.nativeClaimsUnrestricted}, exact=${outcome.incumbent?.exact}, " +
            "values=${outcome.incumbent?.values}, objective=${outcome.incumbent?.objective}, " +
            "arms=${completed.stats.portfolio.arms}"
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict, diagnostic)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion, diagnostic)
        assertEquals(listOf(BigFraction.ofLong(5), BigFraction.ONE), outcome.incumbent?.values)
        assertEquals(BigFraction.ofLong(5), outcome.incumbent?.objective)
    }

    @Test
    fun `a complete finite portfolio should certify an embedded original objective`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("n", true, 0L, 2L)),
            emptyList(), LinearSourceObjective(sourceTerms(0 to 1L),
                sense = ObjectiveSense.MAXIMIZE),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, maximize = true)

        val result = invocation.solveFinite {
            finiteRequest(it, FiniteEngine.BACKTRACK, nodeBudget = NodeBudget(100))
        }

        val finite = assertFinite(result)
        val outcome = assertIs<FiniteSolveOutcome.Completed>(finite.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        assertTrue(outcome.stats.portfolio.arms.any { it.segments > 0L })
        assertEquals(LinearSourceConclusion.OPTIMAL, result.linearSource?.conclusion)
        assertEquals(BigFraction.ofLong(2), result.linearSource?.incumbent?.objective)
    }

    @Test
    fun `declining optional bound closure should retain open linear source execution`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("n", true, 0L)),
            listOf(sourceRow(0 to 1L, upper = 5L)),
            LinearSourceObjective(sourceTerms(0 to 1L),
                sense = ObjectiveSense.MAXIMIZE),
        )
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
            maximize = true,
            boundCancellation = ExecutionControl { true },
        )

        val result = invocation.solveFinite { error("declined closure installed finite execution") }

        assertLinear(result)
        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ofLong(5), outcome.incumbent?.objective)
    }

    @Test
    fun `an extra exact source filter should remain separate from optimum permission`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            listOf(sourceRow(0 to 10L, lower = 1L)),
            LinearSourceObjective(sourceTerms(0 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
        var checked = 0

        val result = invocation.solveFinite { shape ->
            finiteRequest(
                shape,
                toleranceCheck = {
                    checked++
                    true
                },
            )
        }

        val outcome = assertNotNull(result.linearSource)
        assertTrue(checked > 0)
        assertFalse(outcome.nativeClaimsUnrestricted)
        assertEquals(BigFraction.ofLong(10).reciprocal(), outcome.incumbent?.objective)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.nativeConclusion)
        assertEquals(LinearSourceConclusion.SATISFIABLE, outcome.conclusion)
    }

    @Test
    fun `a rebuilt witness should retain typed exact reals and recovered source integers`() {
        val source = LinearSourceProblem(
            listOf(
                sourceVariable("n", true, 3L, 3L),
                LinearSourceVariable("x", false),
            ),
            listOf(
                sourceRow(1 to 3L, lower = 1L, upper = 1L)
            ),
        )
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)
        val exact = BigFraction.ofLong(3).reciprocal()
        val sample = Sample(
            booleanArrayOf(),
            longArrayOf(0),
            doubleArrayOf(1.0 / 3.0),
            exactReals = listOf(exact),
        )
        val rebuilt = OpenTheoryAssignment.Rebuilt(
            OpenTheoryAssignment.Difference(sample),
            booleanArrayOf(),
            arrayOf(bigIntOf(3)),
        )

        val checked = assertIs<LinearSourceCheck.Accepted>(
            assertNotNull(invocation.linearSource).check(rebuilt, ExecutionControl.Never),
        )

        assertEquals(listOf(BigFraction.ofLong(3), exact), checked.witness.values)
        assertTrue(checked.witness.exact)
    }

    @Test
    fun `open linear maximization should retain scaled native costs and original exact units`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true)),
            listOf(
                sourceRow(0 to 2L, upper = 7L),
            ),
            LinearSourceObjective(sourceTerms(0 to 1L), oneOver(10), ObjectiveSense.MAXIMIZE),
            mpsSemantics(),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED, maximize = true)
        val points = mutableListOf<LinearSourceWitness>()
        val nativeValues = mutableListOf<SourceValue>()

        val result = invocation.solveFinite(
            SourceExecutionCallbacks(
                onLinearSourceIncumbent = points::add,
                onLinearIncumbent = { nativeValues += it.value },
            ),
        ) { error("open source has no finite consumer") }

        assertLinear(result)
        val outcome = assertNotNull(result.linearSource)
        assertSame(source, invocation.source.originalSource)
        assertNull(invocation.sourceObjective)
        assertSame(source, assertNotNull(invocation.preparedPlan).originalSource)
        assertEquals(0, assertNotNull(invocation.preparedPlan).sourceRealCount)
        assertEquals(BigFraction.ofLong(10), outcome.objectiveScale)
        val native = assertNotNull(assertIs<OpenTheoryExecution.Optimize>(assertLinear(result)).result.linearResult)
        assertEquals(BigFraction.ofLong(31), native.value)
        assertEquals(BigFraction.ofLong(31), assertIs<SourceValue.Rational>(nativeValues.last()).value)
        assertIs<SourceClaim.Optimal>(assertNotNull(native.terminal).claim)
        assertEquals(BigFraction.ofLong(31) * BigFraction.ofLong(10).reciprocal(), points.last().objective)
        assertEquals(points.last().objective, outcome.incumbent?.objective)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
    }

    @Test
    fun `an exact open maximum without a linear result should be proved optimal`() {
        val result = exactOpenMaximumWithoutLinearResult().solveFinite { error("open source has no finite consumer") }

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.of(bigIntOf(3), bigIntOf(10)), outcome.incumbent?.objective)
    }

    @Test
    fun `a stopped source preparation should not construct a finite consumer or revive its scope`() {
        val source = LinearSourceProblem(listOf(LinearSourceVariable("n", true)), emptyList())
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED, cancellation = ExecutionControl { true })

        val result = invocation.solveFinite { error("stopped preparation constructed a finite consumer") }

        assertDeclined(result)
        assertNull(invocation.preparedPlan)
        assertSame(source.semantics, result.semantics)
    }

    @Test
    fun `binding another objective should reject without changing the original source plan`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            emptyList(),
            LinearSourceObjective(sourceTerms(0 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
        val plan = assertNotNull(invocation.preparedPlan)

        assertFailsWith<IllegalArgumentException> { plan.withObjective(LinearObjective(constant = 2)) }

        assertSame(source.objective, plan.sourceLinearObjective)
        assertSame(source, plan.originalSource)
    }

    @Test
    fun `finite preparation should preserve original source identity and fractional maximization`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("n", true, 0L, 3L)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, oneOver(3))), oneOver(10), ObjectiveSense.MAXIMIZE),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED, maximize = true)
        val values = mutableListOf<LinearSourceWitness>()

        val result = invocation.solveFinite(SourceExecutionCallbacks(onLinearSourceIncumbent = values::add)) {
            finiteRequest(it, lpConfig = LpConfig.OFF)
        }

        assertFinite(result)
        val outcome = assertNotNull(result.linearSource)
        assertSame(source, outcome.source)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ofLong(11) * BigFraction.ofLong(10).reciprocal(), outcome.incumbent?.objective)
        assertEquals(outcome.incumbent?.objective, values.last().objective)
        assertEquals(BigFraction.ofLong(30), outcome.objectiveScale)
        assertEquals(
            FiniteSolveVerdict.OPTIMAL,
            assertIs<FiniteSolveOutcome.Completed>(assertFinite(result).outcome).verdict,
        )
    }

    @Test
    fun `retained source outcomes should survive a later stopped execution`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true)), emptyList(), semantics = mpsSemantics(),
        )
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)
        val points = mutableListOf<LinearSourceWitness>()
        val first = SourceSetup.execute(
            SourceExecutionRequest(invocation),
            SourceExecutionCallbacks(onLinearSourceIncumbent = points::add),
        )
        val snapshot = assertNotNull(first.linearSource)
        val retained = assertNotNull(snapshot.incumbent)

        val second = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                theory = TheoryParams(cancellation = ExecutionControl { true }),
            ),
        )

        assertEquals(LinearSourceConclusion.SATISFIABLE, snapshot.conclusion)
        assertEquals(LinearSourceConclusion.UNKNOWN, assertNotNull(second.linearSource).conclusion)
        assertSame(retained, snapshot.incumbent)
        assertEquals(listOf(BigFraction.ZERO), retained.values)
        assertEquals(1, points.size)
    }

    @Test
    fun `a source callback failure should leave the captured source reusable`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true)), emptyList(), semantics = mpsSemantics(),
        )
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)
        val failure = IllegalStateException("source callback failed")

        val thrown = assertFailsWith<IllegalStateException> {
            SourceSetup.execute(
                SourceExecutionRequest(invocation),
                SourceExecutionCallbacks(onLinearSourceIncumbent = { throw failure }),
            )
        }
        val retry = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertSame(failure, thrown)
        assertEquals(LinearSourceConclusion.SATISFIABLE, assertNotNull(retry.linearSource).conclusion)
    }

    @Test
    fun `finite real publication should exclude a private objective column from original coordinates`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L, 1L)),
            emptyList(),
            LinearSourceObjective(
                listOf(LinearSourceTerm(0, oneOver(10))), SemanticRational.of(bigIntOf(3), bigIntOf(10)),
            ),
            mpsSemantics(SourceTolerance(absolute = oneOver(1_000_000))),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = invocation.solveFinite()

        val point = assertNotNull(assertNotNull(result.linearSource).incumbent)
        assertEquals(1, point.values.size)
        assertEquals(BigFraction.ZERO, point.values.single())
        assertEquals(BigFraction.ofDouble(0.3), point.objective)
        assertEquals(1, assertNotNull(invocation.preparedPlan).sourceRealCount)
        assertEquals(2, assertNotNull(invocation.preparedPlan).model?.numRealVars)
    }

    @Test
    fun `objective projection should not hide a refutation of exact source constraints`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 2L, 1L)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, oneOver(10)))),
            mpsSemantics(SourceTolerance(absolute = oneOver(1_000_000))),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = invocation.solveFinite()

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion)
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.nativeConclusion)
        assertTrue(outcome.nominalConstraintsExact)
        assertFalse(outcome.nominalSourceExact)
        assertNull(outcome.incumbent)
    }

    @Test
    fun `an accepted point should not inherit optimality at a different private cost value`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L, 1L)),
            emptyList(),
            LinearSourceObjective(sourceTerms(0 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
        val point = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(1.0, 0.0),
            exactReals = listOf(BigFraction.ONE, BigFraction.ZERO),
        )
        val native = nativeOptimum(point, BigFraction.ZERO)

        val result = invocation.conclude(native)

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.nativeConclusion)
        assertEquals(LinearSourceConclusion.SATISFIABLE, outcome.conclusion)
        assertEquals(BigFraction.ONE, outcome.incumbent?.objective)
        assertSame(native, assertLinear(result))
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
    fun `a finite execution stop should cover original source publication checks`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("n", true, 2L, 2L)),
            emptyList(),
        )
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)
        val points = mutableListOf<LinearSourceWitness>()

        val result = executeLinearSource(
            SourceExecutionRequest(invocation),
            SourceExecutionCallbacks(onLinearSourceIncumbent = points::add),
        ) { _, callbacks, bind ->
            assertNotNull(bind).invoke(ExecutionControl { true }, true)
            callbacks.finite.onSample(Sample(booleanArrayOf(), longArrayOf(2)))
            invocation.declined(TerminationReason.Cancelled)
        }

        assertTrue(points.isEmpty())
        assertEquals(LinearSourceConclusion.UNKNOWN, assertNotNull(result.linearSource).conclusion)
        assertEquals(TerminationReason.Cancelled, assertDeclined(result))
    }

    @Test
    fun `an additional finite acceptance filter should not refute the whole original source`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L, 1L)),
            emptyList(),
        )
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)

        val result = invocation.solveFinite { finiteRequest(it, toleranceCheck = { false }) }

        val outcome = assertNotNull(result.linearSource)
        assertFalse(outcome.nativeClaimsUnrestricted)
        assertTrue(outcome.conclusion != LinearSourceConclusion.UNSATISFIABLE)
        assertSame(source, outcome.source)
    }

    @Test
    fun `an unbounded relaxation should not override open integer infeasibility`() {
        val result = openMpsResult(
            "ROWS\n N COST\n E R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R 2\n M1 'MARKER' 'INTEND'\n" +
                " X COST 1\nRHS\n RHS R 1\nBOUNDS\n FR B I\n FR B X\nENDATA\n",
        )

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion)
        assertNull(outcome.incumbent)
    }

    @Test
    fun `an open MIP ray should keep a checked integral base`() {
        val result = openMpsResult(
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R 1\n M1 'MARKER' 'INTEND'\n" +
                " X COST 1 R 1\nBOUNDS\n LI B I 0\n FR B X\nENDATA\n",
        )

        val native = assertIs<OpenTheoryExecution.Optimize>(assertLinear(result))
        assertIs<SourceClaim.Ray>(assertNotNull(assertNotNull(native.result.linearResult).terminal).claim)
        assertNotNull(assertNotNull(result.linearSource).incumbent)
    }

    @Test
    fun `open integer guards should keep the inactive regions around their trigger`() {
        for ((bounds, trigger) in listOf("LI B I 0" to 0L, "FR B I" to 0L, "LI B I 1" to 1L)) {
            val result = openMpsResult(
                "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 0\n M1 'MARKER' 'INTEND'\n" +
                    " X COST 1 R 1\nRHS\n RHS R 2\nBOUNDS\n $bounds\n LO B X 0\nINDICATORS\n IF R I $trigger\nENDATA\n",
            )

            val outcome = assertNotNull(result.linearSource)
            assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion, bounds)
            val witness = assertNotNull(outcome.incumbent)
            assertEquals(BigFraction.ZERO, witness.objective, bounds)
            assertTrue(witness.values[0] != BigFraction.ofLong(trigger), bounds)
        }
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
    fun `numerical open linear search should close triangle packing roots with source cuts`() {
        val source = assertNotNull(Mps.parse(
            """
            ROWS
             N COST
             L A01
             L A12
             L A20
             L B01
             L B12
             L B20
             G LINK
            COLUMNS
             M0 'MARKER' 'INTORG'
             X0 COST -2 A01 1 A20 1 LINK -1
             X1 COST -1 A01 1 A12 1
             X2 COST -1 A12 1 A20 1
             Y0 COST -2 B01 1 B20 1 LINK -1
             Y1 COST -1 B01 1 B12 1
             Y2 COST -1 B12 1 B20 1
             Z COST 1 LINK 1
             M1 'MARKER' 'INTEND'
            RHS
             RHS A01 1 A12 1
             RHS A20 1 B01 1
             RHS B12 1 B20 1
            BOUNDS
             UP B X0 1
             UP B X1 1
             UP B X2 1
             UP B Y0 1
             UP B Y1 1
             UP B Y2 1
             LI B Z 0
            ENDATA
            """.trimIndent(),
        ).toLinearSourceProblem())
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                ExecutionOptions(ExecutionOption.nodeLimit(1L)),
                presolveConfig = PresolveConfig.NONE,
                nodeBudget = NodeBudget(1L),
            ),
        )

        assertLinear(result)
        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ofLong(-2L), outcome.incumbent?.objective)
    }

    @Test
    fun `open numerical linear optimization runs presolve and reconstructs eliminated real columns`() {
        val source = checkNotNull(
            Mps.parse(
                """
                NAME          OPENPRESOLVE
                ROWS
                 N  OBJ
                 E  EQ1
                 L  CAP
                 G  OPENINT
                COLUMNS
                 X0 OBJ 3 EQ1 1
                 X1 OBJ 1 EQ1 2 CAP 1
                 X2 OBJ 2 CAP 1
                 M0 'MARKER' 'INTORG'
                 Z OBJ 1 OPENINT 1
                 M1 'MARKER' 'INTEND'
                RHS
                 RHS EQ1 6 CAP 4 OPENINT 1
                BOUNDS
                 FR B X0
                 LO B X1 1
                 LO B X2 0
                 UP B X2 5
                 LI B Z 0
                ENDATA
                """.trimIndent(),
            ).toLinearSourceProblem(),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                ExecutionOptions(),
                presolveConfig = PresolveConfig.DEFAULT,
            ),
        )

        assertLinear(result)
        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val incumbent = assertNotNull(outcome.incumbent)
        assertEquals(BigFraction.ofLong(-1L), incumbent.objective)
        assertEquals(BigFraction.ofLong(-2L), incumbent.values[0])
        assertEquals(BigFraction.ofLong(4L), incumbent.values[1])
        assertEquals(BigFraction.ZERO, incumbent.values[2])
        assertEquals(BigFraction.ONE, incumbent.values[3])
    }

    @Test
    fun `open numerical linear presolve proves infeasibility and respects presolve off`() {
        val source = checkNotNull(
            Mps.parse(
                """
                NAME          OPENINFEAS
                ROWS
                 N  OBJ
                 G  R1
                 L  R2
                COLUMNS
                 X OBJ 1 R1 1 R2 1
                 M0 'MARKER' 'INTORG'
                 Z OBJ 0 R1 0 R2 0
                 M1 'MARKER' 'INTEND'
                RHS
                 RHS R1 5 R2 2
                BOUNDS
                 FR B X
                 LI B Z 0
                ENDATA
                """.trimIndent(),
            ).toLinearSourceProblem(),
        )
        for (cfg in listOf(PresolveConfig.DEFAULT, PresolveConfig.NONE)) {
            val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
            val result = SourceSetup.execute(
                SourceExecutionRequest(invocation, ExecutionOptions(), presolveConfig = cfg),
            )
            assertLinear(result)
            val outcome = assertNotNull(result.linearSource)
            assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion)
        }
    }

    @Test
    fun `open numerical linear presolve lifts unbounded recession ray through real elimination`() {
        val source = checkNotNull(
            Mps.parse(
                """
                NAME          OPENUNB
                ROWS
                 N  OBJ
                 E  LINK
                COLUMNS
                 X0 OBJ -1 LINK 1
                 X1 OBJ 0 LINK -1
                 M0 'MARKER' 'INTORG'
                 Z OBJ 1 LINK 0
                 M1 'MARKER' 'INTEND'
                RHS
                 RHS LINK 2
                BOUNDS
                 FR B X0
                 LO B X1 0
                 LI B Z 0
                ENDATA
                """.trimIndent(),
            ).toLinearSourceProblem(),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions(), presolveConfig = PresolveConfig.DEFAULT),
        )

        assertLinear(result)
        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.UNBOUNDED, outcome.conclusion)
    }

    @Test
    fun `finite pure real LP presolve eliminates columns and preserves objective optimum`() {
        val source = checkNotNull(
            Mps.parse(
                """
                NAME          FINITEPRESOLVE
                ROWS
                 N  OBJ
                 E  EQ1
                 L  CAP
                COLUMNS
                 X0 OBJ 3 EQ1 1
                 X1 OBJ 1 EQ1 2 CAP 1
                 X2 OBJ 2 CAP 1
                RHS
                 RHS EQ1 6 CAP 4
                BOUNDS
                 FR B X0
                 LO B X1 1
                 LO B X2 0
                 UP B X2 5
                ENDATA
                """.trimIndent(),
            ).toLinearSourceProblem(),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions(), presolveConfig = PresolveConfig.DEFAULT),
        )

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val incumbent = assertNotNull(outcome.incumbent)
        assertEquals(BigFraction.ofLong(-2L), incumbent.objective)
        assertEquals(BigFraction.ofLong(-2L), incumbent.values[0])
        assertEquals(BigFraction.ofLong(4L), incumbent.values[1])
        assertEquals(BigFraction.ZERO, incumbent.values[2])
    }

    private fun openMpsResult(text: String): SourceExecutionResult {
        val source = checkNotNull(Mps.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
            .toLinearSourceProblem())
        return prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
            .solveFinite { error("an open source has no finite consumer") }
    }
}

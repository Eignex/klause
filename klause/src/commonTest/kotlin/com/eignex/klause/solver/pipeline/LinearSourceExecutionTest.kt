package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.mpsMagnitudes
import com.eignex.klause.formats.mps.numericalFunctionSource
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.formats.mps.toQuadraticSourceProblem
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
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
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
            SemanticOverrides(feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.ZERO,
                relative = SemanticRational.of(BIG_ONE, bigIntOf(16)),
            )),
        ).source
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))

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
            SemanticOverrides(feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.ZERO,
                relative = SemanticRational.of(BIG_ONE, bigIntOf(23L)),
            )),
        ).numericalFunctionSource()
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(assertNotNull(source), ProblemSettings()), ExecutionOperation.SATISFY, FiniteEngine.FIXED,
        ))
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
        ).numericalFunctionSource()
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(assertNotNull(source), ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        ))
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
        val overrides = SemanticOverrides(feasibilityTolerance = SourceTolerance(
            absolute = SemanticRational.ZERO,
            relative = SemanticRational.of(BIG_ONE, bigIntOf(1000L)),
        ))
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "2", "1.073", "0.1", overrides)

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
            val overrides = SemanticOverrides(feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.ZERO,
                relative = SemanticRational.of(BIG_ONE, bigIntOf(100_000L)),
            ))
            val outcome = boundedPower(format, "0", "1", "-0.1", overrides)

            assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion, format.name)
        }
    }

    private fun boundedPower(
        format: SourceFormat,
        base: String,
        result: String,
        exponent: String,
        overrides: SemanticOverrides = SemanticOverrides(),
        nodes: Long = 40,
        upperBase: String = base,
    ): LinearSourceOutcome {
        val source = if (format == SourceFormat.LP) {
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
            ).numericalFunctionSource()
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
            ).numericalFunctionSource()
        }
        val operation = if (format == SourceFormat.LP) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(assertNotNull(source), ProblemSettings()), operation, FiniteEngine.FIXED,
        ))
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
        ).toQuadraticSourceProblem()
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(assertNotNull(source), ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        ))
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
    fun `a numerical function incumbent should expose only its declared coordinates`() {
        val source = Lp.parse(
            """
            Minimize
                n
            Subject To
            Bounds
                x = 1
                n = 1
            General Constraints
                n = POLY ( x ^ 2 )
            Generals
                x
            End
            """.trimIndent(),
        ).numericalFunctionSource()
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(assertNotNull(source), ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        ))
        val publications = ArrayList<SourceIncumbentPublication>()

        SourceSetup.execute(
            SourceExecutionRequest(invocation, polynomial = PolynomialTheoryParams(maximumWork = 100_000)),
            SourceExecutionCallbacks(onLinearIncumbent = publications::add),
        )

        val sample = publications.last().sample
        assertEquals(1, sample.numIntVars)
        assertEquals(1, sample.numRealVars)
    }

    @Test
    fun `numerical mixed MPS presolve should retain a tolerated integer equality`() {
        val preparation = prepareMixedMpsIntegerEquality(y = 9)

        assertFalse(assertNotNull(preparation.presolve).infeasible)
    }

    @Test
    fun `numerical mixed MPS presolve should refute an integer equality outside tolerance`() {
        val preparation = prepareMixedMpsIntegerEquality(y = 8)

        assertTrue(assertNotNull(preparation.presolve).infeasible)
    }

    @Test
    fun `numerical mixed MPS presolve should retain an equality within relative tolerance`() {
        val tolerance = SourceTolerance(relative = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000L)))

        val preparation = prepareMixedMpsIntegerEquality(y = 9, tolerance)

        assertFalse(assertNotNull(preparation.presolve).infeasible)
    }

    @Test
    fun `numerical mixed MPS presolve should refute an equality outside relative tolerance`() {
        val tolerance = SourceTolerance(relative = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000L)))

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
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.SATISFY, FiniteEngine.FIXED))
        val points = ArrayList<BigFraction>()

        SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(100)),
            SourceExecutionCallbacks(onLinearSourceIncumbent = { points += it.values.single() }))

        assertEquals(listOf(BigFraction.ZERO), points)
    }

    @Test
    fun `relative tolerance should enumerate the discrete projection once per accepted point`() {
        val tolerance = SourceTolerance(relative = SemanticRational.of(BIG_ONE, bigIntOf(2L)))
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
            SemanticOverrides(feasibilityTolerance = tolerance),
        ).toLinearSourceProblem())
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.ENUMERATE, FiniteEngine.FIXED))
        val points = ArrayList<BigFraction>()

        SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(100)),
            SourceExecutionCallbacks(onLinearSourceIncumbent = { points += it.values.single() }))

        assertEquals((-3L..2L).map(BigFraction::ofLong), points.sortedWith(BigFraction::compareTo))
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
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK))
        val shape = invocation.finiteShape()

        return FinitePipeline.prepare(FinitePipelineRequest(
            shape.problem, FiniteEngine.BACKTRACK, preparedPlan = shape.preparedPlan, numericalLp = true,
        ))
    }

    @Test
    fun `ordinary presolve should find a witness for scaled integer rows within absolute tolerance`() {
        fun tenth(numerator: Long) = SemanticRational.of(bigIntOf(numerator), bigIntOf(10))
        val variables = List(3) { id ->
            LinearSourceVariable("x" + id, true, SemanticRational.ZERO, SemanticRational.ofLong(10))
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
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()), ExecutionOperation.SATISFY, FiniteEngine.FIXED,
            ),
        )

        val config = PresolveConfig.parse("off,+lp-harvest")
        val result = SourceSetup.execute(SourceExecutionRequest(invocation, finiteRequest = { shape ->
            FiniteSolveRequest(
                shape, FiniteEngine.FIXED, config, true, false, ExecutionControl.Never,
                presolveBudget = PresolveBudget(8_000_000L), cores = 1, executionOptions = ExecutionOptions(),
                randomSeed = 1L, defaultArms = 1, lpConfig = LpConfig.AUTO,
                zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = NodeBudget(100),
                solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
            )
        }))

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.SATISFIABLE, outcome.conclusion)
        assertFalse(assertNotNull(outcome.incumbent).exact)
    }

    @Test
    fun `an integer tolerance envelope should solve when its LP projection underflows`() {
        val tiny = SemanticRational.of(BIG_ONE, parseBigInt("1" + "0".repeat(400)))
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", true, SemanticRational.ofLong(-1), SemanticRational.ONE)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, tiny)), lower = SemanticRational.ZERO)),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE))),
            SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous,
                feasibilityTolerance = SourceTolerance(SemanticRational.of(BIG_ONE, bigIntOf(10)))).resolve(),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED))

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(),
            presolveConfig = PresolveConfig.NONE))

        assertEquals(BigFraction.MINUS_ONE, assertNotNull(result.linearSource).incumbent?.objective)
    }

    @Test
    fun `finite companions should retain finite source completion when numerical funding is disabled`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ONE),
                LinearSourceVariable("r", false, SemanticRational.ZERO, SemanticRational.ONE)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ONE),
                LinearSourceTerm(1, SemanticRational.ONE)),
                lower = SemanticRational.of(BIG_ONE, bigIntOf(2)))),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE))),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED))
        assertIs<SourceProblemRoute.Finite>(invocation.route)

        val result = assertIs<SourceExecutionResult.Finite>(SourceSetup.execute(SourceExecutionRequest(invocation,
            ExecutionOptions(ExecutionOption.sourceLpWorkLimit(0)), presolveConfig = PresolveConfig.NONE)))

        assertEquals(LinearSourceConclusion.OPTIMAL, result.linearSource?.conclusion)
        assertEquals(BigFraction.ZERO, result.linearSource?.incumbent?.objective)
        val completed = assertIs<FiniteSolveOutcome.Completed>(result.result.outcome)
        assertEquals(0L, completed.stats.smt.completeSearchStages?.get("finiteNumericalCompanionOptimal"))
    }

    @Test
    fun `numerical MPS admits witness only repair for a continuous objective backing`() {
        val coefficient = assertNotNull(BigFraction.ofDouble(3e-9))
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ONE)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.of(coefficient.num, coefficient.den)))),
            SourceSemantics(SourceFormat.MPS, feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000)))).resolve(),
        )

        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED))

        assertTrue(invocation.requestsNumericalJointRepair)
        assertFalse(invocation.requestsFiniteNumericalCompanions)
    }

    @Test
    fun `linear source finite companions should consume checked numerical completion`() {
        for (sense in ObjectiveSense.entries) {
            val source = LinearSourceProblem(
                listOf(LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ONE),
                    LinearSourceVariable("r", false, SemanticRational.ZERO, SemanticRational.ONE)),
                listOf(LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ONE),
                    LinearSourceTerm(1, SemanticRational.ONE)),
                    lower = SemanticRational.of(BIG_ONE, bigIntOf(2)))),
                LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE),
                    LinearSourceTerm(1, SemanticRational.ONE)), sense = sense),
            )
            val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED,
                maximize = sense == ObjectiveSense.MAXIMIZE))

            val result = assertIs<SourceExecutionResult.Finite>(SourceSetup.execute(SourceExecutionRequest(
                invocation, ExecutionOptions(), presolveConfig = PresolveConfig.NONE)))

            assertEquals(LinearSourceConclusion.OPTIMAL, result.linearSource?.conclusion)
            val expected = if (sense == ObjectiveSense.MAXIMIZE) BigFraction.ofLong(2)
            else BigFraction.of(BIG_ONE, bigIntOf(2))
            assertEquals(expected, result.linearSource?.incumbent?.objective)
            val completed = assertIs<FiniteSolveOutcome.Completed>(result.result.outcome)
            assertEquals(1L, completed.stats.smt.completeSearchStages?.get("finiteNumericalCompanionOptimal"))
        }
    }

    @Test
    fun `nonzero numerical underflow should decline the linear source`() {
        val tiny = SemanticRational.of(BIG_ONE, parseBigInt("1" + "0".repeat(400)))
        for (tolerance in listOf(SourceTolerance(), SourceTolerance(
            absolute = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000)),
            relative = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000)),
        ))) {
            val source = LinearSourceProblem(
                listOf(LinearSourceVariable("x", false, SemanticRational.ZERO, SemanticRational.ONE)),
                listOf(LinearSourceRow(listOf(LinearSourceTerm(0, tiny)),
                    lower = SemanticRational.of(BIG_ONE, bigIntOf(10)))),
                LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE))),
                SourceSemantics(SourceFormat.MPS, feasibilityTolerance = tolerance).resolve(),
            )
            val invocation = SourceSetup.prepare(SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED,
            ))

            val result = SourceSetup.execute(SourceExecutionRequest(invocation,
                finiteRequest = { error("a wide source row cannot construct a finite consumer") }))

            assertEquals(SourceExecutionKind.LINEAR, SourceSetup.executionKind(invocation))
            assertEquals(TerminationReason.Unsupported, assertIs<SourceExecutionResult.Declined>(result).reason)
            assertEquals(LinearSourceConclusion.UNKNOWN, assertNotNull(result.linearSource).conclusion)
        }
    }

    @Test
    fun `an integral real backing should reconstruct an optimized original source point`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("z", false),
                LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ONE)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ONE),
                LinearSourceTerm(1, SemanticRational.ofLong(-3))),
                SemanticRational.ofLong(2), SemanticRational.ofLong(2))),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE)),
                sense = ObjectiveSense.MAXIMIZE),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
            maximize = true,
        ))

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, finiteRequest = { shape ->
            FiniteSolveRequest(
                shape, FiniteEngine.BACKTRACK, PresolveConfig(), false, false, ExecutionControl.Never,
                presolveBudget = null, cores = 1, executionOptions = ExecutionOptions(),
                randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.AUTO,
                zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                nodeBudget = NodeBudget(100),
                solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
            )
        }))

        val finite = assertIs<SourceExecutionResult.Finite>(result)
        val completed = assertIs<FiniteSolveOutcome.Completed>(finite.result.outcome)
        val outcome = assertNotNull(result.linearSource)
        val diagnostic = "native=${outcome.nativeConclusion}, source=${outcome.conclusion}, " +
            "nominal=${outcome.nominalSourceExact}, coverage=${outcome.claimsCoverTolerance}, " +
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
            listOf(LinearSourceVariable("n", true, SemanticRational.ZERO, SemanticRational.ofLong(2))),
            emptyList(), LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE)),
                sense = ObjectiveSense.MAXIMIZE),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
            maximize = true,
        ))

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, finiteRequest = { shape ->
            FiniteSolveRequest(
                shape, FiniteEngine.BACKTRACK, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                presolveBudget = null, cores = 1, executionOptions = ExecutionOptions(),
                randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.AUTO,
                zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                nodeBudget = NodeBudget(100),
                solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
            )
        }))

        val finite = assertIs<SourceExecutionResult.Finite>(result)
        val outcome = assertIs<FiniteSolveOutcome.Completed>(finite.result.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        assertTrue(outcome.stats.portfolio.arms.any { it.segments > 0L })
        assertEquals(LinearSourceConclusion.OPTIMAL, finite.linearSource?.conclusion)
        assertEquals(BigFraction.ofLong(2), finite.linearSource?.incumbent?.objective)
    }

    @Test
    fun `declining optional bound closure should retain open linear source execution`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true, SemanticRational.ZERO)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ONE)),
                upper = SemanticRational.ofLong(5))),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE)),
                sense = ObjectiveSense.MAXIMIZE),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
            maximize = true, boundCancellation = ExecutionControl { true },
        ))

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            finiteRequest = { error("declined closure installed finite execution") }))

        assertIs<SourceExecutionResult.Linear>(result)
        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ofLong(5), outcome.incumbent?.objective)
    }

    @Test
    fun `zero source tolerance should retain an exact one sided real optimum`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ofLong(10))),
                lower = SemanticRational.ONE)),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE))),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        ))

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, finiteRequest = { shape ->
            FiniteSolveRequest(
                shape, FiniteEngine.FIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                presolveBudget = null, cores = 1, executionOptions = ExecutionOptions(),
                randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.AUTO,
                zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
            )
        }))

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ofLong(10).reciprocal(), outcome.incumbent?.objective)
        assertEquals(listOf(BigFraction.ofLong(10).reciprocal()), outcome.incumbent?.values)
    }

    @Test
    fun `an extra exact source filter should remain separate from optimum permission`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ofLong(10))),
                lower = SemanticRational.ONE)),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE))),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        ))
        var checked = 0

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, finiteRequest = { shape ->
            FiniteSolveRequest(
                shape, FiniteEngine.FIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                presolveBudget = null, cores = 1, executionOptions = ExecutionOptions(),
                randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.AUTO,
                zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
                toleranceCheck = {
                    checked++
                    true
                },
            )
        }))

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
                LinearSourceVariable("n", true, SemanticRational.ofLong(3), SemanticRational.ofLong(3)),
                LinearSourceVariable("x", false),
            ),
            listOf(
                LinearSourceRow(
                    listOf(LinearSourceTerm(1, SemanticRational.ofLong(3))),
                    lower = SemanticRational.ONE,
                    upper = SemanticRational.ONE,
                )
            ),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            )
        )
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
                LinearSourceRow(
                    listOf(LinearSourceTerm(0, SemanticRational.ofLong(2))),
                    upper = SemanticRational.ofLong(7),
                ),
            ),
            LinearSourceObjective(
                listOf(LinearSourceTerm(0, SemanticRational.ONE)),
                SemanticRational.of(BIG_ONE, bigIntOf(10)),
                ObjectiveSense.MAXIMIZE,
            ),
            SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(),
            ).resolve(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.FIXED,
                maximize = true,
            ),
        )
        val points = mutableListOf<LinearSourceWitness>()
        val nativeValues = mutableListOf<SourceValue>()

        val result = assertIs<SourceExecutionResult.Linear>(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, finiteRequest = { error("open source has no finite consumer") }),
                SourceExecutionCallbacks(
                    onLinearSourceIncumbent = points::add,
                    onLinearIncumbent = { nativeValues += it.value },
                ),
            ),
        )

        val outcome = assertNotNull(result.linearSource)
        assertSame(source, invocation.source.originalSource)
        assertSame(source.objective, invocation.sourceLinearObjective)
        assertNull(invocation.sourceObjective)
        assertSame(source, assertNotNull(invocation.preparedPlan).originalSource)
        assertEquals(0, assertNotNull(invocation.preparedPlan).sourceRealCount)
        assertEquals(BigFraction.ofLong(10), outcome.objectiveScale)
        val native = assertNotNull(assertIs<OpenTheoryExecution.Optimize>(result.result).result.linearResult)
        assertEquals(BigFraction.ofLong(31), native.value)
        assertEquals(BigFraction.ofLong(31), assertIs<SourceValue.Rational>(nativeValues.last()).value)
        assertIs<SourceClaim.Optimal>(assertNotNull(native.terminal).claim)
        assertEquals(BigFraction.ofLong(31) * BigFraction.ofLong(10).reciprocal(), points.last().objective)
        assertEquals(points.last().objective, outcome.incumbent?.objective)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertTrue(outcome.claimsCoverTolerance)
    }

    @Test
    fun `a stopped source preparation should not construct a finite consumer or revive its scope`() {
        val source = LinearSourceProblem(listOf(LinearSourceVariable("n", true)), emptyList())
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
                cancellation = ExecutionControl { true },
            ),
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                finiteRequest = { error("stopped preparation constructed a finite consumer") },
            ),
        )

        assertIs<SourceExecutionResult.Declined>(result)
        assertNull(invocation.preparedPlan)
        assertSame(source.semantics, result.semantics)
    }

    @Test
    fun `binding another objective should reject without changing the original source plan`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE))),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.FIXED,
            ),
        )
        val plan = assertNotNull(invocation.preparedPlan)

        assertFailsWith<IllegalArgumentException> { plan.withObjective(LinearObjective(constant = 2)) }

        assertSame(source.objective, plan.sourceLinearObjective)
        assertSame(source, plan.originalSource)
    }

    @Test
    fun `finite preparation should preserve original source identity and fractional maximization`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true, SemanticRational.ZERO, SemanticRational.ofLong(3))),
            emptyList(),
            LinearSourceObjective(
                listOf(LinearSourceTerm(0, SemanticRational.of(BIG_ONE, bigIntOf(3)))),
                SemanticRational.of(BIG_ONE, bigIntOf(10)),
                ObjectiveSense.MAXIMIZE,
            ),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.FIXED,
                maximize = true,
            ),
        )
        val values = mutableListOf<LinearSourceWitness>()

        val result = assertIs<SourceExecutionResult.Finite>(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, finiteRequest = { shape ->
                    FiniteSolveRequest(
                        shape, FiniteEngine.FIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                        presolveBudget = null, cores = 1, executionOptions = ExecutionOptions.parse(emptyList()),
                        randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.OFF,
                        zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                        solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                        deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
                    )
                }),
                SourceExecutionCallbacks(onLinearSourceIncumbent = values::add),
            ),
        )

        val outcome = assertNotNull(result.linearSource)
        assertSame(source, outcome.source)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ofLong(11) * BigFraction.ofLong(10).reciprocal(), outcome.incumbent?.objective)
        assertEquals(outcome.incumbent?.objective, values.last().objective)
        assertEquals(BigFraction.ofLong(30), outcome.objectiveScale)
        assertEquals(
            FiniteSolveVerdict.OPTIMAL,
            assertIs<FiniteSolveOutcome.Completed>(result.result.outcome).verdict,
        )
    }

    @Test
    fun `retained source outcomes should survive a later stopped execution`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true)),
            emptyList(),
            semantics = SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(),
            ).resolve(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            ),
        )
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
            listOf(LinearSourceVariable("n", true)),
            emptyList(),
            semantics = SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(),
            ).resolve(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            ),
        )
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
            listOf(LinearSourceVariable("x", false, SemanticRational.ZERO, SemanticRational.ONE)),
            emptyList(),
            LinearSourceObjective(
                listOf(LinearSourceTerm(0, SemanticRational.of(BIG_ONE, bigIntOf(10)))),
                SemanticRational.of(bigIntOf(3), bigIntOf(10)),
            ),
            SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(
                    absolute = SemanticRational.of(BIG_ONE, bigIntOf(1_000_000)),
                )
            ).resolve(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.FIXED,
            )
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, finiteRequest = { shape ->
                FiniteSolveRequest(
                    shape, FiniteEngine.FIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                    presolveBudget = null, cores = 1, executionOptions = ExecutionOptions.parse(emptyList()),
                    randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.AUTO,
                    zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                    solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                    deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
                )
            })
        )

        val point = assertNotNull(assertNotNull(result.linearSource).incumbent)
        assertEquals(1, point.values.size)
        assertEquals(BigFraction.ZERO, point.values.single())
        assertEquals(BigFraction.ofLong(3) * BigFraction.ofLong(10).reciprocal(), point.objective)
        assertEquals(1, assertNotNull(invocation.preparedPlan).sourceRealCount)
        assertEquals(2, assertNotNull(invocation.preparedPlan).model?.numRealVars)
    }

    @Test
    fun `objective projection should not hide a refutation of exact source constraints`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false, SemanticRational.ofLong(2), SemanticRational.ONE)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.of(BIG_ONE, bigIntOf(10))))),
            SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(
                    absolute = SemanticRational.of(BIG_ONE, bigIntOf(1_000_000)),
                )
            ).resolve(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.FIXED,
            )
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, finiteRequest = { shape ->
                FiniteSolveRequest(
                    shape, FiniteEngine.FIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                    presolveBudget = null, cores = 1, executionOptions = ExecutionOptions.parse(emptyList()),
                    randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.AUTO,
                    zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                    solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                    deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
                )
            })
        )

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion)
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.nativeConclusion)
        assertTrue(outcome.nominalConstraintsExact)
        assertFalse(outcome.nominalSourceExact)
        assertTrue(outcome.claimsCoverTolerance)
        assertNull(outcome.incumbent)
    }

    @Test
    fun `an accepted point should not inherit optimality at a different private cost value`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false, SemanticRational.ZERO, SemanticRational.ONE)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE))),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.FIXED,
            )
        )
        val point = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(1.0, 0.0),
            exactReals = listOf(BigFraction.ONE, BigFraction.ZERO),
        )
        val native = OpenTheoryExecution.Optimize(
            OpenTheoryOptimum.Optimal(
                OpenTheoryAssignment.Sampled(point),
                BigFraction.ZERO,
                SolveStats.EMPTY,
            )
        )

        val result = executeLinearSource(SourceExecutionRequest(invocation), SourceExecutionCallbacks()) { _, _, _ ->
            SourceExecutionResult.Linear(invocation, native)
        }

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.nativeConclusion)
        assertEquals(LinearSourceConclusion.SATISFIABLE, outcome.conclusion)
        assertEquals(BigFraction.ONE, outcome.incumbent?.objective)
        assertSame(native, assertIs<SourceExecutionResult.Linear>(result).result)
    }

    @Test
    fun `exact integer indicators should retain their admitted numerical source execution`() {
        val source = LinearSourceProblem(
            listOf(
                LinearSourceVariable("guard", true, SemanticRational.ZERO, SemanticRational.ONE),
                LinearSourceVariable("x", false, SemanticRational.ZERO, SemanticRational.ofLong(2)),
            ),
            listOf(
                LinearSourceRow(
                    listOf(LinearSourceTerm(1, SemanticRational.ONE)),
                    lower = SemanticRational.ONE,
                    indicator = LinearSourceIndicator(0, true),
                )
            ),
            LinearSourceObjective(listOf(LinearSourceTerm(1, SemanticRational.ONE))),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.FIXED,
            )
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, finiteRequest = { shape ->
                FiniteSolveRequest(
                    shape, FiniteEngine.FIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                    presolveBudget = null, cores = 1, executionOptions = ExecutionOptions.parse(emptyList()),
                    randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.AUTO,
                    zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                    solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                    deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
                )
            })
        )

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ZERO, outcome.incumbent?.objective)
        assertEquals(2, assertNotNull(outcome.incumbent).values.size)
        assertSame(source, invocation.source.originalSource)
    }

    @Test
    fun `a finite execution stop should cover original source publication checks`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true, SemanticRational.ofLong(2), SemanticRational.ofLong(2))),
            emptyList(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            )
        )
        val points = mutableListOf<LinearSourceWitness>()

        val result = executeLinearSource(
            SourceExecutionRequest(invocation),
            SourceExecutionCallbacks(onLinearSourceIncumbent = points::add),
        ) { _, callbacks, bind ->
            assertNotNull(bind).invoke(ExecutionControl { true }, true)
            callbacks.finite.onSample(Sample(booleanArrayOf(), longArrayOf(2)))
            SourceExecutionResult.Declined(invocation, TerminationReason.Cancelled)
        }

        assertTrue(points.isEmpty())
        assertEquals(LinearSourceConclusion.UNKNOWN, assertNotNull(result.linearSource).conclusion)
        assertEquals(TerminationReason.Cancelled, assertIs<SourceExecutionResult.Declined>(result).reason)
    }

    @Test
    fun `an additional finite acceptance filter should not refute the whole original source`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false, SemanticRational.ZERO, SemanticRational.ONE)),
            emptyList(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            )
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, finiteRequest = { shape ->
                FiniteSolveRequest(
                    shape, FiniteEngine.FIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                    presolveBudget = null, cores = 1, executionOptions = ExecutionOptions.parse(emptyList()),
                    randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.AUTO,
                    zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                    solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                    deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
                    toleranceCheck = { false },
                )
            })
        )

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

        val native = assertIs<OpenTheoryExecution.Optimize>(assertIs<SourceExecutionResult.Linear>(result).result)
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
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED))

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(),
            presolveConfig = PresolveConfig.NONE))

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val witness = assertNotNull(outcome.incumbent)
        assertEquals(listOf(BigFraction.ONE, BigFraction.ofLong(5)), witness.values)
        assertFalse(witness.exact)
    }

    private fun openMpsResult(text: String): SourceExecutionResult {
        val source = checkNotNull(Mps.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
            .toLinearSourceProblem())
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED))
        return SourceSetup.execute(SourceExecutionRequest(invocation,
            finiteRequest = { error("an open source has no finite consumer") }))
    }
}

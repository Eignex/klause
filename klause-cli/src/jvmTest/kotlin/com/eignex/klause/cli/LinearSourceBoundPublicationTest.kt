package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.linearSourceSolvable
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import org.junit.BeforeClass
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs

@RunWith(Parameterized::class)
class LinearSourceBoundPublicationTest(private val sense: ObjectiveSense) {
    companion object {
        @JvmStatic
        @BeforeClass
        fun initializeSolver() {
            LinearSourceBoundPublicationTest(ObjectiveSense.MINIMIZE)
                .`finite output should publish a nominal bound in original objective units`()
        }

        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun senses(): List<ObjectiveSense> = ObjectiveSense.entries
    }

    @Test
    fun `an absolute envelope should publish its accepted set bound without a second tolerance band`() {
        val slack = BigFraction.ofLong(10_000_000).reciprocal()
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ONE),
                LinearSourceVariable("r", false, SemanticRational.ONE, SemanticRational.ofLong(2))),
            emptyList(), LinearSourceObjective(listOf(LinearSourceTerm(1, SemanticRational.ONE)), sense = sense),
            SourceSemantics(SourceFormat.MPS, feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(slack.num, slack.den))).resolve(),
        )
        val context = RunContext(
            CliOptions(
                engine = "mixed",
                parallel = 1,
                statistics = true,
                presolve = "off",
                sourceOptions = SourceOptions(linearToleranceEnvelope = true),
            ),
        )
        val solvable = linearSourceSolvable(SourceAttachment(source, ProblemSettings()), context, { "point" })
        val collected = mutableMapOf<String, String>()
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) {
                collected.putAll(pairs)
            }
        }

        SolveCore.solve(solvable, context, output)

        val expected = if (sense == ObjectiveSense.MINIMIZE) BigFraction.ONE - slack
        else BigFraction.ofLong(2) + slack
        assertEquals(expected.toString(), collected["nativeAcceptedObjectiveBound"])
        assertEquals("absolute-tolerance-envelope", collected["nativeAcceptedObjectiveBoundScope"])
        assertEquals("true", collected["nativeAcceptedObjectiveBoundCoversTolerance"])
        assertFalse("nativeNominalObjectiveBound" in collected)
    }

    @Test
    fun `finite output should publish a nominal bound in original objective units`() {
        val third = SemanticRational.of(BIG_ONE, bigIntOf(3))
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ONE),
                LinearSourceVariable("r", false, SemanticRational.ZERO, SemanticRational.ONE)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ONE),
                LinearSourceTerm(1, SemanticRational.ONE)),
                lower = SemanticRational.of(BIG_ONE, bigIntOf(2)))),
            LinearSourceObjective(listOf(LinearSourceTerm(0, third), LinearSourceTerm(1, third)),
                SemanticRational.of(BIG_ONE, bigIntOf(10)), sense),
        )
        val context = RunContext(
            CliOptions(
                engine = "mixed",
                parallel = 1,
                statistics = true,
                presolve = "off",
            ),
        )
        val solvable = linearSourceSolvable(SourceAttachment(source, ProblemSettings()), context, { "point" })
        val collected = mutableMapOf<String, String>()
        var captured: SourceExecutionResult? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onLinearSourceResult(result: SourceExecutionResult) {
                captured = result
            }
            override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) {
                collected.putAll(pairs)
            }
        }

        SolveCore.solve(solvable, context, output)

        assertIs<SourceExecutionResult.Finite>(captured)
        assertEquals(if (sense == ObjectiveSense.MINIMIZE) "4/15" else "23/30",
            collected["nativeNominalObjectiveBound"])
        assertEquals(if (sense == ObjectiveSense.MINIMIZE) "lower" else "upper",
            collected["nativeNominalObjectiveBoundDirection"])
        assertEquals("false", collected["nativeNominalObjectiveBoundStrict"])
        assertEquals("nominal-source", collected["nativeNominalObjectiveBoundScope"])
        assertEquals("true", collected["nativeNominalObjectiveBoundCoversTolerance"])
    }
}

package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.util.numbers.BigFraction
import org.junit.BeforeClass
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

@RunWith(Parameterized::class)
class LinearSourceBoundPublicationTest(private val sense: ObjectiveSense) {
    companion object {
        @JvmStatic
        @BeforeClass
        fun initializeSolver() {
            LinearSourceBoundPublicationTest(ObjectiveSense.MINIMIZE)
                .`finite output should publish its bound in original objective units`()
        }

        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun senses(): List<ObjectiveSense> = ObjectiveSense.entries
    }

    @Test
    fun `an absolute envelope should publish its accepted set bound without a second tolerance band`() {
        val slack = BigFraction.ofLong(10_000_000).reciprocal()
        val source = File.createTempFile("linear-source-envelope", ".mps").apply {
            writeText(
                """
                OBJSENSE
                 $sense
                ROWS
                 N COST
                COLUMNS
                 M0 'MARKER' 'INTORG'
                 x COST 0
                 M1 'MARKER' 'INTEND'
                 r COST 1
                BOUNDS
                 UP B x 1
                 LO B r 1
                 UP B r 2
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }
        val context = RunContext(
            CliOptions(
                engine = "mixed",
                parallel = 1,
                statistics = true,
                presolve = "off",
                semanticOverrides = SemanticOverrides(
                    feasibilityTolerance = SourceTolerance(absolute = SemanticRational.of(slack.num, slack.den)),
                ),
                sourceOptions = SourceOptions(linearToleranceEnvelope = true),
            ),
        )
        val solvable = MpsMode.newSession().load(source.absolutePath, context)
        val collected = mutableMapOf<String, String>()
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) {
                collected.putAll(pairs)
            }
        }

        SolveCore.solve(solvable, context, output)

        val expected = if (sense == ObjectiveSense.MINIMIZE) BigFraction.ONE - slack
        else BigFraction.ofLong(2) + slack
        assertEquals(expected.toString(), collected["nativeObjectiveBound"])
        assertEquals("absolute-tolerance-envelope", collected["nativeObjectiveBoundScope"])
    }

    @Test
    fun `finite output should publish its bound in original objective units`() {
        val source = File.createTempFile("linear-source-bound", ".mps").apply {
            writeText(
                """
                OBJSENSE
                 $sense
                ROWS
                 N COST
                 G R
                COLUMNS
                 M0 'MARKER' 'INTORG'
                 x COST 0.3 R 1
                 M1 'MARKER' 'INTEND'
                 r COST 0.3 R 1
                RHS
                 RHS COST -0.1 R 0.5
                BOUNDS
                 UP B x 1
                 UP B r 1
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }
        val context = RunContext(
            CliOptions(
                engine = "mixed",
                parallel = 1,
                statistics = true,
                presolve = "off",
                exact = true,
            ),
        )
        val solvable = MpsMode.newSession().load(source.absolutePath, context)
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
        assertEquals(if (sense == ObjectiveSense.MINIMIZE) "1/4" else "7/10",
            collected["nativeObjectiveBound"])
        assertEquals(if (sense == ObjectiveSense.MINIMIZE) "lower" else "upper",
            collected["nativeObjectiveBoundDirection"])
        assertEquals("false", collected["nativeObjectiveBoundStrict"])
        assertEquals("source", collected["nativeObjectiveBoundScope"])
    }
}

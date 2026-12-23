package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.LinearSourceOutput
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class LinearSourceAttributionTest(
    private val maximize: Boolean,
    private val statistics: Boolean,
    private val accepted: Boolean,
    private val parallel: Int,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "maximize={0}, statistics={1}, accepted={2}, parallel={3}")
        fun cases(): List<Array<Any>> = listOf(
            arrayOf(false, true, true, 1),
            arrayOf(true, true, true, 1),
            arrayOf(false, false, true, 1),
            arrayOf(false, true, false, 1),
            arrayOf(false, true, true, 2),
            arrayOf(true, true, true, 2),
        )
    }

    @Test
    fun `finite source attribution should follow accepted publication in original units`() {
        val source = File.createTempFile("linear-source-attribution", ".mps").apply {
            writeText(
                "OBJSENSE\n ${if (maximize) "MAX" else "MIN"}\nROWS\n N COST\nCOLUMNS\n" +
                    " M0 'MARKER' 'INTORG'\n n COST 0.3\n M1 'MARKER' 'INTEND'\n" +
                    "RHS\n RHS COST -0.1\nBOUNDS\n LO B n 1\n UP B n 2\nENDATA\n",
            )
            deleteOnExit()
        }
        val context = RunContext(
            CliOptions(
                engine = "cp",
                exact = true,
                parallel = this@LinearSourceAttributionTest.parallel,
                statistics = this@LinearSourceAttributionTest.statistics,
                randomSeed = 17L,
                presolve = "off",
                lp = "off",
                engineParams = listOf("arms=$parallel", "node-limit=32"),
            ),
        )
        val solvable = MpsMode.newSession().load(source.absolutePath, context)
        val points = mutableListOf<BigFraction>()
        val attributed = mutableListOf<BigFraction>()
        var retained: SourceExecutionResult? = null
        val output = object : ForwardingOutput(LinearSourceOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                points += assertIs<SourceValue.Rational>(objective).value
                return accepted
            }

            override fun onImprovement(arm: String, objective: BigFraction, elapsedMs: Long) {
                assertTrue(arm.isNotBlank())
                assertTrue(elapsedMs >= 0L)
                assertEquals(points.last(), objective)
                attributed += objective
            }

            override fun onLinearSourceResult(result: SourceExecutionResult) {
                retained = result
            }
            override fun onComplete(verdict: Verdict) = Unit
            override fun onStatistics(stats: SolveStats, solveTimeMs: Long, solutions: Long) = Unit
        }

        SolveCore.solve(solvable, context, output)

        assertIs<SourceExecutionResult.Finite>(retained)
        assertTrue(points.isNotEmpty())
        assertEquals(if (statistics && accepted) points.distinct() else emptyList(), attributed)
        assertTrue(points.all {
            it == BigFraction.ofLong(2) * BigFraction.ofLong(5).reciprocal() ||
                it == BigFraction.ofLong(7) * BigFraction.ofLong(10).reciprocal()
        })
    }
}

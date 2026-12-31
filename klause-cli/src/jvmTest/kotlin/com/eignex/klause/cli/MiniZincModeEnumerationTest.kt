package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MiniZincMode
import org.junit.BeforeClass
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals

@RunWith(Parameterized::class)
class MiniZincModeEnumerationTest(
    private val engine: String,
    private val all: Boolean,
    private val cap: Int?,
) {
    companion object {
        private const val MODEL =
            "var 0..2: k :: output_var; var 0..2: j :: output_var; constraint int_le(k,j); solve satisfy;"

        @JvmStatic
        @BeforeClass
        fun initializeSolver() {
            val source = sourceFile(".fzn", MODEL)
            val context = RunContext(
                CliOptions(
                    engine = "fixed",
                    parallel = 1,
                    allSolutions = true,
                ),
            )
            val session = MiniZincMode.newSession()
            val solvable = session.load(source.absolutePath, context)
            captureStdout { SolveCore.solve(solvable, context, session.output(context)) }
        }

        @JvmStatic
        @Parameterized.Parameters(name = "{0} all={1} cap={2}")
        fun modes(): List<Array<Any?>> = listOf("fixed", "cp", "mixed", "ls", "alns").flatMap { engine ->
            listOf(
                false to null,
                false to 1,
                true to 1,
                false to 2,
                true to 2,
                false to 6,
                false to 8,
                true to null,
            ).map { (all, cap) ->
                arrayOf(engine, all, cap)
            }
        }
    }

    @Test
    fun `finite enumeration should list the requested assignments and mark only exhaustion`() {
        val source = sourceFile(".fzn", MODEL)
        val context = RunContext(
            CliOptions(
                engine = this@MiniZincModeEnumerationTest.engine,
                allSolutions = all,
                solutionCap = cap?.toLong(),
                parallel = 1,
                randomSeed = 17,
            ),
        )
        val session = MiniZincMode.newSession()
        val solvable = session.load(source.absolutePath, context)

        val out = captureStdout { SolveCore.solve(solvable, context, session.output(context)) }

        val expectedSolutions = when {
            cap != null -> minOf(cap, 6)
            all -> 6
            else -> 1
        }
        val expectedComplete = (all && cap == null) || (cap != null && cap > 6)
        assertEquals(expectedSolutions, out.lines().count { it == "----------" }, out)
        assertEquals(expectedComplete, "==========" in out.lines(), out)
    }
}

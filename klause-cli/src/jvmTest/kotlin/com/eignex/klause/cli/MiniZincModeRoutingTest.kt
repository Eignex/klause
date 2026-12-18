package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.cliInvocationStats
import com.eignex.klause.cli.mode.MiniZincMode
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.solver.result.SolveStats
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class MiniZincModeRoutingTest(
    private val engine: String,
    private val enumerate: Boolean,
    private val sourceText: String,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun sources(): List<Array<Any>> = listOf(
            arrayOf("cp", false, "var int: n; var int: m; var float: r; constraint int2float(n,r); " +
                "constraint int_lin_le([2,3],[n,m],4); " +
                "constraint int_lin_le([-3,-2],[n,m],0); " +
                "constraint int_lin_le([1,-1],[n,m],1); solve satisfy;"),
            arrayOf("ls", true, "var 0.0..2.0: x; constraint float_le(x,1.0); solve satisfy;"),
        )
    }

    @Test
    fun `loading should retain actual routing telemetry`() {
        val source = File.createTempFile("flatzinc-routing", ".fzn").apply { writeText(sourceText) }
        try {
            val context = RunContext(
                CliOptions(
                    engine = this@MiniZincModeRoutingTest.engine,
                    allSolutions = enumerate,
                    semanticOverrides = SemanticOverrides(
                        undeclaredIntegers = BoundsOverride(BoundOverride.Open, BoundOverride.Open),
                    ),
                ),
            )

            val solvable = MiniZincMode.newSession().load(source.absolutePath, context)
            val pairs = cliInvocationStats(context, solvable.rendering).pairs(SolveStats.EMPTY).toMap()

            assertNotNull(solvable.sourceInvocation)
            assertNotNull(pairs["frontendRoutingOutcome"])
            assertEquals(solvable.routingElapsedMs.toString(), pairs["frontendRoutingMs"])
            if (engine == "cp") {
                val stats = solvable.routingLpStats
                assertTrue(
                    stats.standalonePasses.sum + stats.componentPasses.sum > 0.0,
                    "No routing LP work: standalone=${stats.standalonePasses.sum}, " +
                        "component=${stats.componentPasses.sum}",
                )
            } else {
                val original = solvable.sourceInvocation.source.originalSource as com.eignex.klause.ir.Problem
                assertEquals(1, original.numRealVars)
            }
        } finally {
            source.delete()
        }
    }
}

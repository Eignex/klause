package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

@RunWith(Parameterized::class)
class SmtLibModeSetupTest(private val engine: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun engines(): List<String> = listOf("cp", "ls", "alns", "mixed")
    }

    @Test
    fun `product preparation should retain original objective units on its selected source plan`() {
        val file = sourceFile(
            ".smt2",
            "(declare-const i Int) (declare-const j Int) (assert (<= 1 i 2)) " +
                "(assert (= j (+ i 1))) (assert (<= (* i j) 6)) " +
                "(maximize (+ 7 (* 2 i))) (check-sat)",
        )
        val context = RunContext(CliOptions(engine = this@SmtLibModeSetupTest.engine))

        val solvable = SmtLibMode.newSession().load(file.absolutePath, context)

        val invocation = solvable.invocation
        val sample = Sample(BooleanArray(0), longArrayOf(2, 3, 6))
        assertEquals(-11L, assertNotNull(invocation.finiteObjective).evaluateLong(sample))
        assertEquals(true, invocation.maximizeSourceObjective)
        val finite = assertIs<Solvable.Finite>(solvable)
        assertEquals(BigFraction.ofLong(11), assertNotNull(finite.exactObjectiveValue)(sample))
    }
}

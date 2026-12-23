package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.solution.Sample
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertSame

@RunWith(Parameterized::class)
class SmtLibModeSetupTest(private val engine: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun engines(): List<String> = listOf("cp", "ls", "alns", "mixed")
    }

    @Test
    fun `product preparation should retain original objective units on its selected source plan`() {
        val file = File.createTempFile("smt-source-setup", ".smt2").apply {
            writeText(
                "(declare-const i Int) (declare-const j Int) (assert (<= 1 i 2)) " +
                    "(assert (= j (+ i 1))) (assert (<= (* i j) 6)) " +
                    "(maximize (+ 7 (* 2 i))) (check-sat)",
            )
        }
        val context = RunContext(CliOptions(engine = this@SmtLibModeSetupTest.engine))

        val solvable = try {
            SmtLibMode.newSession().load(file.absolutePath, context)
        } finally {
            file.delete()
        }

        val invocation = assertNotNull(solvable.finiteShape.sourceInvocation)
        val plan = solvable.finiteShape.preparedPlan
        val sample = Sample(BooleanArray(0), longArrayOf(2, 3, 6))
        assertSame(invocation, solvable.sourceInvocation)
        assertSame(invocation.finiteShape(), solvable.finiteShape)
        assertSame(invocation.preparedPlan, plan)
        assertSame(assertNotNull(plan.componentPlan), solvable.finiteShape.componentPlan)
        assertEquals(11L, assertNotNull(plan.objective).evaluateLong(sample))
        assertEquals(-11L, assertNotNull(solvable.linearObjective).evaluateLong(sample))
        assertEquals(true, plan.maximize)
        assertEquals(11L, assertNotNull(solvable.objectiveValue)(sample))
    }
}

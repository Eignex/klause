package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.presolveAllowanceInitialized
import com.eignex.klause.cli.config.presolveBudget
import com.eignex.klause.cli.config.routingCancellation
import com.eignex.klause.cli.config.routingPreparationCancellation
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class CliModePresolveTest {
    @Test
    fun `comparison folding should publish a complete FlatZinc assignment satisfying both reifications`() {
        val output = solveSource(
            ".fzn",
            """
            var 0..1: x :: output_var;
            var 0..1: y :: output_var;
            var bool: b :: output_var;
            var bool: c :: output_var;
            constraint int_eq_reif(x, 1, b);
            constraint int_eq_reif(y, 1, c);
            constraint bool_clause([b, c], []);
            solve satisfy;
            """.trimIndent(),
            "--presolve", "conservative", "-r", "3", "-p", "1",
        )

        val values = Regex("(?m)^(x|y|b|c) = (0|1|false|true);$").findAll(output)
            .associate { it.groupValues[1] to it.groupValues[2] }
        assertEquals(setOf("x", "y", "b", "c"), values.keys, output)
        assertEquals(values["x"] == "1", values["b"] == "true", output)
        assertEquals(values["y"] == "1", values["c"] == "true", output)
        assertTrue(values["b"] == "true" || values["c"] == "true", output)
        assertEquals(1, output.lines().count { it == "----------" }, output)
    }

    @Test
    fun `the presolve dry run should report an open model instead of solving it`() {
        val smt = sourceFile(
            ".smt2",
            "(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n" +
                "(assert (<= (+ (* 2 x) (* 4 y)) 7))\n(check-sat)\n",
        )

        var out = ""
        val err = captureStderr {
            out = captureStdout { runCli(arrayOf("--param", "dry-run-presolve=true", smt.absolutePath)) }
        }

        assertMentions(
            err, "presolve dry-run:", "open columns: 2 of 2", "presolveInvocation_SOURCE_", "presolveUnattributedWork=",
        )
        assertTrue("sat" !in out, out)
    }

    @Test
    fun `routing and source preparation should share one explicit presolve work limit`() {
        val context = RunContext(CliOptions(engineParams = listOf("presolve-work-limit=100")))
        assertFalse(context.routingCancellation()())
        val shared = context.presolveBudget
        assertTrue(shared.isBounded)
        assertEquals(100L, shared.allowance)

        shared.charge(shared.allowance)
        val (cancel, budget) = SolveCore.presolveAllowance(context, ExecutionControl.Never)
        assertSame(shared, budget)
        assertTrue(cancel())
    }

    @Test
    fun `automatic presolve budget should stay unbounded regardless of time limit`() {
        val context = RunContext(CliOptions(timeLimitMs = 60_000L))
        assertFalse(context.routingCancellation()())
        assertTrue(context.presolveAllowanceInitialized)
        assertFalse(context.presolveBudget.isBounded)

        val (cancel, budget) = SolveCore.presolveAllowance(context, ExecutionControl.Never)
        assertFalse(cancel())
        assertFalse(budget.isBounded)
    }

    @Test
    fun `disabled routing proof should leave explicit presolve allowance for preparation`() {
        val context = RunContext(
            CliOptions(engineParams = listOf("open-bound-proof=false", "presolve-work-limit=500")),
        )
        assertTrue(context.routingCancellation()())
        assertTrue(context.routingCancellation()())
        assertFalse(context.presolveAllowanceInitialized)

        val (cancel, budget) = SolveCore.presolveAllowance(context, ExecutionControl.Never)
        assertFalse(cancel())
        assertEquals(500L, budget.remaining())
    }

    @Test
    fun `exhausted optional routing allowance should retain SMT complete admission`() {
        val source = sourceFile(
            ".smt2",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (<= (+ (* 2 x) (* 3 y)) 1)) (check-sat)",
        )
        val context = RunContext(CliOptions(engineParams = listOf("presolve-work-limit=1")))

        val loaded = SmtLibMode.newSession().load(source.absolutePath, context)

        val pipeline = assertIs<Solvable.ExactSource>(loaded)
        assertEquals(ProblemPipeline.EXACT_LIRA, pipeline.invocation.theoryPipeline)
        assertTrue(context.routingCancellation()())
        assertFalse(context.routingPreparationCancellation().control())
    }

    @Test
    fun `required admission should retain routing charges after optional exhaustion`() {
        val context = RunContext(CliOptions(engineParams = listOf("presolve-work-limit=1")))
        val optional = context.routingCancellation()
        val required = context.routingPreparationCancellation().control
        val budget = checkNotNull(context.presolveBudget)

        required.charge(2)

        assertTrue(optional())
        assertFalse(required())
        assertSame(optional.accounting, required.accounting)
        assertEquals(2L, budget.spent())
    }

    @Test
    fun `required routing admission should retain the containing deadline`() {
        val context = RunContext(
            CliOptions(engineParams = listOf("open-bound-proof=false"), timeLimitMs = 0L),
        )

        val stop = context.routingPreparationCancellation().control

        assertTrue(stop())
        assertFalse(context.presolveAllowanceInitialized)
    }
}

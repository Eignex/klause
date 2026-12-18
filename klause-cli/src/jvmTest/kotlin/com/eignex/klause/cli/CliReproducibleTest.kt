package com.eignex.klause.cli

import com.eignex.klause.util.ExecutionControl
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CliReproducibleTest {
    @Test
    fun `reproducible mode should disable presolve elapsed ceiling and decouple presolve work from time limit`() {
        val shortOpts = CommonOptions().apply {
            reproducible = true
            timeLimitMs = 1_000L
        }
        val longOpts = CommonOptions().apply {
            reproducible = true
            timeLimitMs = 60_000L
        }

        val shortBudget = assertNotNull(shortOpts.sharedPresolveBudget())
        val longBudget = assertNotNull(longOpts.sharedPresolveBudget())
        assertTrue(shortOpts.presolveTimeCancellation === ExecutionControl.Never)
        assertEquals(shortBudget.allowance, longBudget.allowance)
        shortOpts.deadlineAtMs = nowMillis() + 5_000L
        assertNull(shortOpts.invocationCancellation().deadline())
    }

    @Test
    fun `reproducible mode should reject parallel lanes and conflicting reproducible engine param`() {
        val fzn = File.createTempFile("clirepro-err", ".fzn").apply {
            writeText("var 1..3: x;\nconstraint int_lt(x, 3);\nsolve satisfy;\n")
            deleteOnExit()
        }
        var parallelCode = -1
        val parallelErr = captureStderr {
            parallelCode = runCli(arrayOf("--reproducible", "-p", "2", fzn.absolutePath))
        }
        assertEquals(2, parallelCode, parallelErr)
        assertTrue("one core" in parallelErr, parallelErr)

        val conflict = CommonOptions().apply {
            reproducible = true
            engineParams += "reproducible=false"
        }
        assertFailsWith<CliUsageException> { conflict.effectiveEngineParams() }
    }

    @Test
    fun `reproducible solve should emit component signatures and match across different time limits`() {
        val fzn = File.createTempFile("clirepro-opt", ".fzn").apply {
            writeText(
                "var 1..4: x1 :: output_var;\n" +
                    "var 1..4: x2 :: output_var;\n" +
                    "var 1..4: x3 :: output_var;\n" +
                    "var 0..20: obj;\n" +
                    "constraint int_ne(x1, x2);\n" +
                    "constraint int_ne(x2, x3);\n" +
                    "constraint int_ne(x1, x3);\n" +
                    "constraint int_lin_eq([1, 2, 3, -1], [x1, x2, x3, obj], 0);\n" +
                    "solve minimize obj;\n",
            )
            deleteOnExit()
        }

        fun statsFor(timeLimitMs: Long): Map<String, String> {
            val out = captureStdout {
                assertEquals(
                    0,
                    runCli(
                        arrayOf(
                            "--reproducible", "-s", "-r", "7", "-t", "$timeLimitMs",
                            "--param", "node-limit=500", fzn.absolutePath,
                        ),
                    ),
                )
            }
            return out.lines()
                .filter { it.startsWith("%%%mzn-stat: ") }
                .associate { line ->
                    val entry = line.removePrefix("%%%mzn-stat: ")
                    entry.substringBefore('=') to entry.substringAfter('=')
                }
        }

        val shortStats = statsFor(5_000L)
        val longStats = statsFor(60_000L)

        assertNotNull(shortStats["presolvedModelSignature"])
        assertNotNull(shortStats["presolveOutcomesSignature"])
        assertNotNull(shortStats["presolveChargesSignature"])
        assertEquals(shortStats["presolvedModelSignature"], longStats["presolvedModelSignature"])
        assertEquals(shortStats["presolveOutcomesSignature"], longStats["presolveOutcomesSignature"])
        assertEquals(shortStats["presolveChargesSignature"], longStats["presolveChargesSignature"])
        assertEquals(shortStats["nodes"], longStats["nodes"])
        assertFalse(shortStats["presolvedModelSignature"].isNullOrBlank())
    }
}

package com.eignex.klause.cli

import com.eignex.klause.cli.output.WitnessValue
import com.eignex.klause.cli.output.parseDimacsWitness
import com.eignex.klause.cli.output.parseFlatZincWitness
import com.eignex.klause.cli.output.parseKeyValueWitness
import com.eignex.klause.cli.output.parseOpbWitness
import com.eignex.klause.cli.output.parseWcnfWitness
import com.eignex.klause.cli.output.parseXcspWitness
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class StructuredOutputTest {
    @Test
    fun `witness decoders extract typed assignments across formats`() {
        assertEquals(
            listOf("1" to WitnessValue.Bool(true), "2" to WitnessValue.Bool(false)),
            parseDimacsWitness("v 1 -2 0").assignments,
        )
        assertEquals(
            listOf("x1" to WitnessValue.Bool(true), "x2" to WitnessValue.Bool(false)),
            parseOpbWitness("v x1 -x2").assignments,
        )
        assertEquals(
            listOf("1" to WitnessValue.Bool(true), "2" to WitnessValue.Bool(false), "3" to WitnessValue.Bool(true)),
            parseWcnfWitness("v 101").assignments,
        )
        val xcsp = "v <instantiation> <list> a b </list> <values> 2 3 </values> </instantiation>"
        assertEquals(
            listOf("a" to WitnessValue.IntVal(2L), "b" to WitnessValue.IntVal(3L)),
            parseXcspWitness(xcsp).assignments,
        )
        assertEquals(
            listOf("x" to WitnessValue.Number("1.5"), "y" to WitnessValue.IntVal(2L)),
            parseKeyValueWitness("v x=1.5 y=2").assignments,
        )
        val fzn = parseFlatZincWitness(
            "x = 4;\nb = true;\nq = array1d(1..3, [1, 2, 3]);\n----------\n",
        )
        assertEquals(
            listOf(
                "x" to WitnessValue.IntVal(4L),
                "b" to WitnessValue.Bool(true),
                "q" to WitnessValue.ArrayVal(
                    listOf(WitnessValue.IntVal(1L), WitnessValue.IntVal(2L), WitnessValue.IntVal(3L)),
                ),
            ),
            fzn.assignments,
        )
    }

    @Test
    fun `json output emits a clean structured object for flatzinc optimization with statistics`() {
        val fzn = File.createTempFile("json-opt", ".fzn").apply {
            writeText(
                "var 1..4: x :: output_var;\n" +
                    "var 1..4: y :: output_var;\n" +
                    "constraint int_ne(x, y);\n" +
                    "constraint int_lin_le([1, 1], [x, y], 5);\n" +
                    "solve maximize x;\n",
            )
            deleteOnExit()
        }
        var code = -1
        val out = captureStdout {
            code = runCli(arrayOf("-o", "json", "-s", "-e", "cp", fzn.absolutePath))
        }.trim()

        assertEquals(0, code)
        assertTrue(out.startsWith("{") && out.endsWith("}"), out)
        assertTrue("\"format\": \"minizinc\"" in out, out)
        assertTrue("\"status\": \"optimal\"" in out, out)
        assertTrue("\"objective\": 4" in out, out)
        assertTrue("\"x\": 4" in out, out)
        assertTrue("\"y\": 1" in out, out)
        assertTrue("\"statistics\": {" in out, out)
        assertTrue("\"solveTime\":" in out, out)
        assertFalse("----------" in out, out)
        assertFalse("%%%klause-arm:" in out, out)
    }

    @Test
    fun `json output emits clean json without comment lines for mps sources`() {
        val mps = File.createTempFile("json-mps", ".mps").apply {
            writeText(
                "NAME          TINY\n" +
                    "ROWS\n" +
                    " N  OBJ\n" +
                    " L  C1\n" +
                    "COLUMNS\n" +
                    "    X1        OBJ                 -1\n" +
                    "    X1        C1                   1\n" +
                    "RHS\n" +
                    "    RHS1      C1                   3\n" +
                    "BOUNDS\n" +
                    " LO BND       X1                   0\n" +
                    "ENDATA\n",
            )
            deleteOnExit()
        }
        var code = -1
        val out = captureStdout {
            code = runCli(arrayOf("--output", "json", mps.absolutePath))
        }.trim()

        assertEquals(0, code)
        assertTrue(out.startsWith("{") && out.endsWith("}"), out)
        assertFalse("c numericalSemantics=" in out, out)
        assertFalse("c optimalityTolerance=" in out, out)
        assertTrue("\"format\": \"mps\"" in out, out)
        assertTrue("\"status\": \"optimal\"" in out, out)
        assertTrue("\"objective\": -3" in out, out)
        assertTrue("\"X1\": 3" in out, out)
    }

    @Test
    fun `json output returns solutions array when enumerating with -a`() {
        val fzn = File.createTempFile("json-enum", ".fzn").apply {
            writeText("var 1..2: x :: output_var;\nsolve satisfy;\n")
            deleteOnExit()
        }
        var code = -1
        val out = captureStdout {
            code = runCli(arrayOf("-o", "json", "-a", fzn.absolutePath))
        }.trim()

        assertEquals(0, code)
        assertTrue("\"status\": \"satisfiable\"" in out, out)
        assertTrue("\"solutions\": [" in out, out)
        assertTrue("\"x\": 1" in out, out)
        assertTrue("\"x\": 2" in out, out)
    }

    @Test
    fun `human output and plain alias render readable assignments and multi-solution blocks`() {
        val cnf = File.createTempFile("human-sat", ".cnf").apply {
            writeText("p cnf 2 2\n1 0\n-2 0\n")
            deleteOnExit()
        }
        var code = -1
        val out = captureStdout {
            code = runCli(arrayOf("--output", "human", cnf.absolutePath))
        }

        assertEquals(0, code)
        assertTrue("status: satisfiable" in out, out)
        assertTrue("1 = true" in out, out)
        assertTrue("2 = false" in out, out)
        assertFalse("s SATISFIABLE" in out, out)

        val fzn = File.createTempFile("plain-enum", ".fzn").apply {
            writeText("var 1..2: x :: output_var;\nsolve satisfy;\n")
            deleteOnExit()
        }
        val plainOut = captureStdout {
            assertEquals(0, runCli(arrayOf("-o", "plain", "-a", fzn.absolutePath)))
        }
        assertTrue("status: satisfiable (2 solutions)" in plainOut, plainOut)
        assertTrue("solution 1:" in plainOut, plainOut)
        assertTrue("solution 2:" in plainOut, plainOut)
    }

    @Test
    fun `status output and quiet alias omit variable assignments`() {
        val fzn = File.createTempFile("status-opt", ".fzn").apply {
            writeText("var 1..5: x :: output_var;\nsolve maximize x;\n")
            deleteOnExit()
        }
        for (mode in listOf("status", "quiet")) {
            var code = -1
            val out = captureStdout {
                code = runCli(arrayOf("-o", mode, fzn.absolutePath))
            }
            assertEquals(0, code, mode)
            assertTrue("status: optimal" in out, out)
            assertTrue("objective: 5" in out, out)
            assertFalse("x = " in out, out)
        }
    }

    @Test
    fun `json output reports the source semantics of an exact solve`() {
        val fzn = File.createTempFile("json-exact", ".fzn").apply {
            writeText("var 1..5: x :: output_var;\nsolve maximize x;\n")
            deleteOnExit()
        }
        val out = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-o", "json", "-e", "cp", fzn.absolutePath)))
        }.trim()

        assertTrue(out.startsWith("{") && out.endsWith("}"), out)
        assertTrue("\"status\": \"optimal\"" in out, out)
        assertTrue("\"sourceSemantics\": {" in out, out)
        assertTrue("\"absolute-tolerance\": 0" in out, out)
        assertTrue("\"relative-optimality-tolerance\": 0" in out, out)
    }

    @Test
    fun `every structured output reports overridden declaration bounds beside the verdict`() {
        val fzn = File.createTempFile("bounds-override", ".fzn").apply {
            writeText(
                "var int: x :: output_var;\n" +
                    "constraint int_le(5, x);\n" +
                    "solve satisfy;\n",
            )
            deleteOnExit()
        }
        val expected = mapOf(
            "json" to listOf(""""status": "unsatisfiable"""", """"unbounded-int-hi": 3"""),
            "human" to listOf("status: unsatisfiable", "source-semantics: ", "unbounded-int-hi=3"),
            "status" to listOf("status: unsatisfiable", "source-semantics: ", "unbounded-int-hi=3"),
        )
        for ((mode, fragments) in expected) {
            val out = captureStdout {
                assertEquals(
                    0,
                    runCli(arrayOf("--unbounded-int-lo", "0", "--unbounded-int-hi", "3", "-o", mode, fzn.absolutePath)),
                )
            }
            for (fragment in fragments) assertTrue(fragment in out, "$mode: $out")
        }
    }

    @Test
    fun `structured outputs omit source semantics without overrides`() {
        val fzn = File.createTempFile("no-override", ".fzn").apply {
            writeText("var 1..2: x :: output_var;\nsolve satisfy;\n")
            deleteOnExit()
        }
        for (mode in listOf("json", "human", "status")) {
            val out = captureStdout { assertEquals(0, runCli(arrayOf("-o", mode, fzn.absolutePath))) }

            assertFalse("sourceSemantics" in out || "source-semantics" in out, "$mode: $out")
        }
    }

    @Test
    fun `invalid output mode and non-auto output on smtlib scripts exit two`() {
        val cnf = File.createTempFile("bad-out", ".cnf").apply {
            writeText("p cnf 1 1\n1 0\n")
            deleteOnExit()
        }
        var badCode = -1
        val badErr = captureStderr { badCode = runCli(arrayOf("-o", "yaml", cnf.absolutePath)) }
        assertEquals(2, badCode, badErr)
        assertTrue("--output" in badErr, badErr)

        val smt = File.createTempFile("smt-out", ".smt2").apply {
            writeText("(declare-const b Bool)(assert b)(check-sat)")
            deleteOnExit()
        }
        var smtCode = -1
        val smtErr = captureStderr { smtCode = runCli(arrayOf("-o", "json", smt.absolutePath)) }
        assertEquals(2, smtCode, smtErr)
        assertTrue("SMT-LIB" in smtErr, smtErr)
    }
}

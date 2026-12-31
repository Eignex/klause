package com.eignex.klause.cli

import com.eignex.klause.cli.config.OutputFormat
import com.eignex.klause.cli.output.StructuredOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.WitnessValue
import com.eignex.klause.cli.output.parseDimacsWitness
import com.eignex.klause.cli.output.parseFlatZincWitness
import com.eignex.klause.cli.output.parseKeyValueWitness
import com.eignex.klause.cli.output.parseOpbWitness
import com.eignex.klause.cli.output.parseWcnfWitness
import com.eignex.klause.cli.output.parseXcspWitness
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
        val fzn = sourceFile(
            ".fzn",
            "var 1..4: x :: output_var;\n" +
                "var 1..4: y :: output_var;\n" +
                "constraint int_ne(x, y);\n" +
                "constraint int_lin_le([1, 1], [x, y], 5);\n" +
                "solve maximize x;\n",
        )
        val out = acceptedCli("-o", "json", "-s", "-e", "cp", fzn.absolutePath).trim()

        assertTrue(out.startsWith("{") && out.endsWith("}"), out)
        assertMentions(
            out,
            """"format": "minizinc"""", """"status": "optimal"""", """"objective": 4""", """"x": 4""", """"y": 1""",
            """"statistics": {""", """"solveTime":""",
        )
        assertFalse("----------" in out, out)
        assertFalse("%%%klause-arm:" in out, out)
    }

    @Test
    fun `json output emits clean json without comment lines for mps sources`() {
        val mps = sourceFile(
            ".mps",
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
        val out = acceptedCli("--output", "json", mps.absolutePath).trim()

        assertTrue(out.startsWith("{") && out.endsWith("}"), out)
        assertFalse("c numericalSemantics=" in out, out)
        assertFalse("c optimalityTolerance=" in out, out)
        assertMentions(out, """"format": "mps"""", """"status": "optimal"""", """"objective": -3""", """"X1": 3""")
    }

    @Test
    fun `json output returns solutions array when enumerating with -a`() {
        val fzn = sourceFile(".fzn", "var 1..2: x :: output_var;\nsolve satisfy;\n")
        val out = acceptedCli("-o", "json", "-a", fzn.absolutePath).trim()

        assertMentions(out, """"status": "satisfiable"""", """"solutions": [""", """"x": 1""", """"x": 2""")
    }

    @Test
    fun `human output and plain alias render readable assignments and multi-solution blocks`() {
        val out = solveSource(".cnf", "p cnf 2 2\n1 0\n-2 0\n", "--output", "human")

        assertMentions(out, "status: satisfiable", "1 = true", "2 = false")
        assertFalse("s SATISFIABLE" in out, out)

        val plainOut = solveSource(".fzn", "var 1..2: x :: output_var;\nsolve satisfy;\n", "-o", "plain", "-a")
        assertMentions(plainOut, "status: satisfiable (2 solutions)", "solution 1:", "solution 2:")
    }

    @Test
    fun `status output and quiet alias omit variable assignments`() {
        val fzn = sourceFile(".fzn", "var 1..5: x :: output_var;\nsolve maximize x;\n")
        for (mode in listOf("status", "quiet")) {
            val out = acceptedCli("-o", mode, fzn.absolutePath)
            assertMentions(out, "status: optimal", "objective: 5")
            assertFalse("x = " in out, out)
        }
    }

    @Test
    fun `json output reports the source semantics of an exact solve`() {
        val out = solveSource(
            ".fzn",
            "var 1..5: x :: output_var;\nsolve maximize x;\n",
            "--exact", "-o", "json", "-e", "cp",
        ).trim()

        assertTrue(out.startsWith("{") && out.endsWith("}"), out)
        assertMentions(out, """"status": "optimal"""", """"sourceSemantics": {""", """"absolute-tolerance": 0""")
    }

    @Test
    fun `invalid output mode and non-auto output on smtlib scripts exit two`() {
        val cnf = sourceFile(".cnf", "p cnf 1 1\n1 0\n")
        val badErr = refusedCli("-o", "yaml", cnf.absolutePath)
        assertTrue("--output" in badErr, badErr)

        val smt = sourceFile(".smt2", "(declare-const b Bool)(assert b)(check-sat)")
        val smtErr = refusedCli("-o", "json", smt.absolutePath)
        assertTrue("SMT-LIB" in smtErr, smtErr)
    }

    @Test
    fun `status output does not retain rendered solutions while enumerating`() {
        var emitted: String? = null
        val output = StructuredOutput(
            formatName = "dimacs",
            outputFormat = OutputFormat.STATUS,
            parseWitness = ::parseDimacsWitness,
            enumerate = true,
            expectStatistics = false,
            emit = { emitted = it },
        )

        repeat(10) { index -> output.onSolution("v ${index + 1} 0", null) }
        output.onComplete(Verdict.SATISFIABLE)

        assertEquals(0, output.retainedSolutionCount)
        assertEquals("status: satisfiable", emitted)
    }

    @Test
    fun `structured output preserves equals signs in mps column names`() {
        assertEquals(
            listOf(
                "X=Y" to WitnessValue.IntVal(2L),
                "A=B=C" to WitnessValue.Number("1.5"),
                "=Z" to WitnessValue.IntVal(3L),
            ),
            parseKeyValueWitness("v X=Y=2 A=B=C=1.5 =Z=3").assignments,
        )

        val mps = sourceFile(
            ".mps",
            """
            |NAME          EQCOL
            |ROWS
            | N  OBJ
            | L  C1
            |COLUMNS
            |    X=Y       OBJ                 -1
            |    X=Y       C1                   1
            |RHS
            |    RHS1      C1                   2
            |BOUNDS
            | LO BND       X=Y                  0
            |ENDATA
            """.trimMargin() + "\n",
        )
        val json = acceptedCli("--output", "json", mps.absolutePath).trim()
        assertMentions(json, """"status": "optimal"""", """"objective": -2""", """"X=Y": 2""")
        assertFalse(""""X": "Y=2"""" in json, json)

        val human = acceptedCli("--output", "human", mps.absolutePath).trim()
        assertMentions(human, "status: optimal", "objective: -2", "X=Y = 2")
        assertFalse("X = Y=2" in human, human)
    }

    private val semanticModes = listOf(
        listOf("json", """"status": "unsatisfiable"""", "sourceSemantics", """"unbounded-int-hi": 3"""),
        listOf("human", "status: unsatisfiable", "source-semantics", "unbounded-int-hi=3"),
        listOf("status", "status: unsatisfiable", "source-semantics", "unbounded-int-hi=3"),
    )

    @Test
    fun `overridden declaration bounds are reported beside the verdict`() {
        val fzn = sourceFile(".fzn", "var int: x :: output_var; constraint int_eq(x, 5); solve satisfy;")
        for ((mode, status, label, upperBound) in semanticModes) {
            val out = acceptedCli("--unbounded-int-hi", "3", "-o", mode, fzn.absolutePath)
            assertMentions(out, status, label, upperBound)
        }
    }

    @Test
    fun `source semantics are omitted without overrides`() {
        val fzn = sourceFile(".fzn", "var int: x :: output_var; constraint int_eq(x, 5); solve satisfy;")
        for ((mode, _, label, _) in semanticModes) {
            val out = acceptedCli("-o", mode, fzn.absolutePath)
            assertFalse(label in out, out)
        }
    }
}

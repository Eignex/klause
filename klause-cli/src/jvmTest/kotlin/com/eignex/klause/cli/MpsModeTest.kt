package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.mode.LinearSourceOutput
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.executionKind
import org.junit.BeforeClass
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class MpsModeTest {
    companion object {
        @JvmStatic
        @BeforeClass
        fun initializeSolver() {
            val arguments = MpsModeTest().pinnedCoreArguments("--exact", "-s")
            captureStdout { runCli(arguments) }
        }
    }

    @Test
    fun `a numerical MPS power with an inactive semiinteger exponent should optimize its constant value`() {
        val output = solveSource(
            ".mps",
            powerSource("LO B degree 1.25", "SI B degree 1.75"),
            "-p", "1", "--param", "node-limit=100",
        )

        assertPrints(output, "s OPTIMUM FOUND", "o 1")
    }

    @Test
    fun `an exact MPS power should use a fixed real exponent`() {
        val output = solveSource(
            ".mps",
            powerSource("FX B degree 2"),
            "--exact", "-p", "1", "--param", "node-limit=20",
        )

        assertPrints(output, "s OPTIMUM FOUND", "o 4")
    }

    @Test
    fun `a finite decimal optimum should not be reported unbounded under either certification policy`() {
        val source = "ROWS\n N COST\n L R\nCOLUMNS\n X COST -1 R 0.1\n Y COST 0 R 1\nRHS\n RHS R 0.3\nENDATA\n"
        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = solveSource(".mps", source, "-e", "cp", "-p", "1", "--param", "node-limit=1000", *flags)

            assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        }
    }

    @Test
    fun `the default portfolio should decide a scaled tolerance row under the selected certification policy`() {
        val source = "ROWS\n N COST\n G R\nCOLUMNS\n M0 MARKER INTORG\n Y COST 1 R 1\n M1 MARKER INTEND\n" +
            " X COST 1 R 3e10\nRHS\n RHS R 10000001000\nBOUNDS\n UP B X 0.3333333333333333\n" +
            " UP B Y 1\nENDATA\n"
        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = solveSource(".mps", source, "-p", "1", *flags)

            assertTrue((if (exact) "s UNSATISFIABLE" else "s OPTIMUM FOUND") in text.lines(), text)
        }
    }

    @Test
    fun `an empty MPS row should respect the selected feasibility tolerance`() {
        val source = "ROWS\n N COST\n G R\nCOLUMNS\n X COST 0\nRHS\n RHS R 0.00000005\nENDATA\n"
        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = solveSource(".mps", source, "-e", "cp", "-p", "1", *flags)

            assertTrue((if (exact) "s UNSATISFIABLE" else "s OPTIMUM FOUND") in text.lines(), text)
            if (!exact) assertTrue(text.lines().any { it.startsWith("v X=") }, text)
        }
    }

    @Test
    fun `a numerical MPS leaf should refute separated source tolerance bands`() {
        val text = toleranceBandLeaf("1.000000125", "0.999999875")

        assertTrue("s UNSATISFIABLE" in text.lines(), text)
    }

    @Test
    fun `an exact MPS leaf should refute overlapping numerical tolerance bands`() {
        val text = toleranceBandLeaf("1.000000075", "0.999999925", exact = true)

        assertTrue("s UNSATISFIABLE" in text.lines(), text)
    }

    private fun toleranceBandLeaf(
        lower: String,
        upper: String,
        exact: Boolean = false,
        optimize: Boolean = false,
        mixedRows: Boolean = false,
    ): String {
        val costRow = if (optimize) " N COST\n" else ""
        val costTerm = if (optimize) " R COST 1\n" else ""
        val integerTerms = if (mixedRows) "FLOOR 1 CEILING 1" else "FLOOR 0"
        val fixedInteger = if (mixedRows) 0 else 1
        val tolerance = if (exact) arrayOf("--exact") else arrayOf(
            "--source-absolute-tolerance", "1e-7", "--source-relative-tolerance", "0",
            "--source-tolerance-envelope", "false",
        )
        return solveSource(
            ".mps",
            "ROWS\n$costRow G FLOOR\n L CEILING\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I $integerTerms\n" +
                " M1 'MARKER' 'INTEND'\n R FLOOR 1 CEILING 1\n$costTerm" +
                "RHS\n RHS FLOOR $lower CEILING $upper\nBOUNDS\n FX B I $fixedInteger\nENDATA\n",
            "-e", "cp", "-p", "1", "--param", "bt-arm=first-fail",
            "--param", "arms=1", "--param", "node-limit=100", *tolerance,
        )
    }

    @Test
    fun `configured tolerance should retain a completed numerical optimum`() {
        val text = solveSource(
            ".mps",
            "ROWS\n N COST\nCOLUMNS\n X COST 1\nBOUNDS\n LO B X 1\nENDATA\n",
            "-e", "cp", "-p", "1", "--source-absolute-tolerance", "1", "--source-relative-tolerance", "0",
        )

        assertPrints(text, "s OPTIMUM FOUND", "o 1")
        assertEquals(1.0, text.lines().single { it.startsWith("v ") }.substringAfter("X=").toDouble())
        assertTrue("c optimizationStatus=attained-optimum" in text.lines(), text)
    }

    @Test
    fun `a pinned core worker should report unsupported numerical integer costs as a configuration error`() {
        val arguments = pinnedCoreArguments(
            "--source-absolute-tolerance", "0.0000001", "--source-relative-tolerance", "0.000000001",
        )
        var code = -1
        var output = ""
        val error = captureStderr { output = captureStdout { code = runCli(arguments) } }

        assertEquals(2, code, error)
        assertTrue("core-guided" in error && "exact feasibility" in error, error)
        assertFalse(output.lineSequence().any { it.startsWith("s ") }, output)
    }

    @Test
    fun `a pinned core worker should solve exact integer costs with closed bounds`() {
        val arguments = pinnedCoreArguments("--exact", "-s")

        val text = acceptedCli(*arguments)

        val lines = text.lines()
        assertTrue("s OPTIMUM FOUND" in lines, text)
        assertTrue("o 2" in lines, text)
        val queries = lines.firstOrNull { it.startsWith("c nativeCoreQueryCount=") }
        assertTrue((queries?.substringAfter('=')?.toLongOrNull() ?: 0L) > 0L, text)
    }

    private fun pinnedCoreArguments(vararg flags: String): Array<String> =
        finiteOptimumArguments("--presolve", "off", "--param", "arms=1", "--param", "bt-arm=core-guided", *flags)

    private fun finiteOptimumArguments(vararg flags: String): Array<String> {
        val source = sourceFile(
            ".mps",
            "OBJSENSE\n MAX\nROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                " I COST 1\n M1 'MARKER' 'INTEND'\nBOUNDS\n LI B I 0\n UI B I 2\nENDATA\n",
        )
        return arrayOf("-e", "cp", "-p", "1", "--param", "node-limit=100", *flags, source.absolutePath)
    }

    @Test
    fun `open MPS indicator regions should retain their optimum under the exact policy`() {
        val text = solveSource(
            ".mps",
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                " I COST 0\n M1 'MARKER' 'INTEND'\n X COST 1 R 1\nRHS\n RHS R 2\n" +
                "BOUNDS\n LI B I 0\n LO B X 0\nINDICATORS\n IF R I 0\nENDATA\n",
            "-s", "-p", "1", "--exact",
        )

        assertPrints(
            text, "s OPTIMUM FOUND", "o 0", "c frontendRoutingOutcome=open", "c reportedBackend=linear-authority",
        )
        assertFalse("declaredTheoryRoute=" in text, text)
    }

    @Test
    fun `underflow should follow the selected MPS numeric authority`() {
        val source = sourceFile(
            ".mps",
            "ROWS\n N COST\n G R\nCOLUMNS\n X COST 1 R 1e-400\n" +
                "RHS\n RHS R 0.1\nBOUNDS\n UP B X 1\nENDATA\n",
        )
        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val loaded = MpsMode.newSession().load(
                source.absolutePath,
                RunContext(
                    CliOptions(
                        exact = exact,
                        sourceOptions = SourceOptions(smallCoefficient = SemanticRational.ZERO),
                    ),
                ),
            )
            val text = acceptedCli("-s", "-p", "1", "--source-small-coefficient", "0", *flags, source.absolutePath)

            val invocation = assertIs<SourceRendering.LinearSource>(loaded.rendering).invocation
            val kind = if (exact) SourceExecutionKind.LINEAR else SourceExecutionKind.FINITE
            val verdict = if (exact) "s UNKNOWN" else "s UNSATISFIABLE"
            assertEquals(kind, invocation.executionKind)
            assertPrints(text, verdict, "c solvePipeline=linear-source")
            assertFalse("declaredTheoryRoute=" in text, text)
            assertFalse(text.lines().any { it.startsWith("v ") }, text)
        }
    }

    @Test
    fun `mixed MPS presolve should keep a witness for an empty row within absolute tolerance`() {
        val text = solveSource(
            ".mps",
            "ROWS\n N COST\n E EMPTY\n G FLOOR\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1\n" +
                " M1 'MARKER' 'INTEND'\n R FLOOR 1\nRHS\n B EMPTY 5e-8\nBOUNDS\n FX B X 10\n" +
                " UP B R 1\nENDATA\n",
            "-e", "cp", "-p", "1",
        )

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue(text.lines().any { it.startsWith("v X=10 R=") }, text)
    }

    @Test
    fun `an infeasible constant MPS row should retain numerical refutation under either policy`() {
        val source = "ROWS\n N COST\n G R\nCOLUMNS\n X COST 0\nRHS\n RHS R 1\n" +
            "BOUNDS\n FR B X\nENDATA\n"
        for (flags in listOf(emptyArray(), arrayOf("--exact"))) {
            val text = solveSource(".mps", source, "-e", "cp", "-p", "1", *flags)

            assertTrue("s UNSATISFIABLE" in text.lines(), text)
            assertFalse(text.lines().any { it.startsWith("v ") }, text)
        }
    }

    @Test
    fun `fixed MPS indicators should retain numerical bound closure under either certification policy`() {
        val source = sourceFile(
            ".mps",
            "ROWS\n N COST\n L R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                " I COST 0\n X COST 1 R 1\n M1 'MARKER' 'INTEND'\nRHS\n RHS R 2\n" +
                "BOUNDS\n FX B I 1\n LI B X 0\nINDICATORS\n IF R I 1\nENDATA\n",
        )
        for (exact in listOf(false, true)) {
            val loaded = MpsMode.newSession().load(source.absolutePath, RunContext(CliOptions(exact = exact)))
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = acceptedCli("-e", "cp", "-p", "1", *flags, source.absolutePath)

            val invocation = assertIs<SourceRendering.LinearSource>(loaded.rendering).invocation
            assertEquals(SourceExecutionKind.FINITE, invocation.executionKind)
            assertPrints(text, "s OPTIMUM FOUND", "o 0")
        }
    }

    @Test
    fun `continuous MPS heuristic workers should retain numerical completion under either policy`() {
        val source = sourceFile(".mps", "ROWS\n N COST\nCOLUMNS\n X COST 1\nBOUNDS\n UP B X 1\nENDATA\n")
        for ((engine, flags) in listOf("ls" to emptyArray(), "alns" to arrayOf("--exact"))) {
            val loaded = MpsMode.newSession().load(
                source.absolutePath,
                RunContext(CliOptions(exact = flags.isNotEmpty())),
            )
            val text = acceptedCli(
                "-s", "-e", engine, "-p", "1", "--param", "node-limit=100", *flags, source.absolutePath,
            )

            val invocation = assertIs<SourceRendering.LinearSource>(loaded.rendering).invocation
            assertEquals(SourceExecutionKind.FINITE, invocation.executionKind)
            assertTrue("s SATISFIABLE" in text.lines(), text)
            assertEquals(0.0, text.lines().single { it.startsWith("v ") }.substringAfter("X=").toDouble())
            assertFalse("exact-neighborhood" in text, text)
            assertFalse("declaredTheoryRoute=" in text, text)
        }
    }

    @Test
    fun `a ranged MPS row between multiples of its common factor should refute free integers`() {
        val text = solveSource(
            ".mps",
            """
            ROWS
             N COST
             G R
            COLUMNS
             M0 'MARKER' 'INTORG'
             I R 3
             J R -3
             M1 'MARKER' 'INTEND'
            RHS
             RHS R 1
            RANGES
             RNG R 1
            BOUNDS
             FR B I
             FR B J
            ENDATA
            """.trimIndent(),
            "-e", "cp", "-p", "1", "--param", "node-limit=20",
        )

        assertTrue("s UNSATISFIABLE" in text.lines(), text)
    }

    @Test
    fun `a numerical optimum should print decimals and its measured violation`() {
        val text = solveSource(
            ".mps",
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R -0.1\n" +
                " M1 'MARKER' 'INTEND'\n X COST 0.1 R 1\nRHS\n RHS R 0.2\n" +
                "BOUNDS\n LI B I 0\n UI B I 1\n LO B X 0.1\nENDATA\n",
            "-e", "cp", "-p", "1",
        )

        assertPrints(text, "s OPTIMUM FOUND", "c MPS source tolerance witness")
        assertTrue("optimizationStatus=attained-optimum" in text, text)
        assertFalse("exact original MPS source witness" in text, text)
    }

    @Test
    fun `a mixed optimum should be proved on the source rows and printed in decimals`() {
        val text = solveSource(
            ".mps",
            """
            ROWS
             N COST
             G R
            COLUMNS
             M0 'MARKER' 'INTORG'
             x COST 1 R 1
             M1 'MARKER' 'INTEND'
             y COST 3 R 0.1
            RHS
             RHS R 2.05
            BOUNDS
             UP B x 10
             UP B y 10
            ENDATA
            """.trimIndent(),
            "-p", "1",
        )

        val lines = text.lines()
        assertTrue("s OPTIMUM FOUND" in lines, text)
        assertEquals(3.0, lines.last { it.startsWith("o ") }.substringAfter("o ").toDouble(), 1e-9)
        assertTrue(lines.last { it.startsWith("v ") }.startsWith("v x=3 "), text)
        assertTrue(lines.filter { it.startsWith("o ") || it.startsWith("v ") }.none { '/' in it }, text)
    }

    @Test
    fun `binary64 numerals over integers should keep the points their decimals admit`() {
        val text = solveSource(
            ".mps",
            """
            ROWS
             N COST
             E R
             G S
            COLUMNS
             M0 'MARKER' 'INTORG'
             X COST 1 R 0.9
             X S 1
             Y R -1
             M1 'MARKER' 'INTEND'
            RHS
             RHS S 1
            BOUNDS
             UP B X 20
             UP B Y 20
            ENDATA
            """.trimIndent(),
            "-p", "1",
        )

        assertPrints(text, "s OPTIMUM FOUND", "v X=10 Y=9")
    }

    @Test
    fun `default tolerance should print the binary64 optimum of a large row with a source violation warning`() {
        val text = solveSource(
            ".mps",
            "ROWS\n N COST\n G R\nCOLUMNS\n X COST 1 R 3e10\nRHS\n RHS R 1e10\nBOUNDS\n UP B X 1\nENDATA\n",
            "-e", "cp", "-p", "1",
        )

        assertTrue("v X=${1.0 / 3.0}" in text.lines(), text)
        assertTrue(text.lines().any { it.startsWith("c warning: source violation 5.551115123125783E-7 ") }, text)
        assertFalse("exact original MPS source witness" in text, text)
    }

    @Test
    fun `a tolerance witness should print the exponents of only the rows that miss beyond the absolute tolerance`() {
        val text = solveSource(
            ".mps",
            "ROWS\n N COST\n G R\n L S\nCOLUMNS\n X COST 1 R 3e10 S 3e10\n" +
                "RHS\n RHS R 1e10 S 2e10\nBOUNDS\n UP B X 1\nENDATA\n",
            "-e", "cp", "-p", "1",
        )

        val scale = "c feasibilityRowScale={\"schema\":\"mps-row-scale-v1\",\"base\":2,\"exponents\":{\"R\":-35}}"
        assertEquals(listOf(scale), text.lines().filter { it.startsWith("c feasibilityRowScale=") }, text)
    }

    @Test
    fun `inactive big M rows should polish to unscaled declared feasibility tolerance`() {
        val mps = """
            NAME EGOUT_MINI
            ROWS
             N COST
             E N1
             E N2
             E N3
             L U1
             L U2
            COLUMNS
             MARK 'MARKER' 'INTORG'
             I1 COST 18.57 U1 -117.04
             I2 COST 8.45 U2 -117.04
             MARK 'MARKER' 'INTEND'
             F1S COST 0.979 N1 1
             F1 COST 0.034 N1 1
             F1 N3 -1 U1 1
             F2S COST 0.914 N2 1
             F2 COST 0.016 N2 1
             F2 N3 -1 U2 1
            RHS
             RHS N1 2.45
             RHS N2 0.61
            BOUNDS
             UP B I1 1
             UP B I2 1
            ENDATA
        """.trimIndent() + "\n"

        val text = solveSource(".mps", mps, "-e", "cp", "-p", "1")

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue(text.lines().none { it.startsWith("c feasibilityRowScale=") }, text)
        assertTrue(text.lines().none { it.startsWith("c warning:") }, text)
    }

    @Test
    fun `numerical CP and LS completion should retain the configured MPS source guarantee`() {
        val source = "ROWS\n N COST\n G R\nCOLUMNS\n X COST 1 R 3\nRHS\n RHS R 1\n" +
            "BOUNDS\n UP B X 1\nENDATA\n"
        for (exact in listOf(false, true)) {
            for (engine in listOf("cp", "ls")) {
                val flags = if (exact) arrayOf("--exact") else emptyArray()
                val text = solveSource(
                    ".mps", source,
                    "-s", "-e", engine, "-p", "1", "--param", "node-limit=100", *flags,
                )

                assertTrue(
                    if (engine == "cp") {
                        "s OPTIMUM FOUND" in text.lines()
                    } else {
                        "s SATISFIABLE" in text.lines()
                    },
                    "exact=$exact engine=$engine\n$text",
                )
                assertTrue(
                    if (exact) {
                        "exact original MPS source witness" in text
                    } else {
                        "MPS source tolerance witness" in text
                    },
                    "exact=$exact engine=$engine\n$text",
                )
                if (exact) assertTrue("v X=1/3" in text.lines(), text)
                if (engine == "cp" && !exact) {
                    assertTrue("optimizationStatus=attained-optimum" in text, text)
                }
                if (engine == "ls") assertFalse("optimizationStatus=" in text, text)
                assertFalse("exact-neighborhood" in text, text)
                assertFalse("declaredTheoryRoute=" in text, text)
            }
        }
    }

    @Test
    fun `joint decimal indicators should refute their enabled source`() {
        val source = "ROWS\n N COST\n G A\n L B\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 0\n" +
            " M1 'MARKER' 'INTEND'\n X A 1 B 1\nRHS\n RHS A 0.2 B 0.1\n" +
            "BOUNDS\n FX BN I 1\n LO BN X 0\n UP BN X 1\n" +
            "INDICATORS\n IF A I 1\n IF B I 1\nENDATA\n"

        for (flags in listOf(emptyArray(), arrayOf("--exact"))) {
            val text = solveSource(".mps", source, "-e", "cp", "-p", "1", *flags)

            assertTrue("s UNSATISFIABLE" in text.lines(), text)
        }
    }

    @Test
    fun `pure continuous objectives should attain fractional optima in either direction`() {
        for ((sense, expected) in listOf("MIN" to "1/3", "MAX" to "2/3")) {
            val text = solveSource(
                ".mps",
                "NAME T\nOBJSENSE\n $sense\nROWS\n N COST\n G LOWER\n L UPPER\n" +
                    "COLUMNS\n X COST 1 LOWER 3\n X UPPER 3\nRHS\n RHS LOWER 1 UPPER 2\n" +
                    "BOUNDS\n FR B X\nENDATA\n",
                "--exact", "-e", "cp", "-p", "1",
            )

            assertPrints(text, "o $expected", "v X=$expected", "s OPTIMUM FOUND")
        }
    }

    @Test
    fun `exact cp solve should complete an open mps model across a small lp work quantum`() {
        val mps = """
            NAME T
            OBJSENSE
             MIN
            ROWS
             N COST
             G LOWER
             L UPPER
            COLUMNS
             X COST 1 LOWER 3
             X UPPER 3
            RHS
             RHS LOWER 1 UPPER 2
            BOUNDS
             FR B X
            ENDATA
        """.trimIndent() + "\n"
        val text = solveSource(
            ".mps",
            mps,
            "--exact", "-e", "cp", "-p", "1", "--tune", "lp.source-lp-work-quantum=1",
        )

        assertPrints(text, "o 1/3", "v X=1/3", "s OPTIMUM FOUND")
    }

    @Test
    fun `unfunded numerical local search should decline before publishing a source point`() {
        val text = solveSource(
            ".mps",
            "NAME T\nROWS\n N COST\n G R\nCOLUMNS\n" +
                " M0 'MARKER' 'INTORG'\n I R -1\n M1 'MARKER' 'INTEND'\n" +
                " X COST 0.5 R 1\nBOUNDS\n LI B I 3\n LO B X 3\nENDATA\n",
            "-e", "ls", "--param", "node-limit=100", "--param", "max-flips=1", "--param", "source-lp-work-limit=0",
        )

        assertTrue("s UNKNOWN" in text.lines(), text)
        assertFalse(text.lines().any { it.startsWith("v ") }, text)
        assertFalse(text.lines().any { it.startsWith("o ") }, text)
        assertFalse("s OPTIMUM FOUND" in text.lines(), text)
    }

    @Test
    fun `decimal cancellation should supersede a rounded refutation`() {
        val text = solveSource(
            ".mps",
            "ROWS\n E R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R 0\n" +
                " M1 'MARKER' 'INTEND'\n X R 10000000000000000\n X R 1\n X R -10000000000000000\n" +
                "RHS\n RHS R 1\nBOUNDS\n FX B I 0\n FR B X\nENDATA\n",
            "-e", "fixed", "-p", "1",
        )

        assertPrints(text, "s SATISFIABLE", "v I=0 X=1")
    }

    @Test
    fun `constant source objectives should retain attained optimum semantics`() {
        val text = solveSource(".mps", "ROWS\n N COST\n E R\nRHS\n RHS R 0 COST 0.3\nENDATA\n", "-e", "cp", "-p", "1")

        assertPrints(text, "s OPTIMUM FOUND", "o -0.3")
    }

    @Test
    fun `an unbounded model should stay unbounded under a loose optimality gap`() {
        val text = looseGap("ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1 R 1\n" +
            " M1 'MARKER' 'INTEND'\n X COST -1 R 1\nRHS\n RHS R 1\nBOUNDS\n UP B I 3\nENDATA\n")

        assertTrue("s UNBOUNDED" in text.lines(), text)
    }

    @Test
    fun `an infeasible model should stay infeasible under a loose optimality gap`() {
        val text = looseGap("ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1 R 1\n" +
            " M1 'MARKER' 'INTEND'\n X COST 1 R 1\nRHS\n RHS R 5\nBOUNDS\n UP B I 3\n UP B X 1\nENDATA\n")

        assertTrue("s UNSATISFIABLE" in text.lines(), text)
    }

    private fun looseGap(model: String): String =
        solveSource(".mps", model, "-e", "cp", "-p", "1", "--source-relative-optimality-tolerance", "1/2")

    // Maximizes the power x^degree at x = -2 under the given bounds of the degree.
    private fun powerSource(vararg bounds: String) = """
        NAME POWER
        OBJSENSE MAX
        ROWS
         N COST
        COLUMNS
            x COST 0
            degree COST 0
        BOUNDS
         FX B x -2
        ${bounds.joinToString("\n        ") { " $it" }}
        NLOBJ
            POW -1 -1
            VARIABLE x 0
            VARIABLE degree 0
        ENDATA
    """.trimIndent()

    @Test
    fun `an incumbent within the optimality gap should be reported optimal with its proved bound`() {
        for (maximize in listOf(false, true)) {
            val sign = if (maximize) "-" else ""
            val text = triangleCover(maximize, "--presolve", "off", "--source-relative-optimality-tolerance", "1/2")
            assertPrints(text, "s OPTIMUM FOUND", "o ${sign}2.25", "c optimizationStatus=gap-optimum")
            assertTrue("c objectiveBoundDirection=${if (maximize) "upper" else "lower"}" in text.lines(), text)
            assertTrue("c objectiveBound=${sign}2" in text.lines(), text)
        }
    }

    @Test
    fun `exact MPS loading should close the bound before claiming an optimum`() {
        for (maximize in listOf(false, true)) {
            val sign = if (maximize) "-" else ""
            val text = triangleCover(maximize, "--exact")
            assertPrints(text, "o ${sign}2", "c optimizationStatus=attained-optimum")
            assertFalse("objectiveBound=" in text, text)
        }
    }

    private fun triangleCover(maximize: Boolean, vararg flags: String): String {
        val sign = if (maximize) "-" else ""
        return solveSource(
            ".mps",
            "OBJSENSE\n ${if (maximize) "MAX" else "MIN"}\nROWS\n N COST\n G R1\n G R2\n G R3\nCOLUMNS\n" +
                " M0 'MARKER' 'INTORG'\n X1 COST ${sign}1.25 R1 1\n X1 R3 1\n X2 COST ${sign}1 R1 1\n" +
                " X2 R2 1\n X3 COST ${sign}1 R2 1\n X3 R3 1\n M1 'MARKER' 'INTEND'\nRHS\n" +
                " RHS R1 1 R2 1\n RHS R3 1\nBOUNDS\n UP B X1 1\n UP B X2 1\n UP B X3 1\nENDATA",
            "-e", "cp", "-p", "1", *flags,
        )
    }

    @Test
    fun `an MPS source with an exact improving ray should report unboundedness`() {
        val models = listOf(
            " G R\nCOLUMNS\n X COST -1 R 0.1\n Y COST 0 R 1\nRHS\n RHS R 0.3\n",
            " G R\nCOLUMNS\n X COST -1 R 0.5\n Y COST 0 R 1\nRHS\n RHS R 0.5\n",
            " E R\nCOLUMNS\n X R 0.1\n Y R 0.2\n Z COST -1 R -0.3\n",
        )
        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            for (coefficients in models) {
                val text = solveSource(
                    ".mps", "ROWS\n N COST\n${coefficients}ENDATA\n",
                    "-e", "cp", "-p", "1", "--param", "node-limit=1000", *flags,
                )
                assertTrue("s UNBOUNDED" in text.lines(), text)
            }
        }
    }

    @Test
    fun `a rounded MPS source row should be solved within tolerance`() {
        val out = solveSource(
            ".mps",
            "NAME ROUNDEDSOURCE\nROWS\n N COST\n E R\nCOLUMNS\n X COST 1 R 3.0000000000000001\nRHS\n RHS R 1\nENDATA",
            "-e", "cp", "-p", "1",
        )
        assertPrints(
            out,
            "s OPTIMUM FOUND",
            "o 0.3333333333333333",
            "v X=0.3333333333333333",
            "c optimizationStatus=attained-optimum",
        )
    }

    @Test
    fun `an MPS objective with a continuous contribution should be reported whole`() {
        val out = captureStdout {
            LinearSourceOutput().onSolution("v x=60.0", objective = 0L, continuousObjective = 60.0)
        }
        assertTrue("o 60" in out && "o 0" !in out, out)
    }

    @Test
    fun `open MPS search should optimize when bound closure is disabled`() {
        val mps = sourceFile(
            ".mps",
            "NAME T\nROWS\n N COST\n L R1\nCOLUMNS\n MARKER 'MARKER' 'INTORG'\n x COST -1.0 R1 1.0\n" +
                " MARKER 'MARKER' 'INTEND'\nRHS\n RHS R1 5.0\nBOUNDS\n LI BND x 0\nENDATA\n",
        )
        for (exact in listOf(false, true)) {
            val policy = if (exact) arrayOf("--exact") else emptyArray()
            val flags = arrayOf("-s", "-e", "cp", "-p", "1", "-t", "10000")
            val kept = acceptedCli(*flags, *policy, mps.absolutePath)
            val declined = acceptedCli(*flags, "--param", "open-bound-proof=false", *policy, mps.absolutePath)

            assertPrints(kept, "s OPTIMUM FOUND", "o -5", "v x=5")
            assertTrue("c frontendRoutingOutcome=open" in declined.lines(), declined)
            val backend = if (exact) "linear-authority" else "numerical-linear"
            assertPrints(declined, "c reportedBackend=$backend", "s OPTIMUM FOUND", "o -5", "v x=5")
            assertFalse("cancelled" in declined, declined)
        }
    }
}

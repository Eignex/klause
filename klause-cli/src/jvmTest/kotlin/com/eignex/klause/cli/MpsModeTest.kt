package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.pipeline.SourceExecutionKind
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.executionKind
import org.junit.BeforeClass
import java.io.File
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
        val source = File.createTempFile("mps-inactive-power", ".mps").apply {
            writeText(
                """
                NAME POWER
                OBJSENSE MAX
                ROWS
                 N COST
                COLUMNS
                    x COST 0
                    degree COST 0
                BOUNDS
                 FX B x -2
                 LO B degree 1.25
                 SI B degree 1.75
                NLOBJ
                    POW -1 -1
                    VARIABLE x 0
                    VARIABLE degree 0
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "--param", "node-limit=100", source.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 1" in output.lines(), output)
    }

    @Test
    fun `an exact MPS power should use a fixed real exponent`() {
        val source = File.createTempFile("mps-declared-power", ".mps").apply {
            writeText(
                """
                NAME POWER
                OBJSENSE MAX
                ROWS
                 N COST
                COLUMNS
                    x COST 0
                    degree COST 0
                BOUNDS
                 FX B x -2
                 FX B degree 2
                NLOBJ
                    POW -1 -1
                    VARIABLE x 0
                    VARIABLE degree 0
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "--param", "node-limit=20", source.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 4" in output.lines(), output)
    }

    @Test
    fun `default MPS presolve should solve a ranged row over symmetric integer columns`() {
        val source = File.createTempFile("mps-ranged-symmetry", ".mps").apply {
            writeText(
                """
                NAME BAND
                ROWS
                 L BAND
                 G FLOOR
                COLUMNS
                 M0 'MARKER' 'INTORG'
                 X BAND 1
                 Y BAND 1
                 M1 'MARKER' 'INTEND'
                 R FLOOR 1
                RHS
                 RHS BAND 5
                RANGES
                 RG BAND 1
                BOUNDS
                 UP B X 5
                 UP B Y 5
                 UP B R 1
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val text = captureStdout { assertEquals(0, runCli(arrayOf("-p", "1", source.absolutePath))) }

        assertTrue("s SATISFIABLE" in text.lines(), text)
    }

    @Test
    fun `disabled source templates should preserve prepared MPS search results`() {
        val relative = "klause-bench/smoke-corpus/lp-component-split/cover-2x3.mps"
        val source = listOf(File(relative), File("../$relative")).first { it.isFile }

        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", "-s", "--exact",
                "--presolve", "off,+lp-harvest", "--lp", "aggressive,-cuts,preparation=disabled",
                "--param", "bt-arm=lp-aggressive",
                "--param", "arms=1", "-r", "3", "--param", "max-decisions=1000", source.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o 4" in text.lines(), text)
        assertFalse("lpPhase_TEMPLATE_PREPARATION_" in text, text)
        val uses = Regex("lpPhase_TEMPLATE_ASSEMBLY_[A-Z]+_[A-Z_]+=(\\d+)").findAll(text)
            .sumOf { it.groupValues[1].toLong() }
        assertEquals(0L, uses, text)
    }

    @Test
    fun `prepared MPS search should consume templates retained from LP harvest`() {
        val relative = "klause-bench/smoke-corpus/lp-component-split/cover-2x3.mps"
        val source = listOf(File(relative), File("../$relative")).first { it.isFile }

        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", "-s", "--exact",
                "--presolve", "off,+lp-harvest", "--lp", "aggressive,-cuts",
                "--param", "bt-arm=lp-aggressive",
                "--param", "arms=1", "-r", "3", "--param", "max-decisions=1000", source.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o 4" in text.lines(), text)
        val reused = Regex("lpPhase_TEMPLATE_PREPARATION_[A-Z]+_FACTORS_REUSED=(\\d+)").findAll(text)
            .sumOf { it.groupValues[1].toLong() }
        val exactBounds = Regex("lpPhase_TEMPLATE_ASSEMBLY_[A-Z]+_EXACT_BOUND_OBJECTS=(\\d+)").findAll(text)
            .sumOf { it.groupValues[1].toLong() }
        val rows = Regex("lpPhase_TEMPLATE_ASSEMBLY_[A-Z]+_ROWS=(\\d+)").findAll(text)
            .sumOf { it.groupValues[1].toLong() }
        val rebound = Regex("lpPhase_TEMPLATE_PREPARATION_[A-Z]+_SOURCE_REBOUND=(\\d+)").findAll(text)
            .sumOf { it.groupValues[1].toLong() }
        val pruned = Regex("lpBoundPruned=(\\d+)").findAll(text).sumOf { it.groupValues[1].toLong() }
        assertTrue(reused > 0L, text)
        assertTrue(exactBounds > 0L, text)
        assertTrue(rows > 0L, text)
        assertTrue(rebound > 0L, text)
        assertTrue(pruned > 0L, text)
    }

    @Test
    fun `retired component ownership should be rejected by the MPS CLI`() {
        val relative = "klause-bench/smoke-corpus/lp-component-split/cover-2x3.mps"
        val source = listOf(File(relative), File("../$relative")).first { it.isFile }

        for (enabled in listOf(false, true)) {
            var code = -1
            val error = captureStderr {
                code = runCli(arrayOf("-e", "cp", "-p", "1", "--param",
                    "lp-component-ownership=$enabled", source.absolutePath))
            }

            assertEquals(2, code, error)
            assertTrue("lp-component-ownership" in error, error)
        }
    }

    @Test
    fun `a finite decimal optimum should not be reported unbounded under either certification policy`() {
        val source = File.createTempFile("mps-finite-decimal", ".mps").apply {
            writeText("ROWS\n N COST\n L R\nCOLUMNS\n X COST -1 R 0.1\n Y COST 0 R 1\nRHS\n RHS R 0.3\nENDATA\n")
            deleteOnExit()
        }
        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = captureStdout {
                val arguments = arrayOf("-e", "cp", "-p", "1", "--param", "node-limit=1000", *flags)
                assertEquals(0, runCli(arrayOf(*arguments, source.absolutePath)))
            }

            assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        }
    }

    @Test
    fun `the default portfolio should decide a scaled tolerance row under the selected certification policy`() {
        val source = File.createTempFile("mps-scaled-tolerance-mixed", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\nCOLUMNS\n M0 MARKER INTORG\n Y COST 1 R 1\n M1 MARKER INTEND\n" +
                    " X COST 1 R 3e10\nRHS\n RHS R 10000001000\nBOUNDS\n UP B X 0.3333333333333333\n" +
                    " UP B Y 1\nENDATA\n",
            )
            deleteOnExit()
        }
        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = captureStdout { assertEquals(0, runCli(arrayOf("-p", "1", *flags, source.absolutePath))) }

            assertTrue((if (exact) "s UNSATISFIABLE" else "s OPTIMUM FOUND") in text.lines(), text)
        }
    }

    @Test
    fun `an empty MPS row should respect the selected feasibility tolerance`() {
        val source = File.createTempFile("mps-tolerated-empty-row", ".mps").apply {
            writeText("ROWS\n N COST\n G R\nCOLUMNS\n X COST 0\nRHS\n RHS R 0.00000005\nENDATA\n")
            deleteOnExit()
        }
        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = captureStdout {
                assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", *flags, source.absolutePath)))
            }

            assertTrue((if (exact) "s UNSATISFIABLE" else "s OPTIMUM FOUND") in text.lines(), text)
            if (!exact) assertTrue(text.lines().any { it.startsWith("v X=") }, text)
        }
    }

    @Test
    fun `a numerical MPS source should accept an empty row within tolerance`() {
        for ((side, bound, relativeTolerance) in listOf(Triple("G", "5e-8", "1e-7"), Triple("L", "-1", "1"))) {
            val text = solveEmptyMpsRow(side, bound, relativeTolerance)

            assertTrue("s OPTIMUM FOUND" in text.lines(), text)
            assertTrue(text.lines().any { it.startsWith("v X=") }, text)
        }
    }

    @Test
    fun `a numerical MPS source should refute an empty row outside tolerance`() {
        val text = solveEmptyMpsRow("G", "2e-7", "1e-7")

        assertTrue("s UNSATISFIABLE" in text.lines(), text)
    }

    private fun solveEmptyMpsRow(side: String, bound: String, relativeTolerance: String): String {
        val source = File.createTempFile("mps-empty-row-tolerance", ".mps").apply {
            writeText("ROWS\n N COST\n $side R\nCOLUMNS\n X COST 0\nRHS\n RHS R $bound\nENDATA\n")
            deleteOnExit()
        }
        val arguments = arrayOf("-e", "cp", "-p", "1", "--source-absolute-tolerance", "1e-7",
            "--source-relative-tolerance", relativeTolerance, "--source-tolerance-envelope", "false")
        return captureStdout { assertEquals(0, runCli(arrayOf(*arguments, source.absolutePath))) }
    }

    @Test
    fun `a numerical MPS leaf should complete overlapping source tolerance bands`() {
        val text = toleranceBandLeaf("1.000000075", "0.999999925")

        assertTrue("s SATISFIABLE" in text.lines(), text)
        val value = text.lines().single { it.startsWith("v ") }.substringAfter("R=").toDouble()
        assertTrue(value in (1.000000075 - 1e-7)..(0.999999925 + 1e-7), text)
    }

    @Test
    fun `a numerical MPS leaf should find an interior point when band endpoints round outward`() {
        val text = toleranceBandLeaf("1.250000075", "1.249999925")

        assertTrue("s SATISFIABLE" in text.lines(), text)
    }

    @Test
    fun `a numerical MPS leaf should pin the integer used by the tolerance rows`() {
        val text = toleranceBandLeaf("1.000000075", "0.999999925", mixedRows = true)

        assertTrue("s SATISFIABLE" in text.lines(), text)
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

    @Test
    fun `a numerical MPS real objective should keep the recovered leaf incumbent`() {
        val text = toleranceBandLeaf("1.000000075", "0.999999925", optimize = true)

        assertTrue("s SATISFIABLE" in text.lines(), text)
    }

    private fun toleranceBandLeaf(
        lower: String,
        upper: String,
        exact: Boolean = false,
        optimize: Boolean = false,
        mixedRows: Boolean = false,
    ): String {
        val source = File.createTempFile("mps-tolerance-band-leaf", ".mps").apply {
            val costRow = if (optimize) " N COST\n" else ""
            val costTerm = if (optimize) " R COST 1\n" else ""
            val integerTerms = if (mixedRows) "FLOOR 1 CEILING 1" else "FLOOR 0"
            val fixedInteger = if (mixedRows) 0 else 1
            writeText(
                "ROWS\n$costRow G FLOOR\n L CEILING\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I $integerTerms\n" +
                    " M1 'MARKER' 'INTEND'\n R FLOOR 1 CEILING 1\n$costTerm" +
                    "RHS\n RHS FLOOR $lower CEILING $upper\nBOUNDS\n FX B I $fixedInteger\nENDATA\n",
            )
            deleteOnExit()
        }
        val tolerance = if (exact) arrayOf("--exact") else arrayOf(
            "--source-absolute-tolerance", "1e-7", "--source-relative-tolerance", "0",
            "--source-tolerance-envelope", "false",
        )
        return captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", "--param", "bt-arm=first-fail",
                "--param", "arms=1", "--param", "node-limit=100", *tolerance, source.absolutePath)))
        }
    }

    @Test
    fun `a large objective optimum should be reported optimal under either certification policy`() {
        val source = File.createTempFile("mps-large-objective", ".mps").apply {
            writeText(
                "ROWS\n N COST\n L R\nCOLUMNS\n X COST -123456789.1 R 0.1\n Y COST 0 R 1\n" +
                    " W COST 123456789.3\nRHS\n RHS R 81.1\nBOUNDS\n FX BND W 803\nENDATA\n",
            )
            deleteOnExit()
        }
        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = captureStdout {
                assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", *flags, source.absolutePath)))
            }

            assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        }
    }

    @Test
    fun `configured tolerance should retain a completed numerical optimum`() {
        val source = File.createTempFile("mps-tolerant-objective", ".mps").apply {
            writeText("ROWS\n N COST\nCOLUMNS\n X COST 1\nBOUNDS\n LO B X 1\nENDATA\n")
            deleteOnExit()
        }
        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", "--source-absolute-tolerance", "1",
                "--source-relative-tolerance", "0", source.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o 1" in text.lines(), text)
        assertEquals(1.0, text.lines().single { it.startsWith("v ") }.substringAfter("X=").toDouble())
        assertTrue("c optimizationStatus=tolerance-optimum" in text.lines(), text)
        assertFalse("tolerance-accepted optimality unproved" in text, text)
    }

    @Test
    fun `a default tolerance finite optimum should be reported as a tolerance optimum`() {
        val text = finiteOptimum()

        assertTrue("c optimizationStatus=tolerance-optimum" in text.lines(), text)
    }

    @Test
    fun `an exact finite optimum should retain an attained optimum certificate`() {
        val text = finiteOptimum("--exact")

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

        val text = captureStdout { assertEquals(0, runCli(arguments)) }

        val lines = text.lines()
        assertTrue("s OPTIMUM FOUND" in lines, text)
        assertTrue("o 2" in lines, text)
        val queries = lines.firstOrNull { it.startsWith("c nativeCoreQueryCount=") }
        assertTrue((queries?.substringAfter('=')?.toLongOrNull() ?: 0L) > 0L, text)
    }

    private fun pinnedCoreArguments(vararg flags: String): Array<String> =
        finiteOptimumArguments("--presolve", "off", "--param", "arms=1", "--param", "bt-arm=core-guided", *flags)

    private fun finiteOptimum(vararg flags: String): String {
        val arguments = finiteOptimumArguments(*flags)
        val text = captureStdout { assertEquals(0, runCli(arguments)) }
        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o 2" in text.lines(), text)
        return text
    }

    private fun finiteOptimumArguments(vararg flags: String): Array<String> {
        val source = File.createTempFile("mps-finite-optimum-certificate", ".mps").apply {
            writeText(
                "OBJSENSE\n MAX\nROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                    " I COST 1\n M1 'MARKER' 'INTEND'\nBOUNDS\n LI B I 0\n UI B I 2\nENDATA\n",
            )
            deleteOnExit()
        }
        return arrayOf("-e", "cp", "-p", "1", "--param", "node-limit=100", *flags, source.absolutePath)
    }

    @Test
    fun `open MPS indicator regions should retain their optimum under the exact policy`() {
        val source = File.createTempFile("mps-open-indicator", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                    " I COST 0\n M1 'MARKER' 'INTEND'\n X COST 1 R 1\nRHS\n RHS R 2\n" +
                    "BOUNDS\n LI B I 0\n LO B X 0\nINDICATORS\n IF R I 0\nENDATA\n",
            )
            deleteOnExit()
        }
        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-s", "-p", "1", "--exact", source.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o 0" in text.lines(), text)
        assertTrue("c frontendRoutingOutcome=open" in text.lines(), text)
        assertTrue("c reportedBackend=linear-authority" in text.lines(), text)
        assertFalse("declaredTheoryRoute=" in text, text)
    }

    @Test
    fun `underflow should follow the selected MPS numeric authority`() {
        val source = File.createTempFile("mps-underflow-numerical", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\nCOLUMNS\n X COST 1 R 1e-400\n" +
                    "RHS\n RHS R 0.1\nBOUNDS\n UP B X 1\nENDATA\n",
            )
            deleteOnExit()
        }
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
            val text = captureStdout {
                assertEquals(0, runCli(arrayOf(
                    "-s", "-p", "1", "--source-small-coefficient", "0", *flags, source.absolutePath,
                )))
            }

            val invocation = assertIs<SourceRendering.LinearSource>(loaded.rendering).invocation
            val kind = if (exact) SourceExecutionKind.LINEAR else SourceExecutionKind.FINITE
            val verdict = if (exact) "s UNKNOWN" else "s UNSATISFIABLE"
            assertEquals(kind, SourceSetup.executionKind(invocation))
            assertTrue(verdict in text.lines(), text)
            assertTrue("c solvePipeline=linear-source" in text.lines(), text)
            assertFalse("declaredTheoryRoute=" in text, text)
            assertFalse(text.lines().any { it.startsWith("v ") }, text)
        }
    }

    @Test
    fun `dropped small MPS coefficients should be reported with the flag that keeps them`() {
        val source = File.createTempFile("mps-small-coefficient", ".mps").apply {
            writeText("ROWS\n N COST\n G R\nCOLUMNS\n X COST 1 R 1\n Y COST 1 R 1e-20\nRHS\n RHS R 0.1\nENDATA\n")
            deleteOnExit()
        }
        val warnings = ArrayList<String>()
        val context = RunContext(diagnostic = { warnings += it })

        captureStdout { MpsMode.newSession().load(source.absolutePath, context) }

        val warning = warnings.single()
        assertTrue(
            "dropped 1 MPS constraint coefficients" in warning && "--source-small-coefficient 0" in warning,
            warning,
        )
    }

    @Test
    fun `mixed MPS presolve should keep a witness for an empty row within absolute tolerance`() {
        val source = File.createTempFile("mps-mixed-tolerated-empty-row", ".mps").apply {
            writeText(
                "ROWS\n N COST\n E EMPTY\n G FLOOR\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1\n" +
                    " M1 'MARKER' 'INTEND'\n R FLOOR 1\nRHS\n B EMPTY 5e-8\nBOUNDS\n FX B X 10\n" +
                    " UP B R 1\nENDATA\n",
            )
            deleteOnExit()
        }

        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", source.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue(text.lines().any { it.startsWith("v X=10 R=") }, text)
    }

    @Test
    fun `an infeasible constant MPS row should retain numerical refutation under either policy`() {
        val source = File.createTempFile("mps-constant-infeasible", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\nCOLUMNS\n X COST 0\nRHS\n RHS R 1\n" +
                    "BOUNDS\n FR B X\nENDATA\n",
            )
            deleteOnExit()
        }
        for (flags in listOf(emptyArray(), arrayOf("--exact"))) {
            val text = captureStdout {
                assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", *flags, source.absolutePath)))
            }

            assertTrue("s UNSATISFIABLE" in text.lines(), text)
            assertFalse(text.lines().any { it.startsWith("v ") }, text)
        }
    }

    @Test
    fun `numerical routing should close coupled open integer ranges with floating bounds`() {
        val source = File.createTempFile("mps-coupled-open", ".mps").apply {
            writeText(
                "ROWS\n N COST\n L A\n L B\n L C\n L D\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                    " X COST 1 A 1\n X B 1 C -1\n X D -1\n Y A 1 B -1\n Y C 1 D -1\n" +
                    " M1 'MARKER' 'INTEND'\nRHS\n R A 4 B 4\n R C 4 D 4\n" +
                    "BOUNDS\n FR BD X\n FR BD Y\nENDATA\n",
            )
            deleteOnExit()
        }

        val out = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", "-s", "--presolve", "off", source.absolutePath)))
        }

        assertTrue("lpPhase_NODE_DEDUCTION_STANDALONE_FLOAT_COMPLETE=" in out, out)
        assertTrue("s OPTIMUM FOUND" in out.lines() && "o -4" in out.lines(), out)
    }

    @Test
    fun `fixed MPS indicators should retain numerical bound closure under either certification policy`() {
        val source = File.createTempFile("mps-fixed-indicator", ".mps").apply {
            writeText(
                "ROWS\n N COST\n L R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                    " I COST 0\n X COST 1 R 1\n M1 'MARKER' 'INTEND'\nRHS\n RHS R 2\n" +
                    "BOUNDS\n FX B I 1\n LI B X 0\nINDICATORS\n IF R I 1\nENDATA\n",
            )
            deleteOnExit()
        }
        for (exact in listOf(false, true)) {
            val loaded = MpsMode.newSession().load(source.absolutePath, RunContext(CliOptions(exact = exact)))
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = captureStdout {
                assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", *flags, source.absolutePath)))
            }

            val invocation = assertIs<SourceRendering.LinearSource>(loaded.rendering).invocation
            assertEquals(SourceExecutionKind.FINITE, SourceSetup.executionKind(invocation))
            assertTrue("s OPTIMUM FOUND" in text.lines(), text)
            assertTrue("o 0" in text.lines(), text)
        }
    }

    @Test
    fun `continuous MPS heuristic workers should retain numerical completion under either policy`() {
        val source = File.createTempFile("mps-finite-numerical", ".mps").apply {
            writeText("ROWS\n N COST\nCOLUMNS\n X COST 1\nBOUNDS\n UP B X 1\nENDATA\n")
            deleteOnExit()
        }
        for ((engine, flags) in listOf("ls" to emptyArray(), "alns" to arrayOf("--exact"))) {
            val loaded = MpsMode.newSession().load(
                source.absolutePath,
                RunContext(CliOptions(exact = flags.isNotEmpty())),
            )
            val text = captureStdout {
                assertEquals(
                    0,
                    runCli(
                        arrayOf(
                            "-s", "-e", engine, "-p", "1", "--param",
                            "node-limit=100", *flags, source.absolutePath,
                        ),
                    ),
                )
            }

            val invocation = assertIs<SourceRendering.LinearSource>(loaded.rendering).invocation
            assertEquals(SourceExecutionKind.FINITE, SourceSetup.executionKind(invocation))
            assertTrue("s SATISFIABLE" in text.lines(), text)
            assertEquals(0.0, text.lines().single { it.startsWith("v ") }.substringAfter("X=").toDouble())
            assertFalse("exact-neighborhood" in text, text)
            assertFalse("declaredTheoryRoute=" in text, text)
        }
    }

    @Test
    fun `open MPS optimization should report its optimum under the exact policy`() {
        val source = File.createTempFile("mps-open-numerical", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                    " I COST 1 R 1\n M1 'MARKER' 'INTEND'\n X R 1\n" +
                    "BOUNDS\n LI B I 0\n FR B X\nENDATA\n",
            )
            deleteOnExit()
        }
        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-s", "-e", "cp", "-p", "1", "--exact", source.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o 0" in text.lines(), text)
        assertTrue("v I=0 X=0" in text.lines(), text)
        assertTrue("c frontendRoutingOutcome=open" in text.lines(), text)
        assertTrue("reportedBackend=linear-authority" in text, text)
        assertFalse("declaredTheoryRoute=" in text, text)
    }

    @Test
    fun `exact continuous decimals should retain numerical execution and source certificates`() {
        val source = File.createTempFile("mps-exact-continuous", ".mps").apply {
            writeText(
                "ROWS\n N COST\n E R\nCOLUMNS\n X COST 0.1 R 3\nRHS\n RHS R 1\n" +
                    "BOUNDS\n LO B X 0.1\n UP B X 1\nENDATA\n",
            )
            deleteOnExit()
        }
        assertTrue(Mps.parse(source.readText()).toProblem().sourceExact)
        val loaded = MpsMode.newSession().load(source.absolutePath, RunContext(CliOptions(exact = true)))

        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", "--exact", source.absolutePath)))
        }

        val invocation = assertIs<SourceRendering.LinearSource>(loaded.rendering).invocation
        assertEquals(SourceExecutionKind.FINITE, SourceSetup.executionKind(invocation))
        assertEquals(SourceTolerance(), invocation.source.semantics.effective.feasibilityTolerance)
        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o 1/30" in text.lines(), text)
        assertTrue("exact original MPS source witness" in text, text)
    }

    @Test
    fun `exact one-sided real optimization should retain the rational optimum`() {
        val source = File.createTempFile("mps-exact-one-sided", ".mps").apply {
            writeText("ROWS\n N COST\n G R\nCOLUMNS\n X COST 1 R 10\nRHS\n RHS R 1\nENDATA\n")
            deleteOnExit()
        }

        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", "--exact", source.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o 0.1" in text.lines(), text)
        assertTrue("v X=0.1" in text.lines(), text)
        assertTrue("c optimizationStatus=attained-optimum" in text.lines(), text)
    }

    @Test
    fun `default bounded decimal optimization should separate exact feasibility from tolerance optimality`() {
        val source = File.createTempFile("mps-finite-tolerance", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R -0.1\n" +
                    " M1 'MARKER' 'INTEND'\n X COST 0.1 R 1\nRHS\n RHS R 0.2\n" +
                    "BOUNDS\n LI B I 0\n UI B I 1\n LO B X 0.1\nENDATA\n",
            )
            deleteOnExit()
        }

        val text = captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", source.absolutePath))) }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("optimizationStatus=tolerance-optimum" in text, text)
        assertTrue("numerical original MPS source witness with zero violation" in text, text)
        assertFalse("exact original MPS source witness" in text, text)
    }

    @Test
    fun `default tolerance should print the binary64 optimum of a large row with a source violation warning`() {
        val source = File.createTempFile("mps-large-row", ".mps").apply {
            writeText("ROWS\n N COST\n G R\nCOLUMNS\n X COST 1 R 3e10\nRHS\n RHS R 1e10\nBOUNDS\n UP B X 1\nENDATA\n")
            deleteOnExit()
        }

        val text = captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", source.absolutePath))) }

        val third = java.math.BigDecimal(1.0 / 3.0).toPlainString()
        assertTrue("v X=$third" in text.lines(), text)
        assertTrue(text.lines().any { it.startsWith("c warning: source violation 5.551115123125783E-7 ") }, text)
        assertFalse("exact original MPS source witness" in text, text)
    }

    @Test
    fun `a tolerance witness should print the exponents of only the rows that miss beyond the absolute tolerance`() {
        val source = File.createTempFile("mps-large-row-scale", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\n L S\nCOLUMNS\n X COST 1 R 3e10 S 3e10\n" +
                    "RHS\n RHS R 1e10 S 2e10\nBOUNDS\n UP B X 1\nENDATA\n",
            )
            deleteOnExit()
        }

        val text = captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", source.absolutePath))) }

        val scale = "c feasibilityRowScale={\"schema\":\"mps-row-scale-v1\",\"base\":2,\"exponents\":{\"R\":-35}}"
        assertEquals(listOf(scale), text.lines().filter { it.startsWith("c feasibilityRowScale=") }, text)
    }

    @Test
    fun `a tolerance witness without an objective should print its source violation before its point`() {
        val source = File.createTempFile("mps-large-row-feasibility", ".mps").apply {
            writeText("ROWS\n E R\nCOLUMNS\n X R 3e10\nRHS\n RHS R 1e10\nBOUNDS\n UP B X 1\nENDATA\n")
            deleteOnExit()
        }

        val text = captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", source.absolutePath))) }

        val lines = text.lines()
        val violation = lines.indexOfFirst { it.startsWith("c sourceViolation=") }
        assertTrue(violation in 0 until lines.indexOfFirst { it.startsWith("v X=") }, text)
    }

    @Test
    fun `a source violation warning should name the tolerance components that admit it`() {
        val source = File.createTempFile("mps-large-row-warning", ".mps").apply {
            writeText("ROWS\n N COST\n G R\nCOLUMNS\n X COST 1 R 3e10\nRHS\n RHS R 1e10\nBOUNDS\n UP B X 1\nENDATA\n")
            deleteOnExit()
        }
        val expected = mapOf(
            emptyList<String>() to "a row accepts it on its equilibrated scale",
            listOf("--source-relative-tolerance", "1e-9") to
                "the relative tolerance or a row's equilibrated scale accepts it",
        )

        val warnings = expected.mapValues { (flags, _) ->
            val text = captureStdout {
                assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", *flags.toTypedArray(), source.absolutePath)))
            }
            text.lines().single { it.startsWith("c warning: source violation ") }.substringAfter("; ")
        }

        assertEquals(expected, warnings)
    }

    @Test
    fun `numerical CP and LS completion should retain the configured MPS source guarantee`() {
        val source = File.createTempFile("mps-completion-source-guarantee", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\nCOLUMNS\n X COST 1 R 3\nRHS\n RHS R 1\n" +
                    "BOUNDS\n UP B X 1\nENDATA\n",
            )
            deleteOnExit()
        }
        for (exact in listOf(false, true)) {
            for (engine in listOf("cp", "ls")) {
                val flags = if (exact) arrayOf("--exact") else emptyArray()
                val text = captureStdout {
                    assertEquals(
                        0,
                        runCli(
                            arrayOf(
                                "-s", "-e", engine, "-p", "1", "--param",
                                "node-limit=100", *flags, source.absolutePath,
                            ),
                        ),
                    )
                }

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
                    assertTrue("optimizationStatus=tolerance-optimum" in text, text)
                }
                if (engine == "ls") assertFalse("optimizationStatus=" in text, text)
                assertFalse("exact-neighborhood" in text, text)
                assertFalse("declaredTheoryRoute=" in text, text)
            }
        }
    }

    @Test
    fun `joint decimal indicators should refute their enabled source`() {
        val source = File.createTempFile("mps-joint-indicators", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G A\n L B\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 0\n" +
                    " M1 'MARKER' 'INTEND'\n X A 1 B 1\nRHS\n RHS A 0.2 B 0.1\n" +
                    "BOUNDS\n FX BN I 1\n LO BN X 0\n UP BN X 1\n" +
                    "INDICATORS\n IF A I 1\n IF B I 1\nENDATA\n",
            )
            deleteOnExit()
        }

        for (flags in listOf(emptyArray(), arrayOf("--exact"))) {
            val text = captureStdout {
                assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1") + flags + source.absolutePath))
            }

            assertTrue("s UNSATISFIABLE" in text.lines(), text)
        }
    }

    @Test
    fun `pure continuous objectives should attain fractional optima in either direction`() {
        for ((sense, expected) in listOf("MIN" to "1/3", "MAX" to "2/3")) {
            val mps = File.createTempFile("mpscontinuous", ".mps").apply {
                writeText(
                    "NAME T\nOBJSENSE\n $sense\nROWS\n N COST\n G LOWER\n L UPPER\n" +
                        "COLUMNS\n X COST 1 LOWER 3\n X UPPER 3\nRHS\n RHS LOWER 1 UPPER 2\n" +
                        "BOUNDS\n FR B X\nENDATA\n",
                )
                deleteOnExit()
            }

            val text = captureStdout {
                assertEquals(0, runCli(arrayOf("--exact", "-e", "cp", "-p", "1", mps.absolutePath)))
            }

            assertTrue("o $expected" in text.lines(), text)
            assertTrue("v X=$expected" in text.lines(), text)
            assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        }
    }

    @Test
    fun `unfunded numerical local search should decline before publishing a source point`() {
        val mps = File.createTempFile("mpsopenincumbent", ".mps").apply {
            writeText(
                "NAME T\nROWS\n N COST\n G R\nCOLUMNS\n" +
                    " M0 'MARKER' 'INTORG'\n I R -1\n M1 'MARKER' 'INTEND'\n" +
                    " X COST 0.5 R 1\nBOUNDS\n LI B I 3\n LO B X 3\nENDATA\n",
            )
            deleteOnExit()
        }

        val text = captureStdout {
            assertEquals(
                0,
                runCli(
                    arrayOf(
                        "-e",
                        "ls",
                        "--param",
                        "node-limit=100",
                        "--param",
                        "max-flips=1",
                        "--param",
                        "source-lp-work-limit=0",
                        mps.absolutePath,
                    ),
                ),
            )
        }

        assertTrue("s UNKNOWN" in text.lines(), text)
        assertFalse(text.lines().any { it.startsWith("v ") }, text)
        assertFalse(text.lines().any { it.startsWith("o ") }, text)
        assertFalse("s OPTIMUM FOUND" in text.lines(), text)
    }

    @Test
    fun `complete search should report numerical binary64 objective optimality`() {
        val mps = File.createTempFile("mpssourceobjective", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1 R -1\n" +
                    " M1 'MARKER' 'INTEND'\n X COST 1.0000000000000000001 R 1\n" +
                    "BOUNDS\n LI B I 0\n UP B I 10\n LO B X 0.1\nENDATA\n",
            )
            deleteOnExit()
        }
        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", "--param", "node-limit=10000", mps.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("optimizationStatus=tolerance-optimum" in text, text)
        val optimum = "0.1000000000000000055511151231257827021181583404541015625"
        assertTrue("o $optimum" in text.lines(), text)
        assertTrue("v I=0 X=$optimum" in text.lines(), text)
    }

    @Test
    fun `decimal cancellation should supersede a rounded refutation`() {
        val mps = File.createTempFile("mpssourcecancellation", ".mps").apply {
            writeText(
                "ROWS\n E R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R 0\n" +
                    " M1 'MARKER' 'INTEND'\n X R 10000000000000000\n X R 1\n X R -10000000000000000\n" +
                    "RHS\n RHS R 1\nBOUNDS\n FX B I 0\n FR B X\nENDATA\n",
            )
            deleteOnExit()
        }

        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "fixed", "-p", "1", mps.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in text.lines(), text)
        assertTrue("v I=0 X=1" in text.lines(), text)
    }

    @Test
    fun `native decimal refutations should retain their selected certification scope`() {
        val mps = File.createTempFile("mpssourceconflict", ".mps").apply {
            writeText(
                "ROWS\n E R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R 0\n" +
                    " M1 'MARKER' 'INTEND'\n X R 0.1\n X R 0.2\n X R -0.3\n" +
                    "RHS\n RHS R 0.00001\nBOUNDS\n LI B I -5\n UI B I 5\n FR B X\nENDATA\n",
            )
            deleteOnExit()
        }

        for (exact in listOf(false, true)) {
            val flags = if (exact) arrayOf("--exact") else emptyArray()
            val text = captureStdout {
                assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", *flags, mps.absolutePath)))
            }

            assertTrue("s UNSATISFIABLE" in text.lines(), text)
            if (!exact) assertTrue("MPS numerical status under configured tolerances" in text, text)
            assertFalse(text.lines().any { it.startsWith("v ") }, text)
        }
    }

    @Test
    fun `bounded mixed exact decimal sources should retain optimum authority`() {
        val mps = File.createTempFile("mpsfiniteoriginalsource", ".mps").apply {
            writeText(
                "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R -0.1\n" +
                    " M1 'MARKER' 'INTEND'\n X COST 0.1 R 1\nRHS\n RHS R 0.2\n" +
                    "BOUNDS\n LI B I 0\n UI B I 1\n LO B X 0.1\nENDATA\n",
            )
            deleteOnExit()
        }

        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-e", "cp", "-p", "1", mps.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o 0.02" in text.lines(), text)
        assertTrue("v I=0 X=0.2" in text.lines(), text)
    }

    @Test
    fun `constant source objectives should retain attained optimum semantics`() {
        val mps = File.createTempFile("mpsconstantsource", ".mps").apply {
            writeText("ROWS\n N COST\n E R\nRHS\n RHS R 0 COST 0.3\nENDATA\n")
            deleteOnExit()
        }

        val text = captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", mps.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in text.lines(), text)
        assertTrue("o -0.299999999999999988897769753748434595763683319091796875" in text.lines(), text)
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

    private fun looseGap(model: String): String {
        val source = File.createTempFile("mps-loose-gap", ".mps").apply {
            writeText(model)
            deleteOnExit()
        }
        return captureStdout {
            assertEquals(0, runCli(arrayOf("-e", "cp", "-p", "1", "--source-relative-optimality-tolerance", "1/2",
                source.absolutePath)))
        }
    }
}

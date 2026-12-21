package com.eignex.klause.cli
import com.eignex.klause.cli.output.linearFeasibilityRowScale
import com.eignex.klause.ir.SourceFormat
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LpModeTest {
    @Test
    fun `an exact quadratic LP should enforce the active row of a fixed indicator`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Subject To
                    b = 1 -> x <= 1
                    [ x^2 ] <= 4
                Bounds
                    b = 1
                    x = 2
                    i = 0
                Generals
                    i
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an exact quadratic LP should reject indicator bounds excluding both binary values`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Subject To
                    b = 1 -> x <= 2
                    [ x^2 ] <= 4
                Bounds
                    b = 2
                    x = 1
                    i = 0
                Generals
                    i
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an exact quadratic LP should render its Boolean guard as a binary value`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Subject To
                    b = 0 -> x >= 2
                    [ x^2 ] <= 4
                Bounds
                    0 <= x <= 1
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue(output.lines().any { it.startsWith("v b=1 x=") }, output)
    }

    @Test
    fun `an exact LP power with a singleton base of one should have constant value`() {
        val file = File.createTempFile("lp-unit-power-base", ".lp").apply {
            writeText(
                """
                Maximize
                Subject To
                Bounds
                    base = 1
                    1 <= degree <= 2
                Nonlinear Objective
                    ( POW , -1 , -1 ) ( VARIABLE , base , 0 ) ( VARIABLE , degree , 0 )
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "--param", "node-limit=20", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 1" in output.lines(), output)
    }

    @Test
    fun `a numerical LP power should use the singleton integer inside its exponent`() {
        val file = File.createTempFile("lp-declared-power", ".lp").apply {
            writeText(
                """
                Subject To
                Bounds
                    x = -2
                    2.5 <= degree <= 3.5
                Generals
                    x degree
                Nonlinear Constraints
                    ( POW , -1 , -1 ) ( VARIABLE , x , 0 ) ( PLUS , -1 , 0 )
                    ( VARIABLE , degree , 2 ) ( CONSTANT , -1 , 2 ) = 4
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "--param", "node-limit=20", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v x=-2 degree=3" in output.lines(), output)
    }

    @Test
    fun `an integer expression column should return a numerical verdict`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Subject To
                Bounds
                    a = 0
                    b = 0
                    c = 0
                    d = 0
                    e = 0
                    f = 0
                    y = 0
                    z = 2
                    x free
                Generals
                    a b c d e f
                General Constraints
                    y = NL : ( VARIABLE , f , -1 )
                    z = NL : ( EXP , -1 , -1 ) ( VARIABLE , x , 0 )
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", "--param", "nra-work-limit=3000",
                file.absolutePath)))
        }

        assertTrue(output.lineSequence().any { it == "s SATISFIABLE" || it == "s UNKNOWN" }, output)
    }

    @Test
    fun `an exact LP quadratic objective should retain its half multiplier`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Minimize
                    obj: [ 2 x^2 ] / 2 + [ 4 x^2 ] / 2 + 3
                Subject To
                Bounds
                    x = 2
                Generals
                    x
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", "--param", "node-limit=20",
                file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 15" in output.lines(), output)
    }

    @Test
    fun `a numerical LP quadratic row should use its full coefficients`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Maximize
                    x
                Subject To
                    cap: [ x^2 ] <= 5
                Bounds
                    1 <= x <= 3
                Generals
                    x
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", "--param", "node-limit=20", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("v x=2" in output.lines(), output)
    }

    @Test
    fun `the file extension should select the numerical LP reader`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Maximize
                    profit: 3 x + 2 b + 5
                Subject To
                    cap: x <= 4
                    guard: b = 1 -> x <= 2
                Bounds
                    0 <= x <= 10
                Generals
                    x
                Binaries
                    b
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout { assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", file.absolutePath))) }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 17" in output.lines(), output)
        assertTrue("v x=4 b=0" in output.lines(), output)
        assertTrue("lp-decimal-semantics-v1" in output, output)
    }

    @Test
    fun `the explicit format should select LP exact source semantics`() {
        val file = File.createTempFile("klause-lp", ".txt").apply {
            writeText(
                """
                Minimize
                    x
                Subject To
                    3 x = 1
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--format", "lp", "--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 1/3" in output.lines(), output)
        assertTrue("v x=1/3" in output.lines(), output)
        assertTrue("c optimizationStatus=attained-optimum" in output.lines(), output)
    }

    @Test
    fun `a binary column should keep its two values at positive feasibility tolerance`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Maximize
                    b
                Subject To
                Binaries
                    b
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("-p", "1", "-e", "cp", "--source-absolute-tolerance", "1")
            assertEquals(0, runCli(options + file.absolutePath))
        }

        assertTrue("v b=1" in output.lines(), output)
        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `relative tolerance should leave binary columns within their declared type`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Maximize
                    b
                Subject To
                Binaries
                    b
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("-p", "1", "-e", "cp", "--source-absolute-tolerance", "0",
                "--source-relative-tolerance", "1")
            assertEquals(0, runCli(options + file.absolutePath))
        }

        assertTrue("v b=1" in output.lines(), output)
        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `relative tolerance should keep an integer equality in a mixed LP model`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Maximize
                    0
                Subject To
                    .9 x - y = 0
                    r <= 1
                Bounds
                    x = 10
                    y = 9
                Generals
                    x y
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("-p", "1", "-e", "cp", "--source-absolute-tolerance", "0",
                "--source-relative-tolerance", "1e-7")
            assertEquals(0, runCli(options + file.absolutePath))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `the numerical LP leaf should admit overlapping source tolerance bands`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Minimize
                    0
                Subject To
                    r >= 1.000000075
                    r <= .999999925
                Bounds
                    i = 0
                Generals
                    i
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(output.lines().any { it.startsWith("v r=") && it.endsWith(" i=0") }, output)
    }

    @Test
    fun `row scale metadata should distinguish repeated LP labels`() {
        val scale = linearFeasibilityRowScale(SourceFormat.LP, listOf("row", "row"), mapOf(0 to -12, 1 to 5))

        assertEquals("{\"schema\":\"lp-row-scale-v1\",\"base\":2,\"exponents\":{\"0\":-12,\"1\":5}}", scale)
    }
}

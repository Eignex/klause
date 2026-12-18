package com.eignex.klause.cli
import com.eignex.klause.cli.mode.LinearSourceOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.ir.SourceFormat
import java.io.File
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.util.zip.GZIPOutputStream
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class AmplNlModeTest {
    @Test
    fun `the CLI should read a compressed wide binary NL file with a logical row suffix`() {
        val file = File.createTempFile("klause-nl", ".nl.gz").apply {
            deleteOnExit()
        }
        val header = """
            H3 1 1 0
             1 0 0 0 0 1
             0 0
             0 0
             0 0 0
             0 0 2 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
        """.trimIndent().encodeToByteArray() + 10.toByte()
        val records = ByteBuffer.allocate(96).order(ByteOrder.BIG_ENDIAN).apply {
            val suffix = "sstatus".encodeToByteArray()
            put('S'.code.toByte()).putLong(1).putLong(1).putInt(suffix.size).put(suffix).putLong(0).putLong(3)
            put('L'.code.toByte()).putLong(0).put('o'.code.toByte()).putShort(24)
            put('v'.code.toByte()).putLong(0).put('l'.code.toByte()).putInt(70_000)
            put('b'.code.toByte()).put('4'.code.toByte()).putDouble(70_000.0)
        }
        GZIPOutputStream(file.outputStream()).use {
            it.write(header)
            it.write(records.array(), 0, records.position())
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v x0=70000" in output.lines(), output)
    }

    @Test
    fun `the NL CLI should optimize a mixed affine objective in source units`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 2 1 1 0 0
                 0 0
                 0 0
                 0 0 0
                 0 0 0 1
                 0 1 0 0 0
                 2 2
                 0 0
                 0 0 0 0 0
                C0
                n0
                O0 1
                n2
                r
                1 5
                b
                0 0 10
                0 0 4
                k1
                1
                J0 2
                0 1
                1 2
                G0 2
                0 1
                1 3
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 9" in output.lines(), output)
        assertTrue("v x0=1 x1=2" in output.lines(), output)
    }

    @Test
    fun `affine NL leaves should recover a point inside the original absolute bands`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 2 2 1 0 0
                 0 0
                 0 0
                 0 0 0
                 0 0 0 1
                 0 1 0 0 0
                 2 0
                 0 0
                 0 0 0 0 0
                C0
                n0
                C1
                n0
                O0 0
                n0
                r
                2 1.000000075
                1 0.999999925
                b
                2 0
                4 0
                k1
                2
                J0 1
                0 1
                J1 1
                0 1
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(output.lines().any { it.startsWith("v x0=") && it.endsWith(" x1=0") }, output)
    }

    @Test
    fun `a polynomial NL row and a logical row should share the same source coordinate`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 1 0
                 0 0
                 0 0 0 0 0
                C0
                o5
                v0
                n2
                L0
                o23
                v0
                n1
                r
                4 4
                b
                0 0 2
                k0
                J0 1
                0 0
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
    fun `numerical NL complementarity should recover witnesses inside the default bound tolerance`() {
        val cases = listOf(
            Triple("0 0 2", "5 3 1", "n-1"),
            Triple("1 2", "5 2 1", "n-1"),
            Triple("4 2", "5 3 1", "n1"),
        )

        for ((bound, complementarity, body) in cases) {
            val fixed = bound == "4 2"
            val file = File.createTempFile("klause-nl", ".nl").apply {
                writeText(
                    """
                    g3 1 1 0
                     1 ${if (fixed) 1 else 2} 0 0 0
                     0 0 1 0 0 0
                     0 0
                     0 0 0
                     0 0 0 1
                     0 0 0 0 0
                     ${if (fixed) 0 else 1} 0
                     0 0
                     0 0 0 0 0
                    C0
                    $body
                    r
                    $complementarity
                    """.trimIndent() + if (fixed) "\nb\n$bound\n" else "\n4 2\nb\n$bound\nk0\nJ1 1\n0 1\n",
                )
                deleteOnExit()
            }

            val output = captureStdout {
                assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", "--param", "node-limit=1000", file.absolutePath)))
            }

            assertTrue("s SATISFIABLE" in output.lines(), output)
            val point = output.lineSequence().single { it.startsWith("v ") }.removePrefix("v x0=").toBigDecimal()
            assertTrue(point in "1.9999999".toBigDecimal().."2.0000001".toBigDecimal(), output)
        }
    }

    @Test
    fun `an NL complementarity row should enforce its interior equality`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 0
                 0 0 1 0 0 0
                 0 0
                 0 0 0
                 0 0 0 1
                 0 0 0 0 0
                 1 0
                 0 0
                 0 0 0 0 0
                C0
                n-1
                r
                5 1 1
                b
                2 0
                k0
                J0 1
                0 1
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v x0=1" in output.lines(), output)
    }

    @Test
    fun `a logarithm in an inactive NL branch should impose no domain restriction`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o35
                o29
                v0
                n0
                o43
                v0
                o3
                n28
                o5
                n2
                n2
                r
                4 7
                b
                4 0
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v x0=0" in output.lines(), output)
    }

    @Test
    fun `an inverse hyperbolic operation should keep its domain inside the selected branch`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 0 1 0 0
                 0 1
                 0 0
                 0 1 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                O0 0
                o35
                o29
                v0
                n0
                o47
                n1
                n7
                b
                4 0
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("o 7" in output.lines(), output)
    }

    @Test
    fun `an NL square root should determine its operand through an irrational value`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o5
                o39
                v0
                n2
                r
                4 2
                b
                0 0 4
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("v x0=2" in output.lines(), output)
    }

    @Test
    fun `an NL fixed fractional power should recover the original base`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o5
                v0
                n1.5
                r
                4 8
                b
                0 0 6
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue(output.lines().any { it == "v x0=4" || it == "v x0=root(1;[-64,0,0,1])" }, output)
    }

    @Test
    fun `an NL quotient should determine its variable divisor`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o3
                n6
                v0
                r
                4 3
                b
                0 -3 3
                """.trimIndent(),
            )
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("v x0=2" in output.lines(), output)
    }

    @Test
    fun `an evaluated NL quotient should require a nonzero divisor`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o3
                n0
                v0
                r
                4 0
                b
                4 0
                """.trimIndent(),
            )
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an inactive NL quotient should permit a zero divisor`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o35
                o29
                v0
                n0
                o3
                n6
                v0
                n7
                r
                4 7
                b
                4 0
                """.trimIndent(),
            )
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL conditional should refute an active zero divisor`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 1 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o35
                o28
                v0
                n0
                o3
                n0
                v0
                n0
                r
                4 0
                b
                4 0
                """.trimIndent(),
            )
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL square root should refute an active negative radicand`() {
        val output = solveSingleNlRow("o39\nv0", "4 0", "4 -1", exact = false)

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an NL negative odd power should preserve the sign of its base`() {
        val output = solveSingleNlRow("o5\nv0\nn-3", "4 -0.125", "0 -3 -1")

        assertTrue(output.lines().any { it == "v x0=-2" || it == "v x0=root(1;[8,0,0,1])" }, output)
    }

    @Test
    fun `an evaluated NL negative power should exclude a zero base`() {
        val output = solveSingleNlRow("o5\nv0\nn-2", "4 0", "4 0")

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an inactive NL negative power should permit a zero base`() {
        val expression = "o35\no29\nv0\nn0\no5\nv0\nn-2\nn7"

        val output = solveSingleNlRow(expression, "4 7", "4 0")

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    private fun solveSingleNlRow(
        expression: String,
        row: String,
        bound: String,
        exact: Boolean = true,
        nodeLimit: Int = 100,
        logical: String? = null,
        nativeWorkLimit: Int? = 100000,
    ): String {
        val body = if (logical == null) expression else "$expression\nL0\n$logical"
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1 ${if (logical == null) 0 else 1}
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                """.trimIndent() + "\n$body\nr\n$row\nb\n$bound\n",
            )
        }
        val mode = if (exact) listOf("--exact") else buildList {
            addAll(listOf("--param", "node-limit=$nodeLimit"))
            if (nativeWorkLimit != null) addAll(listOf("--param", "nra-work-limit=$nativeWorkLimit"))
        }
        return captureStdout {
            assertEquals(0, runCli((mode + listOf("-p", "1", "-e", "cp", file.absolutePath)).toTypedArray()))
        }
    }

    @Test
    fun `a free NL row should leave its quotient domain unconstrained`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o3
                n1
                v0
                r
                3
                b
                4 0
                """.trimIndent(),
            )
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an NL quotient should share coordinates with real functions`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o3
                n6
                o44
                v0
                r
                4 6
                b
                4 0
                """.trimIndent(),
            )
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("v x0=0" in output.lines(), output)
    }

    @Test
    fun `a function NL objective should optimize in original units`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 0 1 0 0
                 0 1
                 0 0
                 0 1 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                O0 0
                o44
                v0
                b
                4 0
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 1" in output.lines(), output)
        assertTrue("v x0=0" in output.lines(), output)
    }

    @Test
    fun `a function NL objective should attain a symbolic maximum at a closed bound`() {
        val output = optimizeUnary(44, "0 1 2")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o exp(2)" in output.lines(), output)
        assertTrue("v x0=2" in output.lines(), output)
    }

    @Test
    fun `an exact NL sine objective should prove the fixed principal root optimum`() {
        val output = optimizeUnary(41, "4 2", argument = "o39\nv0", minimize = true)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o sin(root(2;[-2,0,1]))" in output.lines(), output)
        assertTrue("v x0=2" in output.lines(), output)
    }

    @Test
    fun `an exact NL inverse hyperbolic sine objective should prove the fixed argument optimum`() {
        val output = optimizeUnary(50, "4 0.75", minimize = true)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o log(root(2;[-1,-3/2,1]))" in output.lines(), output)
        assertTrue("v x0=3/4" in output.lines(), output)
    }

    @Test
    fun `an exact NL inverse hyperbolic sine objective should prove the attained upper bound`() {
        for (gradientCoefficient in listOf(null, "0")) {
            val output = optimizeUnary(50, "0 -0.75 0.75", gradientCoefficient = gradientCoefficient)

            assertTrue("s OPTIMUM FOUND" in output.lines(), output)
            assertTrue("o log(2)" in output.lines(), output)
            assertTrue("v x0=3/4" in output.lines(), output)
        }
    }

    @Test
    fun `an exact NL inverse hyperbolic sine objective should prove the maximum on a positive interval`() {
        val output = optimizeUnary(50, "0 0.75 1.875")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o log(root(2;[-1,-15/4,1]))" in output.lines(), output)
        assertTrue("v x0=15/8" in output.lines(), output)
    }

    @Test
    fun `an exact NL inverse hyperbolic sine objective should leave a strict upper bound unattained`() {
        val output = optimizeUnary(50, "0 -0.75 0.75", logical = "o22\nv0\nn0.75",
            options = listOf("--param", "nra-work-limit=20000"))

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an exact NL inverse hyperbolic tangent objective should prove the fixed argument optimum`() {
        for ((argument, fraction, odds) in listOf(Triple("0.6", "3/5", "4"), Triple("-0.6", "-3/5", "1/4"))) {
            val output = optimizeUnary(47, "4 $argument", minimize = true)

            assertTrue("s OPTIMUM FOUND" in output.lines(), output)
            assertTrue("o product(1/2,log($odds))" in output.lines(), output)
            assertTrue("v x0=$fraction" in output.lines(), output)
        }
    }

    @Test
    fun `an exact NL inverse hyperbolic tangent objective should prove an attained negative maximum`() {
        val output = optimizeUnary(47, "0 -0.75 -0.6")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o product(1/2,log(1/4))" in output.lines(), output)
        assertTrue("v x0=-3/5" in output.lines(), output)
    }

    @Test
    fun `an exact NL inverse hyperbolic tangent objective should prove the maximum across zero`() {
        val output = optimizeUnary(47, "0 -0.6 0.6")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o product(1/2,log(4))" in output.lines(), output)
        assertTrue("v x0=3/5" in output.lines(), output)
    }

    @Test
    fun `an exact NL inverse hyperbolic tangent objective should exclude both domain endpoints`() {
        for (endpoint in listOf("-1", "1")) {
            val output = optimizeUnary(47, "4 $endpoint")

            assertTrue("s UNSATISFIABLE" in output.lines(), output)
        }
    }

    @Test
    fun `an exact NL logistic objective should prove the fixed zero argument optimum`() {
        val output = optimizeUnary(79, "4 0", minimize = true)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 0.5" in output.lines(), output)
        assertTrue("v x0=0" in output.lines(), output)
    }

    @Test
    fun `an exact NL logistic objective should prove a symbolic maximum at the upper bound`() {
        val output = optimizeUnary(79, "0 1 2")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o logistic(2)" in output.lines(), output)
        assertTrue("v x0=2" in output.lines(), output)
    }

    @Test
    fun `an exact NL logistic objective should prove a symbolic minimum at the lower bound`() {
        val output = optimizeUnary(79, "0 -2 -1", minimize = true)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o logistic(-2)" in output.lines(), output)
        assertTrue("v x0=-2" in output.lines(), output)
    }

    @Test
    fun `an exact NL logistic objective should prove the rational value of a fixed log argument`() {
        val output = optimizeUnary(79, "4 3", argument = "o43\nv0")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 0.75" in output.lines(), output)
    }

    @Test
    fun `an exact NL logistic objective should preserve the domain of its evaluated argument`() {
        val output = optimizeUnary(79, "4 0", argument = "o43\nv0")

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an exact NL logistic in an inactive branch should leave its argument unevaluated`() {
        val output = solveSingleNlRow("o35\no29\nv0\nn1\no79\no43\nn0\nn7", "4 7", "4 0")

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an exact NL logistic should enforce its defining exponential identity`() {
        val cases = listOf(
            Triple("o16\nv0", "v0", "2"),
            Triple("n-2", "n2", "1.0000000000001"),
        )
        for ((negated, argument, value) in cases) {
            val output = solveSingleNlRow("o2\no0\nn1\no44\n$negated\no79\n$argument", "4 $value", "3")

            assertTrue("s UNSATISFIABLE" in output.lines(), output)
        }
    }

    @Test
    fun `an exact NL logistic objective should leave a strict upper bound unattained`() {
        val output = optimizeUnary(79, "0 0 1", logical = "o22\nv0\nn1",
            options = listOf("--param", "nra-work-limit=5000"))

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an exact NL logistic objective should respect a zero work grant`() {
        val output = optimizeUnary(79, "0 1 2", options = listOf("--param", "nra-work-limit=0"))

        assertTrue("s UNKNOWN" in output.lines(), output)
    }

    @Test
    fun `a deeply nested exact NL logistic objective should stop at the work limit`() {
        val output = optimizeUnary(79, "4 0", argument = "o79\n".repeat(5_999) + "v0",
            options = listOf("--statistics", "--param", "nra-work-limit=12000"))

        assertTrue("s UNKNOWN" in output.lines(), output)
        assertTrue("c transcendentalWork=12000" in output.lines(), output)
    }

    @Test
    fun `a numerical NL exponential objective should retain its symbolic value`() {
        val output = optimizeUnary(44, "0 0 0", exact = false, argument = "n2")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("c optimizationStatus=gap-optimum" in output.lines(), output)
        assertTrue("o exp(2)" in output.lines(), output)
    }

    @Test
    fun `a numerical NL logarithm objective should retain its symbolic value`() {
        val output = optimizeUnary(43, "0 1 2", exact = false)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(output.lines().any { it.startsWith("o log(") }, output)
    }

    @Test
    fun `a numerical NL logarithm should reject an evaluated zero argument`() {
        val output = solveSingleNlRow("o43\nn0", "4 0", "4 0", exact = false)

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL logarithm should reject a logically forced zero argument`() {
        val output = solveSingleNlRow("o43\nv0", "1 0", "0 0 1", exact = false, logical = "o24\nv0\nn0")

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL logarithm should allow an inactive zero argument`() {
        val expression = "o35\no29\nv0\nn1\no43\nn0\nn7"

        val output = solveSingleNlRow(expression, "4 7", "4 0", exact = false, nodeLimit = 400)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL base ten logarithm should evaluate in source units`() {
        val output = solveSingleNlRow("o42\nn100", "4 2", "4 0", exact = false)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL power with a fixed base should evaluate its variable exponent`() {
        val output = solveSingleNlRow("o5\nn2\nv0", "4 4", "4 2", exact = false)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL logistic should keep its negative branch in source units`() {
        val output = solveSingleNlRow("o79\nn-2", "4 0.11920292202211755", "4 0", exact = false, nodeLimit = 400)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL sine should attain its upper range with an open argument`() {
        val output = optimizeUnary(41, "3", exact = false)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a numerical NL inverse hyperbolic cosine should include one`() {
        val output = solveSingleNlRow("o52\nn1", "4 0", "4 0", exact = false)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL inverse hyperbolic cosine should reject an argument below one`() {
        val output = solveSingleNlRow("o52\nn0.99999999", "4 0", "4 0", exact = false, nativeWorkLimit = null)

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL inverse hyperbolic tangent should reject both endpoints`() {
        for (endpoint in listOf("-1", "1")) {
            val output = solveSingleNlRow("o47\nn$endpoint", "4 0", "4 0", exact = false, nativeWorkLimit = null)

            assertTrue("s UNSATISFIABLE" in output.lines(), output)
        }
    }

    @Test
    fun `a numerical NL logarithm should retain a tiny positive literal`() {
        val output = optimizeUnary(43, "0 0 0", exact = false, argument = "n1e-300")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a numerical NL logarithm should invert an underflowing exponential`() {
        val output = optimizeUnary(43, "0 0 0", exact = false, argument = "o44\nn-1000")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o -1000" in output.lines(), output)
    }

    @Test
    fun `an inactive numerical NL exponential should allow an undefined quotient`() {
        val expression = "o35\no29\nv0\nn0\no44\no3\nn1\nv0\nn7"

        val output = solveSingleNlRow(expression, "4 7", "4 0", exact = false, nodeLimit = 200)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL exponential should compose with a principal square root`() {
        val output = solveSingleNlRow("o39\no44\nv0", "4 2.718281828459045", "4 2", exact = false)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL row should qualify a symbolic residual within tolerance`() {
        val expression = "o1\no2\no44\nv0\no44\nv0\no44\no2\nn2\nv0"

        val output = solveSingleNlRow(expression, "4 0", "4 1", exact = false)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical NL logical disjunction should accept a decisive operand`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 1 0 0 0 0 1
                 0 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 2 0 0 0 0
                V1 0 0
                o44
                n1
                V2 0 0
                o44
                n2
                L0
                o20
                o23
                v0
                n3
                o24
                o2
                v1
                v1
                v2
                b
                4 0
                """.trimIndent(),
            )
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a two argument arctangent should select the quadrant for a negative abscissa`() {
        val output = solveSingleNlRow("o48\nn1\nn-1", "0 2 3", "4 0")

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a two argument arctangent should preserve negative zero on the branch cut`() {
        val output = optimizeUnary(48, "4 0", argument = "n-0\nn-1")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o product(-1,pi)" in output.lines(), output)
    }

    @Test
    fun `a two argument arctangent on a vertical axis should preserve the sign of the ordinate`() {
        val output = solveSingleNlRow("o48\nn-1\nn0", "0 -2 -1", "4 0")

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a two argument arctangent should preserve a selected negative zero at the origin`() {
        val output = solveSingleNlRow("o48\no35\no22\nv0\nn1\nn-0\nn0\nn-0", "0 -4 -3", "4 0")

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a two argument arctangent should preserve the absolute value zero sign`() {
        val output = solveSingleNlRow("o48\no15\nn-0\nn-1", "0 -4 -3", "4 0")

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a nonzero ordinate should make the zero abscissa sign irrelevant`() {
        val output = solveSingleNlRow("o48\nn1\no64\n2\nn1\nn0\nn1\nv0", "0 1 2", "4 0")

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical two argument arctangent should preserve negative zero at the cut`() {
        val output = optimizeUnary(48, "4 0", exact = false, argument = "n-0\nn-1")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertEquals("o product(-1,pi)", output.lineSequence().last { it.startsWith("o ") })
    }

    @Test
    fun `a numerical two argument arctangent should qualify a nearly vertical angle`() {
        val output = solveSingleNlRow("o48\nn1e200\nn1e-200", "0 1.57 1.58", "4 0", exact = false)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a strictly negative ordinate should exclude the positive angle cut`() {
        val output = solveSingleNlRow(
            "o48\nv0\nn-1", "2 2", "0 -1 0", exact = false,
            logical = "o22\nv0\nn0", nativeWorkLimit = 20000,
        )

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an inactive numerical two argument arctangent should allow an undefined quotient`() {
        val expression = "o35\no29\nv0\nn0\no48\nn1\no3\nn1\nn0\nn2"

        val output = solveSingleNlRow(expression, "4 2", "4 0", exact = false)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical two argument arctangent should attain the open branch cut maximum`() {
        val output = optimizeUnary(48, "3\n3", exact = false, argument = "v0\nv1")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertEquals("o pi", output.lineSequence().last { it.startsWith("o ") })
    }

    @Test
    fun `a numerical two argument arctangent should qualify a row with two bounded operands`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 2 1 0 0 1
                 1 0
                 0 0
                 2 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o48
                v0
                v1
                r
                0 0.6 0.9
                b
                0 1 2
                0 1 2
                """.trimIndent(),
            )
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an arctangent NL objective should attain its maximum on a negative interval`() {
        val output = optimizeUnary(49, "0 -3 -2")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o atan(-2)" in output.lines(), output)
    }

    @Test
    fun `an inverse sine NL objective should attain its maximum across zero`() {
        val output = optimizeUnary(51, "0 -0.5 0.5")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o asin(1/2)" in output.lines(), output)
    }

    @Test
    fun `an inverse cosine NL objective should attain its maximum at the lower end`() {
        val output = optimizeUnary(53, "0 -0.5 0.5")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o acos(-1/2)" in output.lines(), output)
    }

    private fun optimizeUnary(
        opcode: Int,
        bounds: String,
        exact: Boolean = true,
        argument: String = "v0",
        minimize: Boolean = false,
        logical: String? = null,
        options: List<String> = emptyList(),
        gradientCoefficient: String? = null,
    ): String {
        val variables = bounds.lineSequence().count()
        val objective = if (logical == null) argument else "$argument\nL0\n$logical"
        val gradient = gradientCoefficient?.let { "\nG0 1\n0 $it" }.orEmpty()
        val file = File.createTempFile("klause-nl", ".nl").apply {
            deleteOnExit()
            writeText(
                """
                g3 1 1 0
                 $variables 0 1 0 0 ${if (logical == null) 0 else 1}
                 0 1
                 0 0
                 0 $variables 0
                 0 0 0 1
                 0 0 0 0 0
                 0 ${if (gradientCoefficient == null) 0 else 1}
                 0 0
                 0 0 0 0 0
                O0 ${if (minimize) 0 else 1}
                o$opcode
                $objective
                b
                $bounds
                """.trimIndent() + gradient,
            )
        }

        val mode = if (exact) arrayOf("--exact") else arrayOf(
            "--param", "node-limit=100", "--param", "nra-work-limit=100000",
        )
        return captureStdout {
            assertEquals(0, runCli(arrayOf(*mode, *options.toTypedArray(), "-p", "1", "-e", "cp", file.absolutePath)))
        }
    }

    @Test
    fun `an NL disjunction should leave its unused operands unevaluated`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 0 0 0 0 1
                 0 0
                 0 0
                 0 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                L0
                o20
                o24
                v0
                n0
                o29
                o43
                v0
                n0
                b
                4 0
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a singleton NL distinct operation should require a defined operand`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 0 0 0 0 1
                 0 0
                 0 0
                 0 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                L0
                o74
                1
                o43
                v0
                b
                4 0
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
    fun `an empty NL numberof operation should require a defined target`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o60
                1
                o43
                v0
                r
                4 0
                b
                4 0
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
    fun `an NL piecewise-linear term should keep its zero anchor between breakpoints`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 1 1 0 0 1
                 1 0
                 0 0
                 1 0 0
                 0 0 0 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
                C0
                o64
                2
                s1
                n-1
                s3
                v0
                r
                4 -4
                b
                4 -2
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v x0=-2" in output.lines(), output)
    }

    @Test
    fun `native NL unboundedness should retain its verdict with a witness`() {
        val protocol = LinearSourceOutput(format = SourceFormat.AMPL_NL, analytic = true)

        val output = captureStdout {
            protocol.onSolution("v x0=0", objective = null)
            protocol.onComplete(Verdict.UNBOUNDED)
        }

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a common NL expression should preserve the mixed integer objective`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 2 0 1 0 0
                 0 1
                 0 0
                 0 2 0
                 0 0 0 1
                 0 0 0 0 1
                 0 2
                 0 0
                 0 0 1 0 0
                V2 1 0
                1 1
                o5
                v0
                n2
                O0 0
                v2
                b
                4 1.5
                0 1 3
                G0 2
                0 0
                1 0
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 3.25" in output.lines(), output)
        assertTrue(output.lines().any { it == "v x0=3/2 x1=1" || it == "v x0=1.5 x1=1" }, output)
    }
}

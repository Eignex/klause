package com.eignex.klause.cli
import com.eignex.klause.cli.output.linearFeasibilityRowScale
import com.eignex.klause.ir.SourceFormat
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LpModeTest {
    @Test
    fun `an exact quadratic LP should enforce the active row of a fixed indicator`() {
        val output = solveMip(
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
            "--exact",
            suffix = ".lp",
        )

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an exact quadratic LP should reject indicator bounds excluding both binary values`() {
        val output = solveMip(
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
            "--exact",
            suffix = ".lp",
        )

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an exact quadratic LP should render its Boolean guard as a binary value`() {
        val output = solveMip(
            """
            Subject To
                b = 0 -> x >= 2
                [ x^2 ] <= 4
            Bounds
                0 <= x <= 1
            End
            """.trimIndent(),
            "--exact",
            suffix = ".lp",
        )

        assertTrue(output.lines().any { it.startsWith("v b=1 x=") }, output)
    }

    @Test
    fun `an exact LP power with a singleton base of one should have constant value`() {
        val output = solveMip(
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
            "--exact", "--param", "node-limit=20",
            suffix = ".lp",
            engine = null,
        )

        assertPrints(output, "s OPTIMUM FOUND", "o 1")
    }

    @Test
    fun `a numerical LP power should use the singleton integer inside its exponent`() {
        val output = solveMip(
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
            "--param", "node-limit=20",
            suffix = ".lp",
            engine = null,
        )

        assertPrints(output, "s SATISFIABLE", "v x=-2 degree=3")
    }

    @Test
    fun `an integer expression column should return a numerical verdict`() {
        val output = solveMip(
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
            "--param", "nra-work-limit=3000",
            suffix = ".lp",
        )

        assertTrue(output.lineSequence().any { it == "s SATISFIABLE" || it == "s UNKNOWN" }, output)
    }

    @Test
    fun `an exact LP quadratic objective should retain its half multiplier`() {
        val output = solveMip(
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
            "--exact", "--param", "node-limit=20",
            suffix = ".lp",
        )

        assertPrints(output, "s OPTIMUM FOUND", "o 15")
    }

    @Test
    fun `a numerical LP quadratic row should use its full coefficients`() {
        val output = solveMip(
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
            "--param", "node-limit=20",
            suffix = ".lp",
        )

        assertPrints(output, "s OPTIMUM FOUND", "v x=2")
    }

    @Test
    fun `the file extension should select the numerical LP reader`() {
        val output = solveMip(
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
            suffix = ".lp",
        )

        assertPrints(output, "s OPTIMUM FOUND", "o 17", "v x=4 b=0")
        assertTrue("lp-decimal-semantics-v1" in output, output)
    }

    @Test
    fun `the explicit format should select LP exact source semantics`() {
        val output = solveMip(
            """
            Minimize
                x
            Subject To
                3 x = 1
            End
            """.trimIndent(),
            "--format", "lp", "--exact",
            suffix = ".txt",
        )

        assertPrints(output, "s OPTIMUM FOUND", "o 1/3", "v x=1/3", "c optimizationStatus=attained-optimum")
    }

    @Test
    fun `a binary column should keep its two values at positive feasibility tolerance`() {
        val output = solveMip(
            """
            Maximize
                b
            Subject To
            Binaries
                b
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "1",
            suffix = ".lp",
        )

        assertPrints(output, "v b=1", "s OPTIMUM FOUND")
    }

    @Test
    fun `relative tolerance should leave binary columns within their declared type`() {
        val output = solveMip(
            """
            Maximize
                b
            Subject To
            Binaries
                b
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1",
            suffix = ".lp",
        )

        assertPrints(output, "v b=1", "s OPTIMUM FOUND")
    }

    @Test
    fun `relative tolerance should keep an integer equality in a mixed LP model`() {
        val output = solveMip(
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
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1e-7",
            suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `the numerical LP leaf should admit overlapping source tolerance bands`() {
        val output = solveMip(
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
            suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(output.lines().any { it.startsWith("v r=") && it.endsWith(" i=0") }, output)
    }

    @Test
    fun `row scale metadata should distinguish repeated LP labels`() {
        val scale = linearFeasibilityRowScale(SourceFormat.LP, listOf("row", "row"), mapOf(0 to -12, 1 to 5))

        assertEquals("{\"schema\":\"lp-row-scale-v1\",\"base\":2,\"exponents\":{\"0\":-12,\"1\":5}}", scale)
    }

    private fun guarded(objective: String, engine: String?): String = solveMip(
        """
        $objective
        Subject To
            n + m + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 <= 12
            n - m <= 3
        ${(1..9).joinToString("\n") { "    b$it = 1 -> n <= 100" }}
        Bounds
            n free
            m free
        Generals
            n m
        Binaries
            b1 b2 b3 b4 b5 b6 b7 b8 b9
        End
        """.trimIndent(),
        "--exact", "--param", "node-limit=2000",
        suffix = ".lp",
        engine = engine,
    )

    @Test
    fun `probe guarded fixed maximum value`() = assertPrints(guarded("Maximize\n obj: n", "fixed"), "o 7")

    @Test
    fun `probe guarded fixed maximum status`() =
        assertPrints(guarded("Maximize\n obj: n", "fixed"), "s OPTIMUM FOUND")

    @Test
    fun `probe guarded default maximum value`() = assertPrints(guarded("Maximize\n obj: n", null), "o 7")

    @Test
    fun `probe guarded default maximum status`() =
        assertPrints(guarded("Maximize\n obj: n", null), "s OPTIMUM FOUND")

    @Test
    fun `probe guarded fixed minimum status`() =
        assertPrints(guarded("Minimize\n obj: - n", "fixed"), "s OPTIMUM FOUND", "o -7")

    @Test
    fun `probe guarded default minimum status`() =
        assertPrints(guarded("Minimize\n obj: - n", null), "s OPTIMUM FOUND", "o -7")

    private fun curved(objective: String, row: String): String = solveMip(
        "$objective\nSubject To\n $row\nBounds\n 0 <= n <= 9\n 0 <= x <= 0.5\nGenerals\n n\nEnd\n",
        "--param", "node-limit=2000",
        suffix = ".lp",
        engine = null,
    )

    @Test
    fun `probe curved minimum of quarters value`() =
        assertPrints(curved("Minimize\n obj: 0.25 n", "[ n^2 + x^2 ] >= 10"), "o 1")

    @Test
    fun `probe curved minimum of quarters status`() =
        assertPrints(curved("Minimize\n obj: 0.25 n", "[ n^2 + x^2 ] >= 10"), "s OPTIMUM FOUND")

    @Test
    fun `probe curved maximum of quarters value`() =
        assertPrints(curved("Maximize\n obj: 0.25 n", "[ n^2 + x^2 ] <= 10"), "o 0.75")

    @Test
    fun `probe curved maximum of quarters status`() =
        assertPrints(curved("Maximize\n obj: 0.25 n", "[ n^2 + x^2 ] <= 10"), "s OPTIMUM FOUND")

    @Test
    fun `probe curved maximum of units status`() =
        assertPrints(curved("Maximize\n obj: n", "[ n^2 + x^2 ] <= 10"), "s OPTIMUM FOUND", "o 3")
}

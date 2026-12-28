package com.eignex.klause.bench.profile

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.util.ExecutionControl
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class JointRepairLpCaptureTest {
    companion object {
        private lateinit var solveContext: Any

        @BeforeAll
        @JvmStatic
        fun initializeContext() {
            solveContext = Class.forName("com.eignex.klause.lp.engine.LpSolveContext").getConstructor().newInstance()
            NumericalResidualProfile.call(solveContext, "getNumericalDeductions")
        }
    }

    @Test
    fun `observing queries should retain the original numerical deduction policy`() {
        val companion = solveContext.javaClass.getField("Companion").get(null)
        val original = requireNotNull(NumericalResidualProfile.call(companion, "finite", true))

        val observing = JointRepairLpCapture.observingContext(original) { }

        assertEquals(true, NumericalResidualProfile.call(observing, "getNumericalDeductions"))
    }

    @Test
    fun `ray encoding should preserve exact finite bits and signed zero`() {
        val ray = doubleArrayOf(0.0, -0.0, 1.5, Double.MIN_VALUE, Double.MAX_VALUE)

        val encoded = JointRepairLpCapture.rayBits(ray, ray.size)

        assertEquals(listOf("0000000000000000", "8000000000000000", "3ff8000000000000",
            "0000000000000001", "7fefffffffffffff"), encoded)
    }

    @ParameterizedTest
    @ValueSource(strings = ["NaN", "Infinity", "-Infinity"])
    fun `nonfinite ray values should remain unavailable`(value: String) {
        val ray = doubleArrayOf(value.toDouble())

        val encoded = JointRepairLpCapture.rayBits(ray, 1)

        assertNull(encoded)
    }

    @ParameterizedTest
    @CsvSource("0,0", "2,1", "4097,4097")
    fun `unsupported ray dimensions should remain unavailable`(size: Int, rows: Int) {
        val ray = DoubleArray(size)

        val encoded = JointRepairLpCapture.rayBits(ray, rows)

        assertNull(encoded)
    }

    @Test
    fun `missing rays should remain unavailable`() {
        val encoded = JointRepairLpCapture.rayBits(null, 1)

        assertNull(encoded)
    }

    @Test
    fun `root queries and repeated conditions should preserve conditional capacity`() {
        val window = JointRepairLpCapture.ConditionWindow(2)
        val first = Any()
        val second = Any()
        val captured = ArrayList<Int>()

        window.observe(null, capture = captured::add)
        window.observe(first, capture = captured::add)
        window.observe(first, capture = captured::add)
        window.observe(second, capture = captured::add)
        window.observe(Any(), capture = captured::add)

        assertEquals(listOf(0, 1), captured)
        assertEquals(2, window.size)
    }

    @Test
    fun `equal conditions with separate identities should retain separate attempts`() {
        val window = JointRepairLpCapture.ConditionWindow(2)
        val captured = ArrayList<Int>()
        val first = String(charArrayOf('x'))
        val second = String(charArrayOf('x'))

        window.observe(first, capture = captured::add)
        window.observe(second, capture = captured::add)

        assertEquals(listOf(0, 1), captured)
    }

    @Test
    fun `changed model versions should retain a fresh snapshot within the capture cap`() {
        val window = JointRepairLpCapture.ConditionWindow(2)
        val condition = Any()
        val captured = ArrayList<Int>()

        window.observe(condition, "first", capture = captured::add)
        window.observe(condition, "first", capture = captured::add)
        window.observe(condition, "second", capture = captured::add)
        window.observe(condition, "third", capture = captured::add)

        assertEquals(listOf(0, 1), captured)
        assertEquals(2, window.size)
    }

    @Test
    fun `inspect should construct joint linear repair and emit capture artifacts`(@TempDir out: File) {
        val mps = """
            NAME          MIXED
            ROWS
             N  OBJ
             G  R1
             G  R2
             G  R3
            COLUMNS
                M0        'MARKER'                 'INTORG'
                X1        OBJ       2.0
                X1        R1        2.0
                X1        R2        1.0
                X2        OBJ       3.0
                X2        R1        3.0
                X2        R2        2.0
                M1        'MARKER'                 'INTEND'
                Y1        OBJ       1.5
                Y1        R1        1.0
                Y1        R3        1.0
                Y2        OBJ       2.5
                Y2        R2        2.0
                Y2        R3        1.0
            RHS
                RHS1      R1        5.0
                RHS1      R2        4.0
                RHS1      R3        1.5
            BOUNDS
             UP BND1      X1        3.0
             UP BND1      X2        3.0
             UP BND1      Y1        5.0
             UP BND1      Y2        5.0
            ENDATA
        """.trimIndent().encodeToByteArray()
        val options = mapOf(
            "suite" to "fixture",
            "problem" to "mixed",
            "sha256" to sha256(mps),
            "seed" to "1",
            "handoff" to "true",
            "capture-mode" to "joint-before",
            "captures" to "1",
        )
        var stopPolls = 0
        val stop = ExecutionControl { ++stopPolls > 50_000 }
        var activePolls = 0
        val active = ExecutionControl { ++activePolls > 50_000 }

        JointRepairLpCapture.inspect(options, mps, out, stopControl = stop, activeControl = active)

        assertTrue(out.resolve("result.json").isFile)
        assertTrue(out.resolve("source-queries.json").isFile)
    }
}

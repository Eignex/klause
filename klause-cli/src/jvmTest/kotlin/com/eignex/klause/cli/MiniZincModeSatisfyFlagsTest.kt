package com.eignex.klause.cli

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals

@RunWith(Parameterized::class)
class MiniZincModeSatisfyFlagsTest(
    private val label: String,
    private val model: String,
    private val args: List<String>,
    private val expectedSolutions: Int,
    private val expectedTerminal: String?,
) {
    companion object {
        private const val THREE_SOLUTIONS = "var 1..3: x :: output_var; solve satisfy;"
        private const val UNSATISFIABLE = "var 1..1: x :: output_var; constraint int_gt(x, 1); solve satisfy;"

        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun cases(): List<Array<Any?>> = listOf(
            arrayOf("default satisfy", THREE_SOLUTIONS, emptyList<String>(), 1, null),
            arrayOf("-n 1 satisfy", THREE_SOLUTIONS, listOf("-n", "1"), 1, null),
            arrayOf("-n 2 satisfy", THREE_SOLUTIONS, listOf("-n", "2"), 2, null),
            arrayOf("-n 3 satisfy", THREE_SOLUTIONS, listOf("-n", "3"), 3, null),
            arrayOf("-n 5 satisfy", THREE_SOLUTIONS, listOf("-n", "5"), 3, "=========="),
            arrayOf("-a satisfy", THREE_SOLUTIONS, listOf("-a"), 3, "=========="),
            arrayOf("default unsat", UNSATISFIABLE, emptyList<String>(), 0, "=====UNSATISFIABLE====="),
            arrayOf("-a unsat", UNSATISFIABLE, listOf("-a"), 0, "=====UNSATISFIABLE====="),
            arrayOf("-n 5 unsat", UNSATISFIABLE, listOf("-n", "5"), 0, "=====UNSATISFIABLE====="),
        )
    }

    @Test
    fun `flatzinc satisfy flags should match expected solution count and terminator`() {
        val out = solveFlatZinc(model, *args.toTypedArray())
        val lines = out.lines()

        assertEquals(expectedSolutions, lines.count { it == "----------" }, "$label: $out")
        assertEquals(expectedTerminal == "==========", "==========" in lines, "$label: $out")
        assertEquals(expectedTerminal == "=====UNSATISFIABLE=====", "=====UNSATISFIABLE=====" in lines, "$label: $out")
    }
}

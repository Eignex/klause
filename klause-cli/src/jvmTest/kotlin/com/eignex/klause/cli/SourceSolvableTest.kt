package com.eignex.klause.cli
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class SourceSolvableTest(private val direction: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun directions(): List<String> = listOf("minimize", "maximize")
    }

    @Test
    fun `XCSP optimization should publish exact source units beyond binary64 integer precision`() {
        val source = sourceFile(
            ".xml",
            """
            <instance format="XCSP3" type="COP">
              <variables><var id="x">1999999999..2000000000</var></variables>
              <objectives><$direction type="sum">
                <list>x</list><coeffs>2000000001</coeffs>
              </$direction></objectives>
            </instance>
            """.trimIndent(),
        )
        val output = captureStdout {
            main(arrayOf("--format", "xcsp3", "-e", "cp", "-p", "1", source.absolutePath))
        }

        val objective = if (direction == "maximize") "4000000002000000000" else "3999999999999999999"
        val value = if (direction == "maximize") "2000000000" else "1999999999"
        assertPrints(output, "o $objective", "s OPTIMUM FOUND")
        assertTrue("<values> $value </values>" in output, output)
    }
}

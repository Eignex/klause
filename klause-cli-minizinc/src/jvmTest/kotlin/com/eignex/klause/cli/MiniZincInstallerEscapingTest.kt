package com.eignex.klause.cli

import com.eignex.klause.cli.minizinc.MiniZincInstaller
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class MiniZincInstallerEscapingTest(
    private val path: String,
    private val escaped: String,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{1}")
        fun cases(): List<Array<Any>> = listOf(
            arrayOf("cli${1.toChar()}bin", """cli\u0001bin"""),
            arrayOf("""C:\Program Files\Klause\klause.exe""", """C:\\Program Files\\Klause\\klause.exe"""),
        )
    }

    @Test
    fun `solver config escapes special characters in executable paths`() {
        val json = MiniZincInstaller.renderSolverConfig(path)

        assertTrue(""""executable": "$escaped"""" in json, json)
    }
}

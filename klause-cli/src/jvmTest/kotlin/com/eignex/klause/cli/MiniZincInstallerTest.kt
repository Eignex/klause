package com.eignex.klause.cli

import com.eignex.klause.cli.minizinc.EmbeddedMznLib
import com.eignex.klause.cli.minizinc.MiniZincInstaller
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class MiniZincInstallerTest {
    @Test
    fun `minizinc install writes solver config and library and uninstall removes them`() {
        val tempDir = Files.createTempDirectory("klause-mzn-install").toFile()
        try {
            acceptedCli(
                "minizinc", "install", "--dir", tempDir.absolutePath, "--executable", "/usr/local/bin/klause",
            )

            val mscFile = tempDir.resolve("solvers/klause.msc")
            val libDir = tempDir.resolve("klause")
            assertTrue(mscFile.isFile, "missing klause.msc")
            assertTrue(libDir.resolve("redefinitions.mzn").isFile, "missing redefinitions.mzn")
            assertEquals(EmbeddedMznLib.files.size, libDir.listFiles()?.count { it.extension == "mzn" })

            val mscText = mscFile.readText()
            assertMentions(
                mscText,
                """"id": "${BuildInfo.ID}"""", """"version": "${BuildInfo.VERSION}"""",
                """"executable": "/usr/local/bin/klause"""", """"mznlib": "../klause"""",
                """"--engine"""", """"--exact"""",
            )

            acceptedCli("minizinc", "uninstall", "--dir", tempDir.absolutePath)
            assertFalse(mscFile.exists())
            assertFalse(libDir.exists())

            val secondOut = acceptedCli("minizinc", "uninstall", "--dir", tempDir.absolutePath)
            assertTrue("No Klause MiniZinc installation found" in secondOut, secondOut)
        } finally {
            tempDir.deleteRecursively()
        }
    }

    @Test
    fun `solver config escapes special characters in executable paths`() {
        val cases = listOf(
            "cli${1.toChar()}bin" to """cli\u0001bin""",
            """C:\Program Files\Klause\klause.exe""" to """C:\\Program Files\\Klause\\klause.exe""",
        )
        for ((path, escaped) in cases) {
            val json = MiniZincInstaller.renderSolverConfig(path)
            assertTrue(""""executable": "$escaped"""" in json, json)
        }
    }
}

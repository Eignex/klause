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
    fun `embedded minizinc library includes redefinitions and native predicate files`() {
        assertTrue("redefinitions.mzn" in EmbeddedMznLib.files)
        assertTrue("fzn_all_different_int.mzn" in EmbeddedMznLib.files)
        assertTrue(EmbeddedMznLib.files.size >= 30, "expected full predicate library, got ${EmbeddedMznLib.files.size}")
    }

    @Test
    fun `minizinc install writes solver config and library and uninstall removes them`() {
        val tempDir = Files.createTempDirectory("klause-mzn-install").toFile()
        try {
            var installCode = -1
            val installOut = captureStdout {
                installCode = runCli(
                    arrayOf(
                        "minizinc",
                        "install",
                        "--dir",
                        tempDir.absolutePath,
                        "--executable",
                        "/usr/local/bin/klause",
                    ),
                )
            }
            assertEquals(0, installCode, installOut)

            val mscFile = tempDir.resolve("solvers/klause.msc")
            val libDir = tempDir.resolve("klause")
            assertTrue(mscFile.isFile, "missing klause.msc")
            assertTrue(libDir.resolve("redefinitions.mzn").isFile, "missing redefinitions.mzn")
            assertEquals(EmbeddedMznLib.files.size, libDir.listFiles()?.count { it.extension == "mzn" })

            val mscText = mscFile.readText()
            assertTrue("\"id\": \"${BuildInfo.ID}\"" in mscText, mscText)
            assertTrue("\"version\": \"${BuildInfo.VERSION}\"" in mscText, mscText)
            assertTrue("\"executable\": \"/usr/local/bin/klause\"" in mscText, mscText)
            assertTrue("\"mznlib\": \"../klause\"" in mscText, mscText)
            assertTrue("\"--engine\"" in mscText, mscText)
            assertTrue("\"--exact\"" in mscText, mscText)

            var uninstallCode = -1
            val uninstallOut = captureStdout {
                uninstallCode = runCli(arrayOf("minizinc", "uninstall", "--dir", tempDir.absolutePath))
            }
            assertEquals(0, uninstallCode, uninstallOut)
            assertFalse(mscFile.exists())
            assertFalse(libDir.exists())

            var secondUninstallCode = -1
            val secondOut = captureStdout {
                secondUninstallCode = runCli(arrayOf("minizinc", "uninstall", "--dir", tempDir.absolutePath))
            }
            assertEquals(0, secondUninstallCode, secondOut)
            assertTrue("No Klause MiniZinc installation found" in secondOut, secondOut)
        } finally {
            tempDir.deleteRecursively()
        }
    }

    @Test
    fun `solver config escapes control characters in executable paths`() {
        val json = MiniZincInstaller.renderSolverConfig("cli${1.toChar()}bin")

        assertTrue(""""executable": "cli\u0001bin"""" in json, json)
    }

    @Test
    fun `solver config escapes backslashes and quotes in executable paths`() {
        val json = MiniZincInstaller.renderSolverConfig("""C:\Program Files\Klause\klause.exe""")

        assertTrue(""""executable": "C:\\Program Files\\Klause\\klause.exe"""" in json, json)
    }
}

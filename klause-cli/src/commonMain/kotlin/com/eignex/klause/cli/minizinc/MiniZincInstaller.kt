package com.eignex.klause.cli.minizinc

import com.eignex.klause.cli.BuildInfo
import com.eignex.klause.cli.output.jsonString
import com.eignex.klause.cli.usageError
import com.eignex.klause.solver.plan.FiniteEngine

internal data class MiniZincInstallResult(
    val configPath: String,
    val libraryDir: String,
    val executablePath: String,
    val fileCount: Int,
)

internal data class MiniZincUninstallResult(
    val configPath: String,
    val libraryDir: String,
    val removedConfig: Boolean,
    val removedLibrary: Boolean,
)

internal object MiniZincInstaller {
    // The order the MiniZinc IDE lists them in, the same as the shipped `klause.msc`.
    private val engineChoices = listOf(
        FiniteEngine.MIXED,
        FiniteEngine.BACKTRACK,
        FiniteEngine.FIXED,
        FiniteEngine.LOCAL_SEARCH,
        FiniteEngine.ALNS,
    )

    fun install(targetDir: String?, executableOverride: String?): MiniZincInstallResult {
        val baseDir = (targetDir ?: defaultMiniZincDir()).trimEnd('/', '\\')
        val executable = executableOverride?.takeIf { it.isNotBlank() }
            ?: detectSelfExecutablePath()
            ?: usageError("could not determine the Klause executable path; pass --executable <path>")
        val sep = pathSeparator()
        val libraryDir = "$baseDir${sep}klause"
        val solversDir = "$baseDir${sep}solvers"
        val configPath = "$solversDir${sep}klause.msc"

        ensureDirectory(libraryDir)
        for ((name, content) in EmbeddedMznLib.files) {
            writeTextFile("$libraryDir$sep$name", content)
        }
        ensureDirectory(solversDir)
        writeTextFile(configPath, renderSolverConfig(executable))

        return MiniZincInstallResult(
            configPath = configPath,
            libraryDir = libraryDir,
            executablePath = executable,
            fileCount = EmbeddedMznLib.files.size,
        )
    }

    fun uninstall(targetDir: String?): MiniZincUninstallResult {
        val baseDir = (targetDir ?: defaultMiniZincDir()).trimEnd('/', '\\')
        val sep = pathSeparator()
        val libraryDir = "$baseDir${sep}klause"
        val configPath = "$baseDir${sep}solvers${sep}klause.msc"
        val removedConfig = deleteFileIfExists(configPath)
        val removedLibrary = deleteDirectoryRecursively(libraryDir)
        return MiniZincUninstallResult(
            configPath = configPath,
            libraryDir = libraryDir,
            removedConfig = removedConfig,
            removedLibrary = removedLibrary,
        )
    }

    internal fun renderSolverConfig(executablePath: String): String = buildString {
        appendLine("{")
        appendLine("""  "id": ${jsonString(BuildInfo.ID)},""")
        appendLine("""  "name": ${jsonString(BuildInfo.NAME)},""")
        appendLine("""  "description": "SMT-flavored finite-domain solver in Kotlin",""")
        appendLine("""  "version": ${jsonString(BuildInfo.VERSION)},""")
        appendLine("""  "mznlib": "../klause",""")
        appendLine("""  "executable": ${jsonString(executablePath)},""")
        appendLine("""  "tags": ["cp", "int", "finite-domain"],""")
        appendLine("""  "stdFlags": ["-a", "-n", "-s", "-v", "-t", "-r", "-p", "-f"],""")
        appendLine("""  "extraFlags": [""")
        appendLine(
            """    ["--engine", "Solving engine", """ +
                """"opt:${engineChoices.joinToString(":") { it.id }}", "${FiniteEngine.DEFAULT.id}"],""",
        )
        appendLine(
            """    ["--presolve", "Presolve strength", """ +
                """"opt:default:off:conservative:aggressive", "default"],""",
        )
        appendLine(
            """    ["--lp", "LP relaxation ceiling", """ +
                """"opt:aggressive:default:conservative:off", "aggressive"],""",
        )
        appendLine("""    ["--exact", "Certify LP deductions and real completions exactly", "bool", "false"],""")
        appendLine("""    ["--reproducible", "Schedule work deterministically on one core", "bool", "false"]""")
        appendLine("  ],")
        appendLine("""  "supportsMzn": false,""")
        appendLine("""  "supportsFzn": true,""")
        appendLine("""  "needsSolns2Out": true,""")
        appendLine("""  "needsMznExecutable": false,""")
        appendLine("""  "needsStdlibDir": false,""")
        appendLine("  \"isGUIApplication\": false")
        appendLine("}")
    }
}

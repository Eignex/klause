package com.eignex.klause.bench.metric

import com.eignex.klause.bench.report.Reports
import com.eignex.lab.bench.WorkspaceChecksums
import kotlinx.serialization.Serializable
import java.io.File
import java.nio.file.Path
import java.security.MessageDigest

@Serializable
internal data class BuildProvenance(
    val distribution: Map<String, String>,
    val runtime: Map<String, String>,
    val runtimeOptions: Map<String, String>,
    val osName: String,
    val osArch: String,
    val harness: Map<String, String> = emptyMap(),
) {
    val fingerprint: String get() = sha256(Reports.json.encodeToString(this).toByteArray())
}

internal object InstalledBuild {
    // The installed distribution and runtime stay fixed for the process.
    val current: BuildProvenance by lazy {
        val environment = System.getenv()
        capture(SolverInvocation.klauseCliBin(), javaHome(environment), environment)
    }

    private fun javaHome(environment: Map<String, String>): File {
        val java = environment["JAVA_HOME"]?.let { File(it, "bin/java") }
            ?: environment["PATH"].orEmpty().split(File.pathSeparator)
                .map { File(it, "java") }.firstOrNull { it.canExecute() }
            ?: error("No Java runtime on JAVA_HOME or PATH")
        return java.canonicalFile.parentFile.parentFile
    }

    fun capture(launcher: File, javaHome: File, environment: Map<String, String>): BuildProvenance {
        require(launcher.isFile) { "Missing installed CLI: $launcher" }
        val distribution = launcher.canonicalFile.parentFile.parentFile
        require(File(distribution, "lib").isDirectory) { "Missing installed CLI libraries: $distribution" }
        require(File(javaHome, "bin/java").isFile) { "Missing Java runtime: $javaHome" }
        return BuildProvenance(
            distribution = hashes(distribution, WorkspaceChecksums.directory(environment)),
            runtime = hashes(javaHome, WorkspaceChecksums.directory(environment)),
            runtimeOptions = runtimeOptions(environment),
            osName = System.getProperty("os.name"),
            osArch = System.getProperty("os.arch"),
        )
    }

    private fun hashes(root: File, cacheDirectory: Path?): Map<String, String> =
        WorkspaceChecksums(root.toPath(), cacheDirectory).use { checksums ->
            root.walkTopDown().filter { it.isFile }
                .sortedBy { it.relativeTo(root).invariantSeparatorsPath }
                .associate { file ->
                    file.relativeTo(root).invariantSeparatorsPath to checksums.checksum(file.toPath())
                }
        }
}

internal fun runtimeOptions(environment: Map<String, String>): Map<String, String> =
    RUNTIME_OPTIONS.mapNotNull { name ->
        environment[name]?.let { value ->
            val normalized = if (name == "LD_LIBRARY_PATH") {
                value
            } else {
                OPTION_WORD.findAll(value)
                    .map { it.value }.filterNot { word ->
                        val option = word.trimStart('\'', '"')
                        option.startsWith("-Dklause.bench.cache=") ||
                            option.startsWith("-Dklause.bench.corpusCache=") ||
                            option.startsWith("-Dklause.bench.corpus.shared=") ||
                            option.startsWith("-Dklause.workspace.root=")
                    }.joinToString(" ")
            }
            normalized.takeIf { it.isNotEmpty() }?.let { name to it }
        }
    }.toMap()

private val OPTION_WORD = Regex("""(?:[^\s"'\\]|\\.|"(?:[^"\\]|\\.)*"|'[^']*')+""")

private val RUNTIME_OPTIONS = listOf(
    "JAVA_OPTS",
    "KLAUSE_CLI_OPTS",
    "KLAUSE_CLI_PREFLIGHT_OPTS",
    "KLAUSE_DEBUG",
    "JAVA_TOOL_OPTIONS",
    "JDK_JAVA_OPTIONS",
    "_JAVA_OPTIONS",
    "LD_LIBRARY_PATH",
)

internal fun sha256(bytes: ByteArray): String = hex(MessageDigest.getInstance("SHA-256").digest(bytes))

private fun hex(bytes: ByteArray): String = bytes.joinToString("") {
    (it.toInt() and 0xFF).toString(16).padStart(2, '0')
}

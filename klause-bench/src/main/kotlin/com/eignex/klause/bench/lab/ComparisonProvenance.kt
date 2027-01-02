package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.BuildProvenance
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.report.Reports
import com.eignex.lab.bench.WorkspaceChecksums
import java.io.File
import java.nio.file.Path
import java.util.jar.JarFile

internal object ComparisonProvenance {
    internal data class Identities(val harness: Map<String, String>, val libraries: Map<String, String>) {
        val harnessFingerprint: String get() = fingerprint(harness)
        val libraryFingerprint: String get() = fingerprint(libraries)
        val retained: Map<String, String> get() = harness.mapKeys { "classes/${it.key}" } +
            libraries.mapKeys { "classpath/${it.key}" }

        fun controls(build: BuildProvenance): Map<String, String> = mapOf(
            "runtimeFingerprint" to runtimeFingerprint(build),
            "harnessFingerprint" to harnessFingerprint,
            "libraryFingerprint" to libraryFingerprint,
        )
    }

    val current: Identities by lazy {
        capture(
            File(ComparisonProvenance::class.java.protectionDomain.codeSource.location.toURI()),
            System.getProperty("java.class.path").split(File.pathSeparator).map(::File),
        )
    }

    fun runtimeFingerprint(build: BuildProvenance): String = build.copy(
        distribution = build.distribution.filterKeys { !solverArtifact(it) },
        harness = emptyMap(),
        runtimeOptions = (build.runtimeOptions - "KLAUSE_CLI_OPTS" - "KLAUSE_CLI_PREFLIGHT_OPTS")
            .mapValues { (key, value) ->
                if (key == "lab.cli.args") CLI_RECORDING_PATH.replace(value, "$1<cli-recording>") else value
            },
    ).fingerprint

    internal fun capture(
        location: File,
        classpath: List<File>,
        cacheDirectory: Path? = WorkspaceChecksums.directory(),
    ): Identities {
        val root = location.canonicalFile
        return WorkspaceChecksums(root.toPath(), cacheDirectory).use { checksums ->
            val classes = if (root.isDirectory) {
                root.resolve(PREFIX).walkTopDown().filter { it.isFile && harnessEntry(it.name) }
                    .map { it.relativeTo(root).invariantSeparatorsPath to checksums.checksum(it.toPath()) }.toList()
            } else {
                JarFile(root).use { jar ->
                    jar.entries().asSequence()
                        .filter { it.name.startsWith(PREFIX) && harnessEntry(it.name) }
                        .map { entry ->
                            entry.name to jar.getInputStream(entry).use { sha256(it.readBytes()) }
                        }.toList()
                }
            }
            require(classes.any { it.first.endsWith(".class") }) { "Bench harness classes unavailable at $location" }
            val libraries = classpath.map(File::getCanonicalFile)
                .filter { it.isFile && it.extension == "jar" && it != root && !solverLibrary(it.name) }
                .mapIndexed { index, file -> "$index/${file.name}" to checksums.checksum(file.toPath()) }.toMap()
            require(libraries.isNotEmpty()) { "Bench runtime libraries unavailable" }
            Identities(classes.sortedBy { it.first }.toMap(), libraries)
        }
    }

    private fun harnessEntry(name: String) = name.endsWith(".class") || name.endsWith(".tsv")

    // The hashes of these files identify the revision rather than the runtime.
    internal fun solverArtifact(path: String): Boolean =
        path.substringAfterLast('/').let { solverLibrary(it) || it == "klause-cli.aot" }

    private fun solverLibrary(name: String): Boolean =
        SOLVER_MODULES.any { name.startsWith("$it-jvm-") } && name.endsWith(".jar")

    private fun fingerprint(hashes: Map<String, String>): String =
        sha256(Reports.json.encodeToString(hashes).toByteArray())

    private const val PREFIX = "com/eignex/klause/bench/"
    private val SOLVER_MODULES = listOf(
        "klause",
        "klause-core",
        "klause-cp",
        "klause-dsl",
        "klause-exact-linear",
        "klause-format-discrete",
        "klause-format-flatzinc",
        "klause-format-math",
        "klause-format-smtlib",
        "klause-localsearch",
        "klause-lp",
        "klause-numerical",
        "klause-polynomial",
        "klause-portfolio",
        "klause-presolve",
        "klause-simplex",
        "klause-simplex-exact",
        "klause-smt",
        "klause-solver",
        "klause-transcendental",
        "klause-cli",
        "klause-cli-core",
        "klause-cli-minizinc",
        "klause-cli-mip",
        "klause-cli-sat",
        "klause-cli-smt",
    )

    private val CLI_RECORDING_PATH = Regex(
        """(?m)^("?-XX:StartFlightRecording=filename=)[^,"\r\n]*/out/report/cli\.jfr(?=[,"\r\n]|$)""",
    )
}

package com.eignex.klause.bench.metric

import com.eignex.klause.bench.source.CorpusFetcher
import java.io.File

internal object NativeCliBuild {
    private val mac = System.getProperty("os.name").startsWith("Mac")
    private val arm = System.getProperty("os.arch") in setOf("aarch64", "arm64")
    val runtimeName = when {
        mac && arm -> "kotlin-native-macos-arm64"
        mac -> error("The Native macOS benchmark requires Apple Silicon")
        arm -> "kotlin-native-linux-arm64"
        else -> "kotlin-native-linux-x86_64"
    }

    fun executable(root: File = CorpusFetcher.workspaceRoot()): File {
        val target = when {
            mac -> "macosArm64"
            arm -> "linuxArm64"
            else -> "linuxX64"
        }
        val variant = if (mac) "labReleaseExecutable" else "releaseExecutable"
        val dir = root.resolve("klause-cli/build/bin/$target/$variant")
        return listOf("klause-cli.kexe", "klause-cli").map(dir::resolve).single { it.isFile }
    }

    fun capture(
        executable: File = executable(),
        libraries: List<File>? = null,
        harness: Map<String, String>,
        environment: Map<String, String> = System.getenv(),
    ): BuildProvenance {
        require(executable.isFile) { "Missing Native CLI: $executable" }
        require(harness.isNotEmpty()) { "Native qualification requires the executing harness identity" }
        return BuildProvenance(
            distribution = mapOf(executable.name to hash(executable)),
            runtime = if (mac && libraries == null) macRuntime(executable) else
                (libraries ?: linuxLibraries(executable)).map(File::getCanonicalFile).distinct().sortedBy(File::getPath)
                .associate { it.path to hash(it) },
            runtimeOptions = runtimeOptions(environment).filterKeys { it in setOf("KLAUSE_DEBUG", "LD_LIBRARY_PATH") } +
                ("cliRuntime" to runtimeName),
            osName = System.getProperty("os.name"),
            osArch = System.getProperty("os.arch"),
            harness = harness,
        )
    }

    // macOS ships system libraries through dyld's shared cache. Bind the OS build and Mach-O load commands.
    private fun macRuntime(executable: File): Map<String, String> {
        require(System.getProperty("os.arch") in setOf("aarch64", "arm64"))
        fun output(vararg command: String): String {
            val process = ProcessBuilder(*command).redirectErrorStream(true).start()
            val text = process.inputStream.bufferedReader().use { it.readText() }
            require(process.waitFor() == 0) { text }
            return text.trim()
        }
        val build = output("/usr/bin/sw_vers", "-buildVersion")
        val entries = output("/usr/bin/otool", "-L", executable.canonicalPath).lines().drop(1).map { it.trim() }
        require(build.isNotBlank() && entries.isNotEmpty())
        return buildMap {
            put("macOS-build", sha256(build.toByteArray()))
            for (entry in entries) {
                val path = entry.substringBefore(" (")
                require(path.startsWith("/usr/lib/") || path.startsWith("/System/Library/")) { entry }
                put(path, sha256(entry.toByteArray()))
            }
        }
    }

    fun libraryPaths(output: String): List<File> {
        require("not found" !in output) { "Unresolved Native runtime dependency" }
        return output.lineSequence().mapNotNull { line ->
            LIBRARY_PATH.find(line)?.groupValues?.get(1)?.let(::File)
        }.distinct().toList()
    }

    fun harnessIdentity(root: File = CorpusFetcher.workspaceRoot()): Map<String, String> = buildMap {
        val trees = mapOf(
            "bench" to root.resolve("klause-bench/build/install/klause-bench-cli"),
            "jvm" to File(System.getProperty("java.home")),
        )
        for ((name, tree) in trees) {
            require(tree.isDirectory) { "Missing Native qualification harness: $tree" }
            for (file in tree.walkTopDown().filter(File::isFile).sortedBy { it.relativeTo(tree).path }) {
                put("$name/${file.relativeTo(tree).invariantSeparatorsPath}", hash(file))
            }
        }
    }

    fun treeIdentity(tree: File): Map<String, String> {
        require(tree.isDirectory) { "Missing caller runtime: $tree" }
        return tree.walkTopDown().filter(File::isFile).sortedBy { it.relativeTo(tree).path }
            .associate { it.relativeTo(tree).invariantSeparatorsPath to hash(it) }
    }

    private fun linuxLibraries(executable: File): List<File> {
        require(System.getProperty("os.name") == "Linux") { "Native CLI qualification requires Linux" }
        val process = ProcessBuilder("timeout", "10", "ldd", executable.canonicalPath).redirectErrorStream(true).start()
        val output = process.inputStream.bufferedReader().use { it.readText() }
        require(process.waitFor() == 0) { "Cannot inspect Native runtime dependencies: $output" }
        return libraryPaths(output).also { require(it.isNotEmpty()) { "Native runtime dependencies are unavailable" } }
    }

    private fun hash(file: File): String = SolveEvidence.fileHashes(mapOf("file" to file)).getValue("file")

    private val LIBRARY_PATH = Regex("""(?:=>\s+)?(/\S+)\s+\(""")
}

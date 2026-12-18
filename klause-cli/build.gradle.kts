import java.nio.file.Files

plugins {
    id("com.eignex.cli")
}

eignexBuild { jvmToolchain.set(25) }

// The JVM test job passes -Plint=false because the lint job owns detekt and KDoc checks.
eignexLint { enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true)) }

// Build identity, mirrored by the MiniZinc solver configurations checked below. These feed the
// generated BuildInfo that `--version` reports; release builds pass `-PciVersion`.
val cliAppName = "Klause"
val cliAppId = "com.eignex.klause"
val baseCliVersion = "0.0.1"
val cliVersion = providers.gradleProperty("ciVersion").orElse(baseCliVersion)

eignexCli {
    mainClass.set("com.eignex.klause.cli.MainKt")
    entryPoint.set("com.eignex.klause.cli.main")
    appName.set(cliAppName)
    appId.set(cliAppId)
    version.set(cliVersion)
    releaseAssetPrefix.set("klause")
}

// MiniZinc reports the solver id, name and version from the .msc while the CLI reports them from
// BuildInfo, so the two can disagree with nothing failing until someone compares `--version`
// against `minizinc --solvers`. Assert both solver configs agree with the base build identity.
val mznSolverConfig =
    rootProject.layout.projectDirectory.file("klause-mzn-lib/share/minizinc/solvers/klause.msc")
val mznLsSolverConfig =
    rootProject.layout.projectDirectory.file("klause-mzn-lib/share/minizinc/solvers/klause-ls.msc")

val checkMznSolverConfig = tasks.register("checkMznSolverConfig") {
    group = "verification"
    description = "Asserts the MiniZinc solver configurations agree with the CLI build identity."
    val msc = mznSolverConfig
    val lsMsc = mznLsSolverConfig
    val expected = mapOf("id" to cliAppId, "name" to cliAppName, "version" to baseCliVersion)
    val expectedLs = mapOf("id" to "$cliAppId.ls", "version" to baseCliVersion)
    inputs.file(msc)
    inputs.file(lsMsc)
    inputs.property("expected", expected)
    inputs.property("expectedLs", expectedLs)
    doLast {
        fun checkConfig(file: File, wantFields: Map<String, String>) {
            @Suppress("UNCHECKED_CAST")
            val config = groovy.json.JsonSlurper().parse(file) as Map<String, Any?>
            val drift = wantFields.mapNotNull { (field, want) ->
                val got = config[field]
                if (got == want) null else "  $field: .msc has \"$got\", the build declares \"$want\""
            }
            if (drift.isNotEmpty()) {
                throw GradleException(
                    "${file.name} disagrees with the CLI build identity:\n" + drift.joinToString("\n"),
                )
            }
        }
        checkConfig(msc.asFile, expected)
        checkConfig(lsMsc.asFile, expectedLs)
    }
}

tasks.named("check") { dependsOn(checkMznSolverConfig) }

// Embeds the MiniZinc predicate library so `klause minizinc install` works from a standalone binary.
val mznLibSourceDir = rootProject.layout.projectDirectory.dir("klause-mzn-lib/share/minizinc/klause")
val embeddedMznLibDir = layout.buildDirectory.dir("generated/mznLib/kotlin")

val generateEmbeddedMznLib = tasks.register("generateEmbeddedMznLib") {
    group = "build"
    description = "Embeds klause-mzn-lib predicate files into Kotlin source for `klause minizinc install`."
    val srcDir = mznLibSourceDir
    val outDir = embeddedMznLibDir
    inputs.dir(srcDir).withPathSensitivity(PathSensitivity.RELATIVE)
    outputs.dir(outDir)
    doLast {
        fun escapeChunks(text: String): List<String> {
            val chunks = mutableListOf<String>()
            val current = StringBuilder()
            for (ch in text) {
                val escaped = when (ch) {
                    '\\' -> "\\\\"
                    '"' -> "\\\""
                    '$' -> "\\$"
                    '\n' -> "\\n"
                    '\r' -> "\\r"
                    '\t' -> "\\t"
                    else -> ch.toString()
                }
                if (current.length + escaped.length > 80) {
                    chunks += current.toString()
                    current.clear()
                }
                current.append(escaped)
            }
            if (current.isNotEmpty() || chunks.isEmpty()) chunks += current.toString()
            return chunks
        }
        val mznFiles = srcDir.asFile.listFiles()
            ?.filter { it.isFile && it.extension == "mzn" }
            ?.sortedBy { it.name }
            ?: emptyList()
        val target = outDir.get().asFile.resolve("com/eignex/klause/cli/minizinc/EmbeddedMznLib.kt")
        target.parentFile.mkdirs()
        target.writeText(
            buildString {
                appendLine("package com.eignex.klause.cli.minizinc")
                appendLine()
                appendLine("internal object EmbeddedMznLib {")
                appendLine("    val files: Map<String, String> = linkedMapOf(")
                for (file in mznFiles) {
                    val chunks = escapeChunks(file.readText(Charsets.UTF_8))
                    appendLine("        \"${file.name}\" to listOf(")
                    for (chunk in chunks) {
                        appendLine("            \"$chunk\",")
                    }
                    appendLine("        ).joinToString(\"\"),")
                }
                appendLine("    )")
                appendLine("}")
            },
            Charsets.UTF_8,
        )
    }
}

kotlin {
    jvm()
    // Windows uses the JVM distribution, since MinGW would need its own filesystem actuals.
    // Linux x64 plus the current host native target are always enabled; full matrix is opt-in via -Ptargets.full.
    val fullTargets = providers.gradleProperty("targets.full").isPresent
    val hostTarget = org.jetbrains.kotlin.konan.target.HostManager.host
    linuxX64()
    if (fullTargets || hostTarget == org.jetbrains.kotlin.konan.target.KonanTarget.LINUX_ARM64) {
        linuxArm64()
    }
    if (fullTargets || hostTarget == org.jetbrains.kotlin.konan.target.KonanTarget.MACOS_ARM64) {
        macosArm64()
    }

    sourceSets {
        commonMain {
            kotlin.srcDir(generateEmbeddedMznLib)
            dependencies {
                implementation("com.eignex:util:0.0.1-ci.49657397191.1-20261215.215943-1")
                implementation(project(":klause"))
                implementation("co.touchlab:kermit:2.1.0")
                implementation("com.github.ajalt.clikt:clikt:5.2.1")
                // SolveStats exposes kumulant summary types, rendered as %%%mzn-stat lines.
                implementation("com.eignex:kumulant:0.3.4-20261215.110238-156")
            }
        }
    }
}

// A solve of seconds never repays the optimizing compiler; JAVA_OPTS or KLAUSE_CLI_OPTS can raise the tier for
// long runs.
tasks.withType<CreateStartScripts>().configureEach {
    doFirst { defaultJvmOpts = (defaultJvmOpts ?: emptyList()) + "-XX:TieredStopAtLevel=1" }
}

// Installs the host native executable as `<installDir>/klause` (default: `~/.local/bin/klause`).
afterEvaluate {
    val host = org.jetbrains.kotlin.konan.target.HostManager.host
    val installDirProvider = providers.gradleProperty("installDir")
        .orElse(providers.systemProperty("user.home").map { "$it/.local/bin" })

    fun registerNativeInstall(taskName: String, buildType: org.jetbrains.kotlin.gradle.plugin.mpp.NativeBuildType) {
        val label = buildType.name.lowercase()
        val hostTarget = kotlin.targets
            .withType<org.jetbrains.kotlin.gradle.plugin.mpp.KotlinNativeTarget>()
            .firstOrNull { it.konanTarget == host }
        val binary = hostTarget?.binaries
            ?.filterIsInstance<org.jetbrains.kotlin.gradle.plugin.mpp.Executable>()
            ?.firstOrNull { it.buildType == buildType }

        tasks.register(taskName) {
            group = "distribution"
            description = "Builds and installs the $label native CLI binary to ~/.local/bin/klause (override with -PinstallDir)."
            if (binary != null) {
                dependsOn(binary.linkTaskProvider)
                val sourceFile = binary.outputFile
                val targetDir = installDirProvider
                inputs.file(sourceFile)
                outputs.file(targetDir.map { File(it, "klause") })
                doLast {
                    val destDir = File(targetDir.get())
                    destDir.mkdirs()
                    val dest = File(destDir, "klause")
                    // Delete first so a previous symlink from `installJvm` is replaced rather than followed.
                    Files.deleteIfExists(dest.toPath())
                    sourceFile.copyTo(dest, overwrite = true)
                    dest.setExecutable(true)
                    logger.lifecycle("Installed Klause ($label) to ${dest.absolutePath}")
                }
            } else {
                val hostName = host.name
                doLast {
                    throw GradleException(
                        "No native executable target is available for host `$hostName`. " +
                            "Use `:klause-cli:installJvmDist` on Windows.",
                    )
                }
            }
        }
    }

    registerNativeInstall("installNative", org.jetbrains.kotlin.gradle.plugin.mpp.NativeBuildType.RELEASE)
    registerNativeInstall("installNativeDebug", org.jetbrains.kotlin.gradle.plugin.mpp.NativeBuildType.DEBUG)

    val jvmDistTask = tasks.named<Sync>("installJvmDist")
    val javaToolchainHome = javaToolchains.launcherFor {
        languageVersion.set(JavaLanguageVersion.of(25))
    }.map { it.metadata.installationPath.asFile.absolutePath }
    tasks.register("installJvm") {
        group = "distribution"
        description = "Builds and installs the JVM CLI to ~/.local/share/klause and ~/.local/bin/klause (override with -PinstallDir)."
        dependsOn(jvmDistTask)
        val distDir = jvmDistTask.map { it.destinationDir }
        val targetBinDir = installDirProvider
        val defaultJavaHome = javaToolchainHome
        inputs.dir(distDir)
        doLast {
            val binDir = File(targetBinDir.get()).absoluteFile
            binDir.mkdirs()
            val shareDir = if (binDir.name == "bin" && binDir.parentFile != null) {
                File(binDir.parentFile, "share/klause")
            } else {
                File(binDir, "klause-jvm")
            }
            shareDir.deleteRecursively()
            distDir.get().copyRecursively(shareDir, overwrite = true)
            val jdkHome = defaultJavaHome.get()
            val isWindows = System.getProperty("os.name").orEmpty().startsWith("Windows", ignoreCase = true)
            val launcher = File(shareDir, if (isWindows) "bin/klause-cli.bat" else "bin/klause-cli")
            if (!isWindows) launcher.setExecutable(true)

            // Train a HotSpot JDK 25 AOT startup cache on a tiny mixed-engine optimization solve so the
            // parser, presolve, portfolio, LP, and statistics classes are cached (best effort).
            val aotCache = File(shareDir, "klause.aot")
            val aotAvailable = !aotCache.absolutePath.any(Char::isWhitespace) && runCatching {
                val trainingModel = Files.createTempFile("klause-aot-", ".fzn").toFile()
                try {
                    trainingModel.writeText(
                        "var 1..4: x :: output_var;\n" +
                            "var 1..4: y :: output_var;\n" +
                            "constraint int_ne(x, y);\n" +
                            "constraint int_lin_le([1, 1], [x, y], 5);\n" +
                            "solve maximize x;\n",
                        Charsets.UTF_8,
                    )
                    val cmd = if (isWindows) {
                        listOf("cmd", "/c", launcher.absolutePath, "-e", "mixed", "-s", trainingModel.absolutePath)
                    } else {
                        listOf(launcher.absolutePath, "-e", "mixed", "-s", trainingModel.absolutePath)
                    }
                    val proc = ProcessBuilder(cmd).apply {
                        environment()["JAVA_HOME"] = jdkHome
                        environment()["KLAUSE_CLI_OPTS"] =
                            "-XX:-AOTClassLinking -XX:AOTCacheOutput=${aotCache.absolutePath}"
                        redirectOutput(ProcessBuilder.Redirect.DISCARD)
                        redirectError(ProcessBuilder.Redirect.DISCARD)
                    }.start()
                    proc.waitFor() == 0 && aotCache.isFile
                } finally {
                    trainingModel.delete()
                }
            }.getOrDefault(false)
            val aotOpts = if (aotAvailable) {
                "-XX:-AOTClassLinking -XX:AOTCache=${aotCache.absolutePath} " +
                    "-Xlog:aot*=off:stdout -Xlog:aot*=warning:stderr"
            } else {
                ""
            }
            val aotTag = if (aotAvailable) ", AOT cache" else ""

            if (isWindows) {
                val shim = File(binDir, "klause.bat")
                val aotLine = if (aotOpts.isNotEmpty()) {
                    "set \"KLAUSE_CLI_OPTS=$aotOpts %KLAUSE_CLI_OPTS%\"\r\n"
                } else {
                    ""
                }
                shim.writeText(
                    "@echo off\r\n" +
                        "if defined KLAUSE_JAVA_HOME (set \"JAVA_HOME=%KLAUSE_JAVA_HOME%\") else (set \"JAVA_HOME=$jdkHome\")\r\n" +
                        "if not defined KLAUSE_BIN set \"KLAUSE_BIN=%~f0\"\r\n" +
                        aotLine +
                        "\"${launcher.absolutePath}\" %*\r\n",
                )
                logger.lifecycle("Installed Klause (JVM$aotTag) to ${shim.absolutePath}")
            } else {
                val shim = File(binDir, "klause")
                Files.deleteIfExists(shim.toPath())
                val aotLine = if (aotOpts.isNotEmpty()) {
                    "export KLAUSE_CLI_OPTS=\"$aotOpts\${KLAUSE_CLI_OPTS:+ \$KLAUSE_CLI_OPTS}\"\n"
                } else {
                    ""
                }
                shim.writeText(
                    "#!/usr/bin/env sh\n" +
                        "export JAVA_HOME=\"\${KLAUSE_JAVA_HOME:-$jdkHome}\"\n" +
                        "export KLAUSE_BIN=\"\${KLAUSE_BIN:-${shim.absolutePath}}\"\n" +
                        aotLine +
                        "exec \"${launcher.absolutePath}\" \"\$@\"\n",
                )
                shim.setExecutable(true)
                logger.lifecycle("Installed Klause (JVM$aotTag) to ${shim.absolutePath}")
            }
        }
    }
}

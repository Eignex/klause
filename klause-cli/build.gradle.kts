import org.jetbrains.kotlin.gradle.plugin.mpp.Executable
import org.jetbrains.kotlin.gradle.plugin.mpp.KotlinNativeTarget
import org.jetbrains.kotlin.gradle.plugin.mpp.NativeBuildType
import org.jetbrains.kotlin.konan.target.KonanTarget
import java.nio.file.Files
import java.nio.file.attribute.FileTime
import java.time.Instant

plugins {
    id("com.eignex.cli")
}

eignexBuild { jvmToolchain.set(25) }

// The JVM test job passes -Plint=false because the lint job owns detekt and KDoc checks.
eignexLint { enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true)) }

// Keep exact escapes in existing fixtures and check new strings.
detekt {
    baseline.set(file("detekt-baseline.xml"))
}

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
                appendLine("@file:Suppress(\"StringShouldBeRawString\")")
                appendLine()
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
    targets.withType<KotlinNativeTarget>().configureEach {
        binaries.withType<Executable>().configureEach {
            if (target.konanTarget == KonanTarget.LINUX_X64 && buildType == NativeBuildType.RELEASE) {
                // Kotlin's suggested threshold cut median wall time by 5% on solves lasting at least 100 ms.
                binaryOption("preCodegenInlineThreshold", "40")
            }
        }
    }

    sourceSets {
        commonMain {
            kotlin.srcDir(generateEmbeddedMznLib)
            dependencies {
                implementation("com.eignex:util:0.0.1-ci.52926816227.1-20261231.075410-1")
                implementation(project(":klause"))
                implementation("co.touchlab:kermit:2.1.0")
                implementation("com.github.ajalt.clikt:clikt:5.2.1")
                // SolveStats exposes kumulant summary types, rendered as %%%mzn-stat lines.
                implementation("com.eignex:kumulant:0.3.4-ci.50669543317.1-20261220.192743-1")
            }
        }
    }
}

// A solve of seconds never repays the optimizing compiler; JAVA_OPTS or KLAUSE_CLI_OPTS can raise the tier for
// long runs.
val cliTierJvmOpt = "-XX:TieredStopAtLevel=1"

// HotSpot eagerly links the classes reached by a recording, even for an unrelated input format.
// Separate SMT sessions from the other frontends so a short solve pays for only one set of classes.
// The launchers check the recording JDK's release file. A rejected cache logs to stdout, where solver
// output goes, so training and launch both silence its log tags.
val aotCacheName = "klause-cli.aot"
val aotLogJvmOpt = "-Xlog:aot*=off,cds*=off"
// Flight Recorder startup adds `jdk.jfr` to the root module set; include it during training and launch so
// the archived module graph matches recorded and ordinary runs alike.
val aotModulesJvmOpt = "--add-modules=jdk.jfr"
val aotTrainingCorpus = rootProject.layout.projectDirectory.dir("klause-bench/smoke-corpus")
val smtTrainingCases = listOf(
    listOf("smtlib/lra-scoped-near-parallel.smt2"),
    listOf("smtlib/lra-scoped-near-parallel-unsat.smt2"),
    listOf("smtlib/lra-rational.smt2"),
    listOf("smtlib/idl-relative-wheel.smt2"),
    listOf("smtlib/lia-disjunction.smt2"),
    // Named engines skip the session, so these train the portfolio that follows one.
    listOf("smtlib/lia-disjunction.smt2", "-e", "cp"),
    listOf("smtlib/lra-rational.smt2", "-e", "cp"),
    listOf("smtlib/lia-opt.smt2"),
    listOf("smtlib/lira-strict-chain.smt2"),
    listOf("smtlib/real-function-congruence.smt2"),
    listOf("smtlib/wide-array-function.smt2"),
    listOf("smtlib/euclidean-conflict.smt2"),
)
val generalTrainingCases = listOf(
    listOf("dimacs/random3sat-50-200.cnf"),
    listOf("dimacs/maxsat-tiny.wcnf"),
    listOf("opb/setcover-tiny.opb"),
    listOf("xcsp3/magic-square-3.xml"),
    listOf("xcsp3/sum-opt-tiny.xml"),
    listOf("mps/blend-tiny.mps"),
    listOf("mps/pure-real-min.mps", "--exact"),
    listOf("lp/semi-continuous.lp"),
    listOf("nl/feasible.nl"),
    listOf("real-finite-domains-v1/guarded-values.fzn"),
    listOf("divmod/truncating.fzn"),
)

val startScriptsForJvm = tasks.named<CreateStartScripts>("startScriptsForJvm")
val isWindows = System.getProperty("os.name").startsWith("Windows")

fun javaFeatureVersion(javaHome: File): Int? = javaHome.resolve("release").takeIf { it.isFile }?.readLines()
    ?.firstOrNull { it.startsWith("JAVA_VERSION=") }
    ?.substringAfter('=')?.trim('"')?.substringBefore('.')?.toIntOrNull()

val aotTrainingJavaHome: Provider<File> = providers.environmentVariable("JAVA_HOME")
    .map { File(it) }
    .filter { (javaFeatureVersion(it) ?: 0) >= 25 }
    .orElse(
        javaToolchains.launcherFor { languageVersion.set(JavaLanguageVersion.of(25)) }
            .map { it.metadata.installationPath.asFile },
    )

tasks.withType<CreateStartScripts>().configureEach {
    // Locals keep script object references out of the configuration cache.
    val tier = cliTierJvmOpt
    val unixSnippet = layout.projectDirectory.file("launcher/aot-cache.sh")
    val windowsSnippet = layout.projectDirectory.file("launcher/aot-cache.bat")
    inputs.files(unixSnippet, windowsSnippet).withPathSensitivity(PathSensitivity.RELATIVE)
    doFirst { defaultJvmOpts = (defaultJvmOpts ?: emptyList()) + tier }
    doLast {
        fun File.insert(anchor: Regex, snippet: String, before: Boolean) {
            val text = readText()
            val match = checkNotNull(anchor.find(text)) { "$name has no line matching $anchor" }
            val at = if (before) match.range.first else match.range.last + 1
            writeText(text.substring(0, at) + snippet + text.substring(at))
        }
        val defaults = (defaultJvmOpts ?: emptyList()).joinToString(" ") { "'${it.replace("'", "'\\''")}'" }
        val unixText = unixSnippet.asFile.readText().replace("@DEFAULT_OPTS@", defaults)
        // The snippet expects Gradle to have prepended exactly these three arguments.
        val javaArgs = Regex("""(?m)^set -- \\\n\s+-classpath "[$]CLASSPATH" \\\n\s+\S+ \\\n\s+"[$]@"\n""")
        unixScript.insert(javaArgs, unixText, before = false)
        val windowsText = windowsSnippet.asFile.readText().replace(Regex("\r?\n"), "\r\n")
        windowsScript.insert(Regex("(?m)^set CLASSPATH="), windowsText, before = true)
    }
}

// The cache records the classpath relative to its common directory and each jar's size and modification time.
// A staged lib/ in launcher order and the installed lib/ both carry one fixed modification time, so the cache
// recorded over the first matches the second, relocated or copied with its times.
val aotFixedModifiedAt = FileTime.from(Instant.parse("2000-01-01T00:00:00Z"))

val stageAotTrainingLib = tasks.register<Sync>("stageAotTrainingLib") {
    from(startScriptsForJvm.map { checkNotNull(it.classpath) })
    into(layout.buildDirectory.dir("aot-training/lib"))
    val time = aotFixedModifiedAt
    doLast {
        destinationDir.listFiles().orEmpty().filter { it.isFile }
            .forEach { Files.setLastModifiedTime(it.toPath(), time) }
    }
}

fun recordCache(taskName: String, directory: String, cases: List<List<String>>) = tasks.register<JavaExec>(taskName) {
    group = "distribution"
    description = "Records the JVM distribution's AOT cache from a training run."
    val stagedLib = layout.buildDirectory.dir("aot-training/lib")
    val launcherOrder = startScriptsForJvm.map { script -> checkNotNull(script.classpath).map { it.name } }
    dependsOn(stageAotTrainingLib)
    classpath(stagedLib.zip(launcherOrder) { lib, names -> names.map { lib.file(it) } })
    mainClass.set("com.eignex.klause.cli.AotTraining")
    // The launcher's JDK records the cache, so it maps at run time: JAVA_HOME when it holds JDK 25 or newer,
    // as the launcher prefers it, else the build toolchain.
    val javaHome = aotTrainingJavaHome.get()
    setExecutable(javaHome.resolve(if (isWindows) "bin/java.exe" else "bin/java").absolutePath)
    val jdkRelease = javaHome.resolve("release")
    inputs.file(jdkRelease).withPathSensitivity(PathSensitivity.NONE)
    val cache = layout.buildDirectory.file("aot-training/$directory/$aotCacheName")
    outputs.file(cache)
    val corpus = aotTrainingCorpus
    inputs.files(cases.map { corpus.file(it.first()) }).withPathSensitivity(PathSensitivity.RELATIVE)
    inputs.property("trainingCases", cases)
    // Training runs tiny smoke cases; cap the heap and clear inherited JVM option env vars so the training JVM
    // and its `-XX:AOTMode=create` child do not each reserve a multi-gigabyte build heap in constrained containers.
    jvmArgs(cliTierJvmOpt, aotModulesJvmOpt, aotLogJvmOpt, "-Xmx512m")
    // JDK-8388703: archived adapters can contain instructions unavailable on the destination CPU.
    // Keep linked classes in the distribution and let each JVM generate its own method adapters.
    if (javaFeatureVersion(javaHome) == 25) {
        jvmArgs("-XX:+UnlockDiagnosticVMOptions", "-XX:-AOTAdapterCaching")
    }
    jvmArgumentProviders += CommandLineArgumentProvider {
        listOf("-XX:AOTCacheOutput=${cache.get().asFile.absolutePath}")
    }
    argumentProviders += CommandLineArgumentProvider {
        cases.flatMapIndexed { index, case ->
            val separator = if (index == 0) emptyList() else listOf("::")
            separator + corpus.file(case.first()).asFile.absolutePath + case.drop(1) + listOf("-t", "10000")
        }
    }
    doFirst {
        environment.remove("JAVA_TOOL_OPTIONS")
        environment.remove("JDK_JAVA_OPTIONS")
        cache.get().asFile.delete()
    }
    doLast {
        check(cache.get().asFile.isFile) { "the training run wrote no AOT cache" }
    }
}

val recordAotCache = recordCache("recordAotCache", "general", generalTrainingCases)
val recordSmtAotCache = recordCache("recordSmtAotCache", "smt", smtTrainingCases)

the<DistributionContainer>().named("jvm") {
    contents {
        from(recordAotCache) { into("lib") }
        from(recordSmtAotCache) { into("lib/smt") }
        from(aotTrainingJavaHome.map { it.resolve("release") }) {
            into("lib")
            rename("release", "$aotCacheName.release")
        }
    }
}

tasks.named<Sync>("installJvmDist") {
    val time = aotFixedModifiedAt
    doLast {
        destinationDir.resolve("lib").listFiles().orEmpty().filter { it.isFile }
            .forEach { Files.setLastModifiedTime(it.toPath(), time) }
    }
}

// Installs the host native executable as `<installDir>/klause` (default: `~/.local/bin/klause`).
afterEvaluate {
    val host = org.jetbrains.kotlin.konan.target.HostManager.hostOrNull
    val installDirProvider = providers.gradleProperty("installDir")
        .orElse(providers.systemProperty("user.home").map { "$it/.local/bin" })

    fun registerNativeInstall(taskName: String, buildType: NativeBuildType) {
        val label = buildType.name.lowercase()
        val hostTarget = kotlin.targets
            .withType<KotlinNativeTarget>()
            .firstOrNull { it.konanTarget == host }
        val binary = hostTarget?.binaries
            ?.filterIsInstance<Executable>()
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
                val hostName = host?.name ?: "${System.getProperty("os.name")} ${System.getProperty("os.arch")}".trim()
                doLast {
                    throw GradleException(
                        "No native executable target is available for host `$hostName`. " +
                            "Use `:klause-cli:installJvmDist` instead.",
                    )
                }
            }
        }
    }

    registerNativeInstall("installNative", NativeBuildType.RELEASE)
    registerNativeInstall("installNativeDebug", NativeBuildType.DEBUG)

    val jvmDistTask = tasks.named<Sync>("installJvmDist")
    tasks.register("installJvm") {
        group = "distribution"
        description = "Builds and installs the JVM CLI to ~/.local/share/klause and ~/.local/bin/klause (override with -PinstallDir)."
        dependsOn(jvmDistTask)
        val distDir = jvmDistTask.map { it.destinationDir }
        val targetBinDir = installDirProvider
        val defaultJavaHome = aotTrainingJavaHome.map { it.absolutePath }
        val fixedTime = aotFixedModifiedAt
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
            // Preserve the fixed lib/ mtime expected by launcher/aot-cache.{sh,bat}.
            shareDir.resolve("lib").listFiles().orEmpty().filter { it.isFile }
                .forEach { Files.setLastModifiedTime(it.toPath(), fixedTime) }
            val jdkHome = defaultJavaHome.get()
            val windowsHost = System.getProperty("os.name").orEmpty().startsWith("Windows", ignoreCase = true)
            val launcher = File(shareDir, if (windowsHost) "bin/klause-cli.bat" else "bin/klause-cli")
            if (!windowsHost) launcher.setExecutable(true)

            if (windowsHost) {
                val shim = File(binDir, "klause.bat")
                shim.writeText(
                    "@echo off\r\n" +
                        "if defined KLAUSE_JAVA_HOME (set \"JAVA_HOME=%KLAUSE_JAVA_HOME%\") else (set \"JAVA_HOME=$jdkHome\")\r\n" +
                        "if not defined KLAUSE_BIN set \"KLAUSE_BIN=%~f0\"\r\n" +
                        "\"${launcher.absolutePath}\" %*\r\n",
                )
                logger.lifecycle("Installed Klause (JVM) to ${shim.absolutePath}")
            } else {
                val shim = File(binDir, "klause")
                Files.deleteIfExists(shim.toPath())
                shim.writeText(
                    "#!/usr/bin/env sh\n" +
                        "export JAVA_HOME=\"\${KLAUSE_JAVA_HOME:-$jdkHome}\"\n" +
                        "export KLAUSE_BIN=\"\${KLAUSE_BIN:-${shim.absolutePath}}\"\n" +
                        "exec \"${launcher.absolutePath}\" \"\$@\"\n",
                )
                shim.setExecutable(true)
                logger.lifecycle("Installed Klause (JVM) to ${shim.absolutePath}")
            }
        }
    }
}

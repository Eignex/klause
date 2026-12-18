plugins {
    id("com.eignex.cli")
}

eignexBuild { jvmToolchain.set(25) }

// The JVM test job passes -Plint=false because the lint job owns detekt and KDoc checks.
eignexLint { enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true)) }

// Build identity, mirrored by the MiniZinc solver configuration checked below. These feed the
// generated BuildInfo that `--version` reports.
val cliAppName = "Klause"
val cliAppId = "com.eignex.klause"
val cliVersion = "0.0.1"

eignexCli {
    mainClass.set("com.eignex.klause.cli.MainKt")
    entryPoint.set("com.eignex.klause.cli.main")
    appName.set(cliAppName)
    appId.set(cliAppId)
    version.set(cliVersion)
}

// MiniZinc reports the solver id, name and version from the .msc while the CLI reports them from
// BuildInfo, so the two can disagree with nothing failing until someone compares `--version`
// against `minizinc --solvers`. Assert the pair here instead.
val mznSolverConfig =
    rootProject.layout.projectDirectory.file("klause-mzn-lib/share/minizinc/solvers/klause.msc")

val checkMznSolverConfig = tasks.register("checkMznSolverConfig") {
    group = "verification"
    description = "Asserts the MiniZinc solver configuration agrees with the CLI build identity."
    val msc = mznSolverConfig
    val expected = mapOf("id" to cliAppId, "name" to cliAppName, "version" to cliVersion)
    inputs.file(msc)
    inputs.property("expected", expected)
    doLast {
        val file = msc.asFile
        @Suppress("UNCHECKED_CAST")
        val config = groovy.json.JsonSlurper().parse(file) as Map<String, Any?>
        val drift = expected.mapNotNull { (field, want) ->
            val got = config[field]
            if (got == want) null else "  $field: .msc has \"$got\", the build declares \"$want\""
        }
        if (drift.isNotEmpty()) {
            throw GradleException(
                "${file.name} disagrees with the CLI build identity:\n" + drift.joinToString("\n"),
            )
        }
    }
}

tasks.named("check") { dependsOn(checkMznSolverConfig) }

kotlin {
    jvm()
    // Windows uses the JVM distribution, since MinGW would need its own filesystem actuals.
    // The full native matrix is opt-in via -Ptargets.full, as in :klause.
    linuxX64()
    if (providers.gradleProperty("targets.full").isPresent) {
        linuxArm64()
        macosArm64()
    }

    sourceSets {
        commonMain.dependencies {
            implementation("com.eignex:util:0.0.1-ci.49657397191.1-20261215.215943-1")
            implementation(project(":klause"))
            implementation("co.touchlab:kermit:2.1.0")
            // SolveStats exposes kumulant summary types, rendered as %%%mzn-stat lines.
            implementation("com.eignex:kumulant:0.3.4-20261215.110238-156")
        }
    }
}

// A solve of seconds never repays the optimizing compiler; JAVA_OPTS or KLAUSE_CLI_OPTS can raise the tier for
// long runs. Class loading is the other large share of a short solve, so the launcher snippets in launcher/
// keep the CLI's own class data in a dynamic archive that the first solving run records.
tasks.withType<CreateStartScripts>().configureEach {
    val unixSnippet = layout.projectDirectory.file("launcher/class-data.sh")
    val windowsSnippet = layout.projectDirectory.file("launcher/class-data.bat")
    inputs.files(unixSnippet, windowsSnippet).withPathSensitivity(PathSensitivity.RELATIVE)
    doFirst { defaultJvmOpts = (defaultJvmOpts ?: emptyList()) + "-XX:TieredStopAtLevel=1" }
    doLast {
        fun File.insert(anchor: Regex, snippet: String, before: Boolean) {
            val text = readText()
            val match = checkNotNull(anchor.find(text)) { "$name has no line matching $anchor" }
            val at = if (before) match.range.first else match.range.last + 1
            writeText(text.substring(0, at) + snippet + text.substring(at))
        }
        unixScript.insert(Regex("(?m)^DEFAULT_JVM_OPTS='.*'\n"), unixSnippet.asFile.readText(), before = false)
        val windowsText = windowsSnippet.asFile.readText().replace(Regex("\r?\n"), "\r\n")
        windowsScript.insert(Regex("(?m)^set CLASSPATH="), windowsText, before = true)
    }
}

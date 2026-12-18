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
            implementation("com.github.ajalt.clikt:clikt:5.0.3")
            // SolveStats exposes kumulant summary types, rendered as %%%mzn-stat lines.
            implementation("com.eignex:kumulant:0.3.4-20261215.110238-156")
        }
    }
}

// A solve of seconds never repays the optimizing compiler; JAVA_OPTS or KLAUSE_CLI_OPTS can raise the tier for
// long runs.
tasks.withType<CreateStartScripts>().configureEach {
    doFirst { defaultJvmOpts = (defaultJvmOpts ?: emptyList()) + "-XX:TieredStopAtLevel=1" }
}

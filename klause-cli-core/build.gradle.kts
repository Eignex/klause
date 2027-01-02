plugins {
    id("com.eignex.kmp")
}

val utilPin = rootProject.extra["utilPin"] as String
val kumulantPin = rootProject.extra["kumulantPin"] as String

kotlin {
    sourceSets {
        commonMain.dependencies {
            implementation("com.eignex:util:$utilPin")
            api(project(":klause-solver"))
            api("com.github.ajalt.clikt:clikt:5.2.1")
            implementation("co.touchlab:kermit:2.1.0")
            // SolveStats exposes kumulant summary types, rendered as %%%mzn-stat lines.
            implementation("com.eignex:kumulant:$kumulantPin")
        }
        jvmTest.dependencies {
            implementation(project(":klause-format-math"))
            implementation(project(":klause-format-smtlib"))
        }
    }
}

val jvmTestCompilation = kotlin.targets.getByName("jvm").compilations.getByName("test")
val jvmTestSupportJar = tasks.register<Jar>("jvmTestSupportJar") {
    archiveClassifier.set("test-support")
    from(jvmTestCompilation.output.allOutputs) {
        include(
            "META-INF/*.kotlin_module",
            "com/eignex/klause/cli/CapturedOutput*",
            "com/eignex/klause/cli/CliTestHarness*",
            "com/eignex/klause/cli/NoopOutputProtocol*",
            "com/eignex/klause/cli/ReadingMark*",
            "com/eignex/klause/cli/RecordingOutput*",
            "com/eignex/klause/cli/SystemProperties*",
        )
    }
}
val jvmTestSupport = configurations.create("jvmTestSupport") {
    isCanBeConsumed = true
    isCanBeResolved = false
}
artifacts.add(jvmTestSupport.name, jvmTestSupportJar)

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
        exclude(
            "**/*Test.class",
            "**/*Test\$*.class",
            "**/*TestKt.class",
            "**/*TestKt\$*.class",
        )
    }
}
configurations.consumable("jvmTestSupport") {
    outgoing.artifact(jvmTestSupportJar)
}

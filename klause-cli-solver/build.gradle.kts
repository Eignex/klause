plugins {
    id("com.eignex.kmp")
}

val utilPin = rootProject.extra["utilPin"] as String

kotlin {
    sourceSets {
        commonMain.dependencies {
            implementation("com.eignex:util:$utilPin")
            api(project(":klause-cli-core"))
            api(project(":klause-solver"))
            implementation("co.touchlab:kermit:2.1.0")
        }
        jvmTest.dependencies {
            implementation(project(path = ":klause-cli-core", configuration = "jvmTestSupport"))
            implementation(project(":klause-format-math"))
            implementation(project(":klause-format-smtlib"))
        }
    }
}

val jvmTestSupportJar = tasks.register<Jar>("jvmTestSupportJar") {
    archiveClassifier.set("test-support")
    from(kotlin.targets.getByName("jvm").compilations.getByName("test").output.allOutputs) {
        exclude("**/*Test.class", "**/*Test\$*.class", "**/*TestKt.class", "**/*TestKt\$*.class")
    }
}
configurations.consumable("jvmTestSupport") { outgoing.artifact(jvmTestSupportJar) }

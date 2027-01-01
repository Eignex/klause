plugins {
    id("com.eignex.kmp")
}

eignexBuild {
    jvmToolchain.set(25)
}

eignexLint {
    enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true))
}

eignexPublish {
    publish.set(false)
}

// Unpublished test-support module: skip public ABI and Dokka HTML generation.
tasks.matching { it.name == "checkKotlinAbi" || it.name == "updateKotlinAbi" }.configureEach {
    enabled = false
}
tasks.withType<org.jetbrains.dokka.gradle.tasks.DokkaGenerateTask>().configureEach {
    enabled = false
}

kotlin {
    applyDefaultHierarchyTemplate()
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            api(project(":klause-simplex"))
            api(project(":klause-simplex-exact"))
            implementation(kotlin("test"))
        }
    }
}

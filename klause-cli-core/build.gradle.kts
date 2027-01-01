plugins {
    id("com.eignex.kmp")
}

eignexBuild {
    jvmToolchain.set(25)
}

// The JVM test job passes -Plint=false because the lint job owns detekt and KDoc checks.
eignexLint {
    enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true))
}

eignexPublish {
    publish.set(false)
}

// Unpublished internal CLI support module: skip public ABI and Dokka HTML generation.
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
            implementation("com.eignex:util:0.0.1-ci.52926816227.1-20261231.075410-1")
            api(project(":klause-solver"))
            api("com.github.ajalt.clikt:clikt:5.2.1")
            implementation("co.touchlab:kermit:2.1.0")
            // SolveStats exposes kumulant summary types, rendered as %%%mzn-stat lines.
            implementation("com.eignex:kumulant:0.3.4-ci.50669543317.1-20261220.192743-1")
        }
    }
}

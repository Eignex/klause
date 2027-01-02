plugins {
    id("com.eignex.kmp")
    kotlin("plugin.serialization")
}

eignexPublish {
    description.set(
        "Bandit-scheduled multi-worker portfolio, shared clause/bound/incumbent pools, and ALNS for Klause.",
    )
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            api(project(":klause-cp"))
            api(project(":klause-localsearch"))
            api(project(":klause-presolve"))
            compileOnly("org.jetbrains.kotlinx:kotlinx-serialization-core")
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
            implementation(project(":klause-format-discrete"))
            implementation(project(":klause-format-math"))
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
        }
    }
}

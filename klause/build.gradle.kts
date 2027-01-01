plugins {
    id("com.eignex.kmp")
    kotlin("plugin.serialization")
}

eignexPublish {
    description.set("Kotlin solver for Boolean and integer constraint problems. Finds and samples satisfying solutions, picks the best under a weighted objective, and exports to CNF for external SAT engines.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            api(project(":klause-cp"))
            api(project(":klause-presolve"))
            api(project(":klause-dsl"))
            api(project(":klause-format-discrete"))
            api(project(":klause-format-math"))
            api(project(":klause-localsearch"))
            api(project(":klause-simplex"))
            api(project(":klause-simplex-exact"))
            api(project(":klause-lp"))
            api(project(":klause-numerical"))
            api(project(":klause-exact-linear"))
            api(project(":klause-polynomial"))
            api(project(":klause-format-flatzinc"))
            api(project(":klause-transcendental"))
            api(project(":klause-smt"))
            api(project(":klause-format-smtlib"))
            api(project(":klause-solver"))
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
        }
    }
}

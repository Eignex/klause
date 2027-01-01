plugins {
    kotlin("plugin.serialization")
}

eignexPublish.description.set("Kotlin solver for Boolean and integer constraint problems. Finds and samples satisfying solutions, picks the best under a weighted objective, and exports to CNF for external SAT engines.")

kotlin {
    sourceSets.commonTest.dependencies {
        implementation(project(":klause-test-fixtures"))
        implementation("org.jetbrains.kotlinx:kotlinx-serialization-core")
        implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
    }
}

plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("Constraint-based local search engine and incremental factor invariants for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
        }
        commonTest.dependencies {
            implementation(project(":klause-cp"))
            implementation(project(":klause-test-fixtures"))
        }
    }
}

plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("DIMACS CNF/WCNF, OPB, and XCSP3 parsers for the Klause constraint solver.")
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

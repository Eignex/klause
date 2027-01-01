plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("EUF, arrays, algebraic datatypes, bitvectors, and incremental SMT term sessions for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            api(project(":klause-exact-linear"))
            implementation(project(":klause-cp"))
            implementation(project(":klause-lp"))
            implementation(project(":klause-polynomial"))
            implementation(project(":klause-transcendental"))
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
        }
    }
}

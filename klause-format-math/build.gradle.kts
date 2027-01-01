plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("LP, MPS, and AMPL NL parsers for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
        }
    }
}

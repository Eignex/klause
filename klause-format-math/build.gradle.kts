plugins {
    id("com.eignex.kmp")
}

// Preserve exact whitespace and escapes in existing parser fixtures while checking new literals.
detekt {
    baseline.set(file("detekt-baseline.xml"))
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

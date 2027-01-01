plugins {
    id("com.eignex.kmp")
}

// Preserve exact whitespace and escapes in existing parser fixtures while checking new literals.
detekt {
    baseline.set(file("detekt-baseline.xml"))
}

eignexPublish {
    description.set("SMT-LIB2 parser, session driver, and model formatter for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            implementation(project(":klause-smt"))
            implementation(project(":klause-polynomial"))
            implementation(project(":klause-transcendental"))
        }
        commonTest.dependencies {
            implementation(project(":klause-cp"))
            implementation(project(":klause-test-fixtures"))
        }
    }
}

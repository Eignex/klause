plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("Certified transcendental arithmetic, exact real values, and transcendental theory solving for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            implementation(project(":klause-simplex"))
            implementation(project(":klause-lp"))
            implementation(project(":klause-numerical"))
            implementation(project(":klause-polynomial"))
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
        }
    }
}

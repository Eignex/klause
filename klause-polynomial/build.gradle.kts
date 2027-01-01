plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("Exact polynomial arithmetic, algebraic numbers, quadratic certification, exact spatial branch-and-bound, QF_NRA CAD, and QF_NIA for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            implementation(project(":klause-simplex"))
            implementation(project(":klause-simplex-exact"))
            implementation(project(":klause-lp"))
            implementation(project(":klause-numerical"))
            implementation(project(":klause-exact-linear"))
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
        }
    }
}

plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("Numerical open MIP, convex QP interior-point solver, and float spatial MINLP branch-and-bound for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            implementation(project(":klause-cp"))
            implementation(project(":klause-simplex"))
            implementation(project(":klause-lp"))
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
        }
    }
}

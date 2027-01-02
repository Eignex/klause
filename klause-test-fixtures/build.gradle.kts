plugins {
    id("com.eignex.kmp")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            api(project(":klause-simplex"))
            api(project(":klause-simplex-exact"))
            implementation(kotlin("test"))
        }
    }
}

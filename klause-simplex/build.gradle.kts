plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("Float revised simplex, sparse basis factorization, and incremental LP engine kernel for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
        }
    }
}

plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set(
        "Exact rational simplex, basis verification, lattice reduction, and LP certification " +
            "for the Klause constraint solver.",
    )
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-simplex"))
        }
    }
}

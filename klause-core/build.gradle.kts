plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("Core IR, proof evidence, solution models, telemetry, and execution utilities for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api("com.eignex:util:0.0.1-ci.52926816227.1-20261231.075410-1")
            api("com.eignex:kumulant:0.3.4-ci.50669543317.1-20261220.192743-1")
        }
    }
}

plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("Core IR, proof evidence, solution models, telemetry, and execution utilities for the Klause constraint solver.")
}

val utilPin = rootProject.extra["utilPin"] as String
val kumulantPin = rootProject.extra["kumulantPin"] as String

kotlin {
    sourceSets {
        commonMain.dependencies {
            api("com.eignex:util:$utilPin")
            api("com.eignex:kumulant:$kumulantPin")
        }
    }
}

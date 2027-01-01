plugins {
    id("com.eignex.kmp")
    kotlin("plugin.serialization")
}

eignexPublish {
    description.set("Schema DSL, expression AST, compiler, and JSON factor codecs for the Klause constraint solver.")
}

val skemaPin = "0.4.1-ci.50741204791.1-20261221.061428-1"

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            api(project(":klause-cp"))
            compileOnly("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
            api("com.eignex:skema:$skemaPin") {
                version { strictly(skemaPin) }
            }
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-protobuf")
        }
    }
}

dependencies {
    constraints {
        for (module in listOf("jvm", "linuxx64", "linuxarm64", "macosarm64")) {
            add("commonMainApi", "com.eignex:skema-$module:$skemaPin") {
                version { strictly(skemaPin) }
            }
        }
    }
}

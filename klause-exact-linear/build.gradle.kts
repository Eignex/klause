plugins {
    id("com.eignex.kmp")
}

eignexPublish {
    description.set("Exact linear theories (QF_LRA, QF_LIA, difference logic), linear factor encoders, and exact LP/CP-LP relaxation bridges for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            api(project(":klause-cp"))
            implementation(project(":klause-simplex"))
            implementation(project(":klause-simplex-exact"))
            api(project(":klause-lp"))
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
        }
    }
}

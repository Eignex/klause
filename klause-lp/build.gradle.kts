eignexPublish.description.set("Model LP relaxations, cutting-plane separators, LP primal heuristics, float LP-B&B, and float CP-LP bridge infrastructure for the Klause constraint solver.")

kotlin {
    sourceSets.commonMain.dependencies {
        api(project(":klause-core"))
        api(project(":klause-cp"))
        implementation(project(":klause-simplex"))
    }
    sourceSets.commonTest.dependencies {
        implementation(project(":klause-test-fixtures"))
    }
}

eignexPublish.description.set("Model LP relaxations, cutting-plane separators, LP primal heuristics, and float LP-B&B infrastructure for the Klause constraint solver.")

kotlin {
    sourceSets.commonMain.dependencies {
        api(project(":klause-core"))
        implementation(project(":klause-simplex"))
    }
    sourceSets.commonTest.dependencies {
        implementation(project(":klause-cp"))
        implementation(project(":klause-test-fixtures"))
    }
}

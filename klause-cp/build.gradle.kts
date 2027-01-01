eignexPublish.description.set("Constraint propagation, CDCL(T) backtracking, finite-domain bounds, core-guided optimization, and model counting for the Klause constraint solver.")

kotlin {
    sourceSets.commonMain.dependencies {
        api(project(":klause-core"))
    }
    sourceSets.commonTest.dependencies {
        implementation(project(":klause-test-fixtures"))
    }
}

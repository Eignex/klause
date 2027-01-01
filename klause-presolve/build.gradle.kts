eignexPublish.description.set("Matrix-backed discrete presolve, root baking, probing, symmetry breaking, and clause elimination for the Klause constraint solver.")

kotlin {
    sourceSets.commonMain.dependencies {
        api(project(":klause-core"))
        api(project(":klause-cp"))
    }
    sourceSets.commonTest.dependencies {
        implementation(project(":klause-test-fixtures"))
        implementation(project(":klause-format-discrete"))
        implementation(project(":klause-format-math"))
    }
}

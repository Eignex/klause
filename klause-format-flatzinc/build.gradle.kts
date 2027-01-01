eignexPublish.description.set("FlatZinc and MiniZinc OZN parsers and solution writers for the Klause constraint solver.")

kotlin {
    sourceSets.commonMain.dependencies {
        api(project(":klause-core"))
        implementation(project(":klause-polynomial"))
    }
    sourceSets.commonTest.dependencies {
        implementation(project(":klause-cp"))
        implementation(project(":klause-test-fixtures"))
    }
}

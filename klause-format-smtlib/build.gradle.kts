eignexPublish.description.set("SMT-LIB2 parser, session driver, and model formatter for the Klause constraint solver.")

kotlin {
    sourceSets.commonMain.dependencies {
        api(project(":klause-core"))
        api(project(":klause-smt"))
    }
    sourceSets.commonTest.dependencies {
        implementation(project(":klause-cp"))
        implementation(project(":klause-polynomial"))
        implementation(project(":klause-transcendental"))
    }
}

pluginManagement {
    repositories {
        mavenCentral {
            content {
                excludeGroupByRegex("org\\.gradle\\.kotlin.*")
            }
        }
        gradlePluginPortal()
    }
}

rootProject.name = "klause-build-logic"

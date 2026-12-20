// Prefer Google's Maven Central mirror on CI so cold-cache and dependency-bump requests avoid
// Maven Central rate limits on shared runner IPs, while keeping mavenCentral() behind it as fallback.
val googleMavenCentralMirror = "https://maven-central.storage-download.googleapis.com/maven2"

fun RepositoryHandler.prependMavenCentralMirror() {
    if (findByName("googleMavenCentralMirror") != null) return
    val mirror = maven {
        name = "googleMavenCentralMirror"
        url = uri(googleMavenCentralMirror)
        mavenContent {
            releasesOnly()
        }
        content {
            excludeModule("com.eignex", "kbuild")
            excludeModule("com.eignex", "kbuild-platform")
            excludeModule("com.eignex", "lab-bench")
            excludeModule("org.minizinc", "minizinc")
            excludeModule(
                "org.gradle.toolchains.foojay-resolver-convention",
                "org.gradle.toolchains.foojay-resolver-convention.gradle.plugin",
            )
            excludeModule("org.gradle.toolchains", "foojay-resolver")
            excludeGroupByRegex("org\\.gradle\\.kotlin.*")
            excludeGroupByRegex("gradle\\.plugin\\..*")
        }
    }
    remove(mirror)
    addFirst(mirror)
}

gradle.beforeSettings {
    pluginManagement.repositories.prependMavenCentralMirror()
}

gradle.allprojects {
    buildscript.repositories.prependMavenCentralMirror()
    repositories.prependMavenCentralMirror()
}

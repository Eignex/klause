rootProject.name = "klause"

pluginManagement {
    val kbuildVersion = "1.3.9"
    repositories {
        ivy {
            url = uri("https://github.com/Eignex/kbuild/releases/download")
            patternLayout { artifact("v[revision]/[artifact]-[revision](-[classifier]).[ext]") }
            metadataSources { gradleMetadata() }
            content { includeModule("com.eignex", "kbuild") }
        }
        mavenCentral {
            content {
                // The Foojay marker and resolver are published through the Plugin Portal.
                excludeModule(
                    "org.gradle.toolchains.foojay-resolver-convention",
                    "org.gradle.toolchains.foojay-resolver-convention.gradle.plugin",
                )
                excludeModule("org.gradle.toolchains", "foojay-resolver")
            }
        }
        gradlePluginPortal()
    }
    resolutionStrategy.eachPlugin {
        if (requested.id.id in setOf("com.eignex.kmp", "com.eignex.jvm", "com.eignex.cli", "com.eignex.publish.github", "org.jetbrains.kotlin.plugin.serialization")) {
            useModule("com.eignex:kbuild:$kbuildVersion")
        }
    }
}

plugins {
    // Provisions the JDK the conventions ask for, so a machine without it does not need one installed.
    id("org.gradle.toolchains.foojay-resolver-convention") version "1.0.0"
}

include(":klause", ":klause-bench", ":klause-cli")

val previewRevision = "01ed63f74d6ac90cb44b728eeedff7edcb1973e8"
val previewSource = file("build/lab-koblas-preview/$previewRevision")
if (!previewSource.resolve(".git").isDirectory) {
    previewSource.mkdirs()
    providers.exec {
        workingDir(previewSource)
        commandLine("git", "init", "--quiet")
    }.result.get().assertNormalExitValue()
    providers.exec {
        workingDir(previewSource)
        commandLine("git", "fetch", "--no-tags", "--depth=1", "https://github.com/Eignex/koblas.git", previewRevision)
    }.result.get().assertNormalExitValue()
    providers.exec {
        workingDir(previewSource)
        commandLine("git", "checkout", "--quiet", "--detach", previewRevision)
    }.result.get().assertNormalExitValue()
}
val actualPreviewRevision = providers.exec {
    workingDir(previewSource)
    commandLine("git", "rev-parse", "HEAD")
}.standardOutput.asText.get().trim()
check(actualPreviewRevision == previewRevision)
println("Koblas preview source $actualPreviewRevision")
includeBuild(previewSource) {
    dependencySubstitution {
        substitute(module("com.eignex:koblas")).using(project(":koblas"))
    }
}

import org.jetbrains.kotlin.gradle.dsl.KotlinMultiplatformExtension
import org.jetbrains.kotlin.konan.target.HostManager
import org.jetbrains.kotlin.konan.target.KonanTarget

plugins {
    // Loaded once in the root classloader: the Kotlin/Native bundle build service cannot span per-project
    // classloaders. kbuild supplies the Kotlin and serialization plugin versions.
    id("com.eignex.kmp") apply false
    kotlin("plugin.serialization") apply false
}

// The library and CLI ship the same targets. Local builds include Linux x64 and the supported host,
// while releases opt into every compute target with -Ptargets.full.
configure(listOf(project(":klause"), project(":klause-cli"))) {
    pluginManager.withPlugin("org.jetbrains.kotlin.multiplatform") {
        val full = providers.gradleProperty("targets.full").isPresent
        val host = HostManager.hostOrNull
        extensions.configure<KotlinMultiplatformExtension> {
            jvm()
            if (full || host != null) linuxX64()
            if (full || host == KonanTarget.LINUX_ARM64) linuxArm64()
            if (full || host == KonanTarget.MACOS_ARM64) macosArm64()
        }
    }
}

val skemaPins = listOf("skema", "skema-jvm", "skema-linuxx64", "skema-linuxarm64", "skema-macosarm64")
    .associateWith { "0.4.1-ci.50741204791.1-20261221.061428-1" }

val kumulantPins = listOf("kumulant", "kumulant-jvm", "kumulant-linuxx64", "kumulant-linuxarm64", "kumulant-macosarm64")
    .associateWith { "0.3.4-ci.50669543317.1-20261220.192743-1" }

val utilPins = listOf("util", "util-jvm", "util-linuxx64", "util-linuxarm64", "util-macosarm64")
    .associateWith { "0.0.1-ci.52913009760.1-20261231.060552-1" }

if (providers.environmentVariable("LAB_SOURCE_COMMIT").isPresent) {
    // Lab builds retain complete distributions; each fresh tree discards its incremental indexes.
    gradle.projectsEvaluated {
        allprojects {
            tasks.withType<org.jetbrains.kotlin.gradle.tasks.KotlinCompile>().configureEach {
                incremental = false
            }
        }
    }
}

// Eignex libraries use timestamped snapshots; this endpoint is outside the conventions'
// default repository set.
allprojects {
    val targetProject = this
    // Direct consumers need platform constraints because timestamped KMP roots redirect to mutable snapshots.
    configurations.matching {
        it.name == "commonMainApi" || it.name == "commonMainImplementation" || it.name == "implementation"
    }.all {
        val pins = if (name == "commonMainApi") utilPins else skemaPins + kumulantPins + utilPins
        for ((module, pinned) in pins) {
            targetProject.dependencies.constraints.add(name, "com.eignex:$module:$pinned") {
                version { strictly(pinned) }
            }
        }
    }
    repositories {
        ivy {
            url = uri("https://github.com/Eignex/kbuild/releases/download")
            patternLayout { artifact("v[revision]/[artifact]-[revision](-[classifier]).[ext]") }
            metadataSources { gradleMetadata() }
            content { includeModule("com.eignex", "kbuild-platform") }
        }
        maven("https://central.sonatype.com/repository/maven-snapshots/") {
            mavenContent { snapshotsOnly() }
        }
    }
    tasks.withType<AbstractTestTask>().configureEach {
        // Failure policy must separate cached results created with aggregate-only failure reporting.
        inputs.property("kotlin.tests.individualTaskReports", providers.gradleProperty("kotlin.tests.individualTaskReports"))
    }
}

// A long test class hides which behaviors are covered and makes concurrent edits collide.
subprojects {
    val checkTestFileLength = tasks.register("checkTestFileLength") {
        group = "verification"
        description = "Fails on test files over 800 lines."
        val maxLines = 800
        val testSources = fileTree("src") { include("*Test/**/*Test.kt", "test/**/*Test.kt") }
        val projectDirFile = projectDir
        inputs.files(testSources).withPropertyName("testSources")
        doLast {
            val offenders = testSources.files.sorted().mapNotNull { file ->
                val lines = file.useLines { it.count() }
                if (lines > maxLines) "${file.relativeTo(projectDirFile)}: $lines lines" else null
            }
            if (offenders.isNotEmpty()) {
                throw GradleException(
                    "Test file(s) over $maxLines lines; split them by topic:\n" +
                        offenders.joinToString("\n").prependIndent("  "),
                )
            }
        }
    }
    tasks.matching { it.name == "check" }.configureEach { dependsOn(checkTestFileLength) }
}

import com.eignex.kbuild.EignexBuildExtension
import com.eignex.kbuild.EignexCliExtension
import com.eignex.kbuild.EignexLintExtension
import com.eignex.kbuild.EignexPublishExtension
import io.github.sgtsilvio.gradle.mavencentral.publishing.MavenCentralUploadTask
import org.gradle.api.credentials.PasswordCredentials
import org.gradle.api.file.ArchiveOperations
import org.gradle.api.tasks.bundling.Zip
import org.gradle.api.tasks.testing.AbstractTestTask
import org.gradle.api.tasks.testing.Test
import org.gradle.api.tasks.testing.logging.TestExceptionFormat
import org.gradle.api.tasks.testing.logging.TestLogEvent
import org.gradle.kotlin.dsl.support.serviceOf
import org.gradle.testing.jacoco.plugins.JacocoTaskExtension
import org.jetbrains.dokka.gradle.tasks.DokkaGenerateTask
import org.jetbrains.kotlin.gradle.dsl.KotlinJvmProjectExtension
import org.jetbrains.kotlin.gradle.dsl.KotlinMultiplatformExtension
import org.jetbrains.kotlin.gradle.dsl.abi.ExperimentalAbiValidation
import org.jetbrains.kotlin.gradle.plugin.mpp.Executable
import org.jetbrains.kotlin.gradle.plugin.mpp.KotlinNativeTarget
import org.jetbrains.kotlin.gradle.plugin.mpp.NativeBuildType
import org.jetbrains.kotlin.konan.target.HostManager
import org.jetbrains.kotlin.konan.target.KonanTarget

plugins {
    // Loaded once in the root classloader: the Kotlin/Native bundle build service cannot span per-project
    // classloaders. kbuild supplies the Kotlin and serialization plugin versions.
    id("com.eignex.kmp") apply false
    kotlin("plugin.serialization") apply false
}

// Published com.eignex:klause-* library modules, in dependency order.
val publishedLibraryModules = listOf(
    ":klause-core",
    ":klause-cp",
    ":klause-presolve",
    ":klause-dsl",
    ":klause-format-discrete",
    ":klause-format-math",
    ":klause-localsearch",
    ":klause-portfolio",
    ":klause-simplex",
    ":klause-simplex-exact",
    ":klause-lp",
    ":klause-numerical",
    ":klause-exact-linear",
    ":klause-polynomial",
    ":klause-format-flatzinc",
    ":klause-transcendental",
    ":klause-smt",
    ":klause-format-smtlib",
    ":klause-solver",
    ":klause",
)

val baseCliVersion = "0.0.1"
val utilPin = "0.0.1-ci.53177013478.1-20270101.180016-1"
val kumulantPin = "0.3.4-ci.50669543317.1-20261220.192743-1"
val skemaPin = "0.4.1-ci.50741204791.1-20261221.061428-1"

extra.set("baseCliVersion", baseCliVersion)
extra.set("utilPin", utilPin)
extra.set("kumulantPin", kumulantPin)
extra.set("skemaPin", skemaPin)

val internalKlauseApiAnnotation = "com.eignex.klause.InternalKlauseApi"

subprojects {
    pluginManager.withPlugin("com.eignex.lint") {
        extensions.configure<EignexBuildExtension> { jvmToolchain.set(25) }
        // The JVM test job passes -Plint=false because the lint job owns detekt and KDoc checks.
        extensions.configure<EignexLintExtension> {
            enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true))
        }
    }
    pluginManager.withPlugin("com.eignex.kmp") {
        extensions.configure<KotlinMultiplatformExtension> { applyDefaultHierarchyTemplate() }
    }
    pluginManager.withPlugin("com.eignex.cli") {
        extensions.configure<EignexCliExtension> {
            version.set(providers.gradleProperty("ciVersion").orElse(baseCliVersion))
        }
        extensions.configure<KotlinMultiplatformExtension> {
            sourceSets.commonMain.dependencies {
                implementation("com.eignex:util:$utilPin")
            }
            targets.withType<KotlinNativeTarget>().configureEach {
                binaries.withType<Executable>().configureEach {
                    if (target.konanTarget == KonanTarget.LINUX_X64 && buildType == NativeBuildType.RELEASE) {
                        // Kotlin's suggested threshold cut median wall time by 5% on solves lasting at least 100 ms.
                        binaryOption("preCodegenInlineThreshold", "40")
                    }
                }
            }
        }
    }
    // Local builds include Linux x64 and the supported host. Releases opt into every target with -Ptargets.full.
    pluginManager.withPlugin("org.jetbrains.kotlin.multiplatform") {
        val full = providers.gradleProperty("targets.full").isPresent
        val host = HostManager.hostOrNull
        extensions.configure<KotlinMultiplatformExtension> {
            jvm()
            if (full || host != null) linuxX64()
            if (full || host == KonanTarget.LINUX_ARM64) linuxArm64()
            if (full || host == KonanTarget.MACOS_ARM64) macosArm64()
            sourceSets.all {
                languageSettings.optIn(internalKlauseApiAnnotation)
            }
        }
    }
    pluginManager.withPlugin("org.jetbrains.kotlin.jvm") {
        extensions.configure<KotlinJvmProjectExtension> {
            sourceSets.all {
                languageSettings.optIn(internalKlauseApiAnnotation)
            }
        }
    }
}

// Internal support modules and the benchmark harness ship neither public API nor documentation.
configure(listOf(project(":klause-cli-core"), project(":klause-cli-solver"), project(":klause-test-fixtures"), project(":klause-bench"))) {
    pluginManager.withPlugin("com.eignex.publish") {
        extensions.configure<EignexPublishExtension> { publish.set(false) }
        tasks.withType<DokkaGenerateTask>().configureEach { enabled = false }
    }
    pluginManager.withPlugin("com.eignex.kmp") {
        tasks.matching { it.name == "checkKotlinAbi" || it.name == "updateKotlinAbi" }.configureEach {
            enabled = false
        }
    }
}

// Shared conventions for published KMP library modules.
configure(publishedLibraryModules.map(::project)) {
    pluginManager.apply("com.eignex.kmp")
    extensions.configure<EignexPublishExtension> {
        githubRepo.set("Eignex/klause")
        dokkaSourceLinkRef.set("main")
    }
    extensions.configure<KotlinMultiplatformExtension> {
        @OptIn(ExperimentalAbiValidation::class)
        abiValidation {
            filters {
                exclude {
                    annotatedWith.add(internalKlauseApiAnnotation)
                }
            }
        }
    }
    tasks.withType<AbstractTestTask>().configureEach {
        testLogging.events = testLogging.events + TestLogEvent.STARTED
        testLogging.info.events = testLogging.info.events + TestLogEvent.STARTED
        testLogging.showStandardStreams = true
        testLogging.exceptionFormat = TestExceptionFormat.FULL
    }
    // Coverage belongs to this solver; instrumenting dependencies adds startup work unrelated to its report.
    tasks.withType<Test>().configureEach {
        extensions.configure<JacocoTaskExtension> {
            includes = listOf("com.eignex.klause.*")
        }
    }
}

project(":klause") {
    extensions.configure<KotlinMultiplatformExtension> {
        sourceSets.commonMain.dependencies {
            for (module in publishedLibraryModules) {
                if (module != ":klause") api(project(module))
            }
        }
    }
}

fun platformPins(module: String, pin: String) =
    listOf("", "-jvm", "-linuxx64", "-linuxarm64", "-macosarm64").associate { suffix -> "$module$suffix" to pin }

val skemaPins = platformPins("skema", skemaPin)
val kumulantPins = platformPins("kumulant", kumulantPin)
val utilPins = platformPins("util", utilPin)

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
        val pins = if (name == "commonMainApi") utilPins + kumulantPins else skemaPins + kumulantPins + utilPins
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

tasks.register("compileReleaseLibraryMetadata") {
    group = "build"
    description = "Compiles commonMain metadata for all published library modules."
    dependsOn(publishedLibraryModules.map { "$it:compileCommonMainKotlinMetadata" })
}

tasks.register("checkAllKotlinAbi") {
    group = "verification"
    description = "Checks binary compatibility dumps for all published library modules."
    dependsOn(publishedLibraryModules.map { "$it:checkKotlinAbi" })
}

tasks.register("linuxX64TestAll") {
    group = "verification"
    description = "Runs Linux x64 native tests for all published library modules."
    dependsOn(
        publishedLibraryModules.map { path ->
            if (path == ":klause-solver") ":klause-solver:linuxX64TestParallel" else "$path:linuxX64Test"
        },
    )
}

tasks.register("publishLibrariesToSonatypeSnapshots") {
    group = "publishing"
    description = "Publishes all published library modules to Sonatype Snapshots."
    dependsOn(publishedLibraryModules.map { "$it:publishAllPublicationsToSonatypeSnapshotsRepository" })
}

val releaseVersion = providers.gradleProperty("ciVersion").orElse("SNAPSHOT")
val archiveOperations = serviceOf<ArchiveOperations>()

val mavenCentralBundleAll = tasks.register<Zip>("mavenCentralBundleAll") {
    group = "publishing"
    description = "Assembles one Maven Central deployment bundle for all published library modules."
    archiveBaseName.set("klause-maven-central-bundle")
    archiveVersion.set(releaseVersion)
    destinationDirectory.set(layout.buildDirectory.dir("maven-central-publishing"))
}

for (modulePath in publishedLibraryModules) {
    project(modulePath).pluginManager.withPlugin("io.github.sgtsilvio.gradle.maven-central-publishing") {
        val cleanStaging = project(modulePath).tasks.named("cleanMavenCentralStagingRepository")
        val stagePublications = project(modulePath).tasks.named("publishAllPublicationsToMavenCentralStagingRepository")
        val bundleTask = project(modulePath).tasks.named<Zip>("mavenCentralBundle")
        mavenCentralBundleAll.configure {
            dependsOn(cleanStaging, stagePublications)
            from(bundleTask.map { archiveOperations.zipTree(it.archiveFile) })
        }
    }
}

tasks.register<MavenCentralUploadTask>("publishLibrariesToMavenCentral") {
    group = "publishing"
    description = "Uploads, validates, and publishes the combined Klause library bundle to Maven Central."
    bundleFile.set(mavenCentralBundleAll.flatMap { it.archiveFile })
    deploymentName.set(releaseVersion.map { "com.eignex:klause:$it" })
    credentials.set(providers.credentials(PasswordCredentials::class.java, "mavenCentral"))
    deploymentIdFile.set(layout.buildDirectory.file("maven-central-publishing/deployment-id.txt"))
}

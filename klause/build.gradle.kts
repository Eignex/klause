plugins {
    id("com.eignex.kmp")
    kotlin("plugin.serialization")
}

eignexBuild { jvmToolchain.set(25) }

// The JVM test job passes -Plint=false because the lint job owns detekt and KDoc checks.
eignexLint { enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true)) }

tasks.withType<org.gradle.api.tasks.testing.AbstractTestTask>().configureEach {
    testLogging.events = testLogging.events + org.gradle.api.tasks.testing.logging.TestLogEvent.STARTED
    testLogging.info.events = testLogging.info.events + org.gradle.api.tasks.testing.logging.TestLogEvent.STARTED
    testLogging.showStandardStreams = true
    testLogging.exceptionFormat = org.gradle.api.tasks.testing.logging.TestExceptionFormat.FULL
}

// Coverage belongs to this solver; instrumenting dependencies adds startup work unrelated to its report.
kover {
    currentProject {
        instrumentation {
            includedClasses.add("com.eignex.klause.*")
        }
    }
}

eignexPublish {
    description.set("Kotlin solver for Boolean and integer constraint problems. Finds and samples satisfying solutions, picks the best under a weighted objective, and exports to CNF for external SAT engines.")
    githubRepo.set("Eignex/klause")
}

// Klause is published for the JVM and the Kotlin/Native compute hosts it ships a CLI for; those are
// the platforms where a solver's startup time and thread use are the point. JavaScript, Wasm, Windows
// Native and Apple mobile are not published.
//
// Default is host-only (jvm + linuxX64): the targets whose tests run on the linux runner, so
// local build/check and CI use the same target set. The release builds every target via -Ptargets.full.
val fullTargets = providers.gradleProperty("targets.full").isPresent
val hostTarget = org.jetbrains.kotlin.konan.target.HostManager.hostOrNull

val skemaPin = "0.4.1-20261215.102552-4"

kotlin {
    jvm()
    if (fullTargets || hostTarget != null) {
        linuxX64()
    }
    if (fullTargets || hostTarget == org.jetbrains.kotlin.konan.target.KonanTarget.LINUX_ARM64) {
        linuxArm64()
    }
    if (fullTargets || hostTarget == org.jetbrains.kotlin.konan.target.KonanTarget.MACOS_ARM64) {
        macosArm64()
    }
    applyDefaultHierarchyTemplate()

    sourceSets {
        commonMain.dependencies {
            api("com.eignex:util:0.0.1-ci.49657397191.1-20261215.215943-1")
            compileOnly("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
            api("com.eignex:skema:$skemaPin") {
                version { strictly(skemaPin) }
            }
            implementation("com.eignex:koblas:0.1.1-ci.49844801507.1-20261216.162149-1") {
                version { strictly("0.1.1-ci.49844801507.1-20261216.162149-1") }
            }
            implementation("com.eignex:kumulant:0.3.4-20261215.110238-156")
            implementation("com.eignex:kpermute:1.3.1-20261215.102541-9")
        }
        commonTest.dependencies {
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-cbor")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-protobuf")
        }
    }
}

// Bench-owned sources need internal engine access on each compute target without a published artifact.
val lpProfileSources = kotlin.sourceSets.create("lpProfile") {
    kotlin.srcDir(rootProject.file("klause-bench/src/lpProfileMain/kotlin"))
}
kotlin.targets.withType<org.jetbrains.kotlin.gradle.targets.jvm.KotlinJvmTarget>().configureEach {
    val main = compilations.getByName("main")
    main.compileTaskProvider.configure {
        if (fullTargets || hostTarget != null) {
            mustRunAfter("linkLpProfileReleaseExecutableLinuxX64")
        }
    }
    val profile = compilations.create("lpProfile") {
        associateWith(main)
        defaultSourceSet.dependsOn(lpProfileSources)
        defaultSourceSet.kotlin.srcDir(rootProject.file("klause-bench/src/lpProfileJvm/kotlin"))
    }
    tasks.register<Sync>("stageLpProfileJvm") {
        dependsOn(profile.compileTaskProvider)
        into(layout.buildDirectory.dir("lp-profile/jvm"))
        from(profile.output.allOutputs) { into("classes") }
        from(main.output.allOutputs) { into("classes") }
        from(profile.runtimeDependencyFiles) { into("lib") }
    }
}
kotlin.targets.withType<org.jetbrains.kotlin.gradle.plugin.mpp.KotlinNativeTarget>().configureEach {
    val main = compilations.getByName("main")
    val profile = compilations.create("lpProfile") {
        associateWith(main)
        defaultSourceSet.dependsOn(lpProfileSources)
        defaultSourceSet.kotlin.srcDir(rootProject.file("klause-bench/src/lpProfileNative/kotlin"))
    }
    binaries.executable("lpProfile", listOf(org.jetbrains.kotlin.gradle.plugin.mpp.NativeBuildType.RELEASE)) {
        compilation = profile
        baseName = "klause-lp-profile"
        entryPoint = "com.eignex.klause.bench.profile.main"
    }
}

dependencies {
    constraints {
        for (module in listOf("jvm", "linuxx64", "linuxarm64", "macosarm64")) {
            add("commonMainApi", "com.eignex:skema-$module:$skemaPin") {
                version { strictly(skemaPin) }
            }
        }
    }
}

dokka {
    dokkaSourceSets.configureEach {
        sourceLink {
            localDirectory.set(projectDir.resolve("src"))
            val sub = projectDir.relativeTo(rootDir).invariantSeparatorsPath
            val prefix = if (sub.isEmpty()) "src" else "$sub/src"
            remoteUrl("https://github.com/Eignex/${rootProject.name}/blob/main/$prefix")
            remoteLineSuffix.set("#L")
        }
    }
}

val jvmTestCompilation = kotlin.targets.getByName("jvm").compilations.getByName("test")

tasks.register<JavaExec>("basisTrace") {
    group = "bench"
    description = "Capture, list, replay, or benchmark the persistent real LP basis corpus."
    dependsOn(jvmTestCompilation.compileTaskProvider)
    classpath(jvmTestCompilation.output.allOutputs, jvmTestCompilation.runtimeDependencyFiles)
    mainClass.set("com.eignex.klause.simplex.basis.BasisTraceBenchmarkKt")
    workingDir(rootDir)
    systemProperty("klause.workspace.root", rootDir.absolutePath)
}

plugins {
    id("com.eignex.kmp")
    kotlin("plugin.serialization")
}

eignexBuild { jvmToolchain.set(25) }

// The JVM test job passes -Plint=false because the lint job owns detekt and KDoc checks.
eignexLint { enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true)) }

// Preserve exact whitespace and escapes in existing parser fixtures while checking new literals.
detekt {
    baseline.set(file("detekt-baseline.xml"))
}

tasks.withType<org.gradle.api.tasks.testing.AbstractTestTask>().configureEach {
    testLogging.events = testLogging.events + org.gradle.api.tasks.testing.logging.TestLogEvent.STARTED
    testLogging.info.events = testLogging.info.events + org.gradle.api.tasks.testing.logging.TestLogEvent.STARTED
    testLogging.showStandardStreams = true
    testLogging.exceptionFormat = org.gradle.api.tasks.testing.logging.TestExceptionFormat.FULL
}

// Coverage belongs to this solver; instrumenting dependencies adds startup work unrelated to its report.
tasks.withType<Test>().configureEach {
    extensions.configure<org.gradle.testing.jacoco.plugins.JacocoTaskExtension> {
        includes = listOf("com.eignex.klause.*")
    }
}

eignexPublish {
    description.set("Kotlin solver for Boolean and integer constraint problems. Finds and samples satisfying solutions, picks the best under a weighted objective, and exports to CNF for external SAT engines.")
    githubRepo.set("Eignex/klause")
    dokkaSourceLinkRef.set("main")
}

val skemaPin = "0.4.1-ci.50741204791.1-20261221.061428-1"

kotlin {
    applyDefaultHierarchyTemplate()

    sourceSets {
        commonMain.dependencies {
            api("com.eignex:util:0.0.1-ci.52366683443.1-20261228.191711-1")
            compileOnly("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
            api("com.eignex:skema:$skemaPin") {
                version { strictly(skemaPin) }
            }
            implementation("com.eignex:kumulant:0.3.4-ci.50669543317.1-20261220.192743-1")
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
val hasLinuxX64 = "linuxX64" in kotlin.targets.names
kotlin.targets.withType<org.jetbrains.kotlin.gradle.targets.jvm.KotlinJvmTarget>().configureEach {
    val main = compilations.getByName("main")
    main.compileTaskProvider.configure {
        if (hasLinuxX64) {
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
    if (konanTarget == org.jetbrains.kotlin.konan.target.KonanTarget.LINUX_X64) {
        val testBinary = binaries.getTest(org.jetbrains.kotlin.gradle.plugin.mpp.NativeBuildType.DEBUG)
        val linkTask = testBinary.linkTaskProvider
        val isLinuxX64Host = org.jetbrains.kotlin.konan.target.HostManager.hostOrNull ==
            org.jetbrains.kotlin.konan.target.KonanTarget.LINUX_X64
        // Partition suites across four complementary shards; the final shard excludes the first three so new packages run automatically.
        val shardIncludes = listOf(
            listOf("com.eignex.klause.formats.*"),
            listOf("com.eignex.klause.arithmetic.*", "com.eignex.klause.count.*"),
            listOf("com.eignex.klause.solver.*", "com.eignex.klause.theory.*"),
        )
        val shardTasks = (1..shardIncludes.size + 1).map { shard ->
            val shardName = "linuxX64TestShard$shard"
            tasks.register<org.jetbrains.kotlin.gradle.targets.native.tasks.KotlinNativeHostTest>(shardName) {
                group = "verification"
                description = "Runs shard $shard of Linux x64 native tests."
                targetName = "linuxX64"
                enabled = isLinuxX64Host
                workingDir = projectDir.absolutePath
                dependsOn(linkTask)
                executable(linkTask.flatMap { it.outputFile })
                binaryResultsDirectory.convention(layout.buildDirectory.dir("test-results/$shardName/binary"))
                reports.html.outputLocation.convention(layout.buildDirectory.dir("reports/tests/$shardName"))
                reports.junitXml.outputLocation.convention(layout.buildDirectory.dir("test-results/$shardName"))
                filter.isFailOnNoMatchingTests = true
                if (shard <= shardIncludes.size) {
                    filter.setIncludePatterns(*shardIncludes[shard - 1].toTypedArray())
                } else {
                    filter.setExcludePatterns(*shardIncludes.flatten().toTypedArray())
                }
            }
        }
        tasks.register("linuxX64TestParallel") {
            group = "verification"
            description = "Runs all Linux x64 native tests across parallel shards."
            dependsOn(shardTasks)
        }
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

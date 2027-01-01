plugins {
    id("com.eignex.kmp")
    kotlin("plugin.serialization")
}

// Preserve exact whitespace and escapes in existing parser fixtures while checking new literals.
detekt {
    baseline.set(file("detekt-baseline.xml"))
}

eignexPublish {
    description.set("Kotlin solver for Boolean and integer constraint problems. Finds and samples satisfying solutions, picks the best under a weighted objective, and exports to CNF for external SAT engines.")
}

val skemaPin = "0.4.1-ci.50741204791.1-20261221.061428-1"

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            api(project(":klause-cp"))
            api(project(":klause-localsearch"))
            api(project(":klause-simplex"))
            api(project(":klause-simplex-exact"))
            api(project(":klause-lp"))
            api(project(":klause-numerical"))
            api(project(":klause-exact-linear"))
            api(project(":klause-polynomial"))
            api(project(":klause-transcendental"))
            api(project(":klause-smt"))
            compileOnly("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
            api("com.eignex:skema:$skemaPin") {
                version { strictly(skemaPin) }
            }
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-protobuf")
        }
    }
}

kotlin.targets.withType<org.jetbrains.kotlin.gradle.plugin.mpp.KotlinNativeTarget>().configureEach {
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

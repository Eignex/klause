plugins {
    id("com.eignex.kmp")
    kotlin("plugin.serialization")
}

// Preserve exact whitespace and escapes in existing parser fixtures while checking new literals.
detekt {
    baseline.set(file("detekt-baseline.xml"))
}

eignexPublish {
    description.set("Multi-engine presolve, portfolio, ALNS, and source pipeline orchestration for the Klause constraint solver.")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-core"))
            api(project(":klause-cp"))
            api(project(":klause-localsearch"))
            api(project(":klause-lp"))
            api(project(":klause-exact-linear"))
            implementation(project(":klause-simplex"))
            implementation(project(":klause-simplex-exact"))
            implementation(project(":klause-numerical"))
            implementation(project(":klause-polynomial"))
            implementation(project(":klause-transcendental"))
            compileOnly("org.jetbrains.kotlinx:kotlinx-serialization-core")
        }
        commonTest.dependencies {
            implementation(project(":klause-test-fixtures"))
            implementation(project(":klause-dsl"))
            implementation(project(":klause-format-discrete"))
            implementation(project(":klause-format-flatzinc"))
            implementation(project(":klause-format-math"))
            implementation(project(":klause-format-smtlib"))
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-core")
            implementation("org.jetbrains.kotlinx:kotlinx-serialization-json")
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

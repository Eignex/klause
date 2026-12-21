import org.jetbrains.kotlin.gradle.ExperimentalWasmDsl

plugins {
    id("com.eignex.kmp")
    id("com.eignex.publish.github")
}

eignexPublish {
    description.set(
        "Shared Kotlin Multiplatform utilities: primitive collections, array helpers, " +
                "concurrency primitives, and platform support."
    )
    githubRepo.set("Eignex/util")
    dokkaSourceLinkRef.set("main")
}

// Routine checks cover JVM + Linux x64; release validation opts into every target.
val fullTargets = providers.gradleProperty("targets.full").isPresent

eignexBuild {
    jvmToolchain.set(17)
    abiValidationEnabled.set(fullTargets)
}

@OptIn(ExperimentalWasmDsl::class)
kotlin {
    compilerOptions.freeCompilerArgs.add("-Xexpect-actual-classes")
    jvm()
    linuxX64()
    if (!fullTargets && System.getProperty("os.name").startsWith("Mac")) macosArm64()
    if (fullTargets) {
        js { browser(); nodejs() }
        wasmJs { browser(); nodejs() }
        wasmWasi { wasmtime() }
        linuxArm64()
        macosArm64(); mingwX64()
        iosX64(); iosArm64(); iosSimulatorArm64()
    }

    applyDefaultHierarchyTemplate()
    sourceSets {
        val hostMain = create("hostMain") { dependsOn(commonMain.get()) }
        jvmMain.get().dependsOn(hostMain)
        nativeMain.get().dependsOn(hostMain)
        val hostTest = create("hostTest") { dependsOn(commonTest.get()) }
        jvmTest.get().dependsOn(hostTest)
        nativeTest.get().dependsOn(hostTest)

        nativeMain.dependencies {
            api("com.ionspin.kotlin:bignum:0.3.10")
        }

        val systemMain = create("systemMain") { dependsOn(hostMain) }
        jvmMain.get().dependsOn(systemMain)
        val posixMain = create("posixMain") {
            dependsOn(nativeMain.get())
            dependsOn(systemMain)
        }
        linuxMain.get().dependsOn(posixMain)
        if (!fullTargets && System.getProperty("os.name").startsWith("Mac")) appleMain.get().dependsOn(posixMain)
        if (fullTargets) {
            appleMain.get().dependsOn(posixMain)
            val singleThreadMain = create("singleThreadMain") { dependsOn(commonMain.get()) }
            jsMain.get().dependsOn(singleThreadMain)
            wasmJsMain.get().dependsOn(singleThreadMain)
            wasmWasiMain.get().dependsOn(singleThreadMain)
        }
    }
}

// Select an installed simulator in CI rather than relying on a particular iPhone model.
tasks.withType<org.jetbrains.kotlin.gradle.targets.native.tasks.KotlinNativeSimulatorTest>().configureEach {
    providers.gradleProperty("iosSimulatorDevice").orNull?.let { device.set(it) }
}

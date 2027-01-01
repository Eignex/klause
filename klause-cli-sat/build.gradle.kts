import org.jetbrains.kotlin.gradle.plugin.mpp.Executable
import org.jetbrains.kotlin.gradle.plugin.mpp.KotlinNativeTarget
import org.jetbrains.kotlin.gradle.plugin.mpp.NativeBuildType
import org.jetbrains.kotlin.konan.target.KonanTarget

plugins {
    id("com.eignex.cli")
}

eignexBuild { jvmToolchain.set(25) }

// The JVM test job passes -Plint=false because the lint job owns detekt and KDoc checks.
eignexLint { enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true)) }

val baseCliVersion = "0.0.1"
val cliVersion = providers.gradleProperty("ciVersion").orElse(baseCliVersion)

eignexCli {
    mainClass.set("com.eignex.klause.cli.sat.SatMainKt")
    entryPoint.set("com.eignex.klause.cli.sat.main")
    appName.set("Klause SAT")
    appId.set("com.eignex.klause.sat")
    version.set(cliVersion)
    releaseAssetPrefix.set("klause-sat")
}

kotlin {
    targets.withType<KotlinNativeTarget>().configureEach {
        binaries.withType<Executable>().configureEach {
            if (target.konanTarget == KonanTarget.LINUX_X64 && buildType == NativeBuildType.RELEASE) {
                binaryOption("preCodegenInlineThreshold", "40")
            }
        }
    }

    sourceSets {
        commonMain.dependencies {
            implementation("com.eignex:util:0.0.1-ci.52926816227.1-20261231.075410-1")
            implementation(project(":klause-core"))
            implementation(project(":klause-cp"))
            implementation(project(":klause-localsearch"))
            implementation(project(":klause-format-discrete"))
        }
    }
}

plugins {
    id("com.eignex.cli")
}

eignexCli {
    mainClass.set("com.eignex.klause.cli.mip.MipMainKt")
    entryPoint.set("com.eignex.klause.cli.mip.main")
    appName.set("Klause MIP")
    appId.set("com.eignex.klause.mip")
    releaseAssetPrefix.set("klause-mip")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-cli-core"))
            implementation(project(":klause-format-math"))
        }
        jvmTest.dependencies {
            implementation(project(path = ":klause-cli-core", configuration = "jvmTestSupport"))
        }
    }
}

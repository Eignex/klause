plugins {
    id("com.eignex.cli")
}

eignexCli {
    mainClass.set("com.eignex.klause.cli.smt.SmtMainKt")
    entryPoint.set("com.eignex.klause.cli.smt.main")
    appName.set("Klause SMT")
    appId.set("com.eignex.klause.smt")
    releaseAssetPrefix.set("klause-smt")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            api(project(":klause-cli-solver"))
            implementation(project(":klause-format-smtlib"))
            implementation("co.touchlab:kermit:2.1.0")
        }
        jvmTest.dependencies {
            implementation(project(path = ":klause-cli-core", configuration = "jvmTestSupport"))
            implementation(project(path = ":klause-cli-solver", configuration = "jvmTestSupport"))
        }
    }
}

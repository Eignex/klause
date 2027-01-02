plugins {
    id("com.eignex.cli")
}

eignexCli {
    mainClass.set("com.eignex.klause.cli.sat.SatMainKt")
    entryPoint.set("com.eignex.klause.cli.sat.main")
    appName.set("Klause SAT")
    appId.set("com.eignex.klause.sat")
    releaseAssetPrefix.set("klause-sat")
}

kotlin {
    sourceSets {
        commonMain.dependencies {
            implementation(project(":klause-core"))
            implementation(project(":klause-cp"))
            implementation(project(":klause-presolve"))
            implementation(project(":klause-localsearch"))
            implementation(project(":klause-portfolio"))
            implementation(project(":klause-format-discrete"))
        }
    }
}

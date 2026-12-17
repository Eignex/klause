plugins {
    id("com.eignex.cli")
}

eignexBuild { jvmToolchain.set(25) }

// The JVM test job passes -Plint=false because the lint job owns detekt and KDoc checks.
eignexLint { enabled.set(providers.gradleProperty("lint").map(String::toBoolean).orElse(true)) }

// Build identity, mirrored by the MiniZinc solver configuration checked below. These feed the
// generated BuildInfo that `--version` reports.
val cliAppName = "Klause"
val cliAppId = "com.eignex.klause"
val cliVersion = "0.0.1"

eignexCli {
    mainClass.set("com.eignex.klause.cli.MainKt")
    entryPoint.set("com.eignex.klause.cli.main")
    appName.set(cliAppName)
    appId.set(cliAppId)
    version.set(cliVersion)
}

// MiniZinc reports the solver id, name and version from the .msc while the CLI reports them from
// BuildInfo, so the two can disagree with nothing failing until someone compares `--version`
// against `minizinc --solvers`. Assert the pair here instead.
val mznSolverConfig =
    rootProject.layout.projectDirectory.file("klause-mzn-lib/share/minizinc/solvers/klause.msc")

val checkMznSolverConfig = tasks.register("checkMznSolverConfig") {
    group = "verification"
    description = "Asserts the MiniZinc solver configuration agrees with the CLI build identity."
    val msc = mznSolverConfig
    val expected = mapOf("id" to cliAppId, "name" to cliAppName, "version" to cliVersion)
    inputs.file(msc)
    inputs.property("expected", expected)
    doLast {
        val file = msc.asFile
        @Suppress("UNCHECKED_CAST")
        val config = groovy.json.JsonSlurper().parse(file) as Map<String, Any?>
        val drift = expected.mapNotNull { (field, want) ->
            val got = config[field]
            if (got == want) null else "  $field: .msc has \"$got\", the build declares \"$want\""
        }
        if (drift.isNotEmpty()) {
            throw GradleException(
                "${file.name} disagrees with the CLI build identity:\n" + drift.joinToString("\n"),
            )
        }
    }
}

tasks.named("check") { dependsOn(checkMznSolverConfig) }

kotlin {
    jvm()
    // Windows uses the JVM distribution, since MinGW would need its own filesystem actuals.
    // The full native matrix is opt-in via -Ptargets.full, as in :klause.
    linuxX64()
    if (providers.gradleProperty("targets.full").isPresent) {
        linuxArm64()
        macosArm64()
    }

    sourceSets {
        commonMain.dependencies {
            implementation("com.eignex:util:0.0.1-ci.49657397191.1-20261215.215943-1")
            implementation(project(":klause"))
            implementation("co.touchlab:kermit:2.1.0")
            // SolveStats exposes kumulant summary types, rendered as %%%mzn-stat lines.
            implementation("com.eignex:kumulant:0.3.4-20261215.110238-156")
        }
    }
}

// A solve of seconds never repays the optimizing compiler; JAVA_OPTS or KLAUSE_CLI_OPTS can raise the tier for
// long runs.
val cliTierJvmOpt = "-XX:TieredStopAtLevel=1"

// Class loading and linking take a large share of a short JVM solve, so the JVM distribution ships an AOT
// cache recorded by a training run over the inputs below. The launcher maps it when it matches the running
// JDK and jars and starts without it otherwise. A rejected cache logs to stdout, where solver output goes,
// so the launcher silences the cache's log tags.
val aotCacheName = "klause-cli.aot"
val aotAppHome = "__APP_HOME__"
val aotLogJvmOpt = "-Xlog:aot*=off,cds*=off"
val aotTrainingCorpus = rootProject.layout.projectDirectory.dir("klause-bench/smoke-corpus")
val aotTrainingCases = listOf(
    listOf("smtlib/lra-scoped-near-parallel.smt2"),
    listOf("smtlib/lra-scoped-near-parallel-unsat.smt2"),
    listOf("smtlib/lra-rational.smt2"),
    listOf("smtlib/idl-relative-wheel.smt2"),
    listOf("smtlib/lia-disjunction.smt2"),
    listOf("smtlib/lia-opt.smt2"),
    listOf("smtlib/lira-strict-chain.smt2"),
    listOf("smtlib/real-function-congruence.smt2"),
    listOf("smtlib/wide-array-function.smt2"),
    listOf("smtlib/euclidean-conflict.smt2"),
    listOf("dimacs/random3sat-50-200.cnf"),
    listOf("dimacs/maxsat-tiny.wcnf"),
    listOf("opb/setcover-tiny.opb"),
    listOf("xcsp3/magic-square-3.xml"),
    listOf("xcsp3/sum-opt-tiny.xml"),
    listOf("mps/blend-tiny.mps"),
    listOf("mps/pure-real-min.mps", "--exact"),
    listOf("lp/semi-continuous.lp"),
    listOf("nl/feasible.nl"),
    listOf("real-finite-domains-v1/guarded-values.fzn"),
    listOf("divmod/truncating.fzn"),
)

val startScriptsForJvm = tasks.named<CreateStartScripts>("startScriptsForJvm")

tasks.withType<CreateStartScripts>().configureEach {
    // Locals keep script object references out of the configuration cache.
    val appHome = aotAppHome
    val launcherJvmOpts = listOf(cliTierJvmOpt, "-XX:AOTCache=$appHome/lib/$aotCacheName", aotLogJvmOpt)
    inputs.property("launcherJvmOpts", launcherJvmOpts)
    doFirst { defaultJvmOpts = (defaultJvmOpts ?: emptyList()) + launcherJvmOpts }
    // The start script quotes its default options literally, so the cache path is spliced in afterwards.
    doLast {
        val unix = unixScript
        unix.writeText(unix.readText().replace("$appHome/lib/", "'\"\$APP_HOME\"'/lib/"))
        val windows = windowsScript
        windows.writeText(windows.readText().replace("$appHome/lib/", "%APP_HOME%\\lib\\"))
    }
}

// The cache records the classpath relative to its common directory, so a staged lib/ in launcher order
// produces a cache that the installed lib/ matches.
val stageAotTrainingLib = tasks.register<Sync>("stageAotTrainingLib") {
    from(startScriptsForJvm.map { checkNotNull(it.classpath) })
    into(layout.buildDirectory.dir("aot-training/lib"))
}

val recordAotCache = tasks.register<JavaExec>("recordAotCache") {
    group = "distribution"
    description = "Records the JVM distribution's AOT cache from a training run."
    val stagedLib = layout.buildDirectory.dir("aot-training/lib")
    val launcherOrder = startScriptsForJvm.map { script -> checkNotNull(script.classpath).map { it.name } }
    dependsOn(stageAotTrainingLib)
    classpath(stagedLib.zip(launcherOrder) { lib, names -> names.map { lib.file(it) } })
    mainClass.set("com.eignex.klause.cli.AotTraining")
    javaLauncher.set(javaToolchains.launcherFor { languageVersion.set(JavaLanguageVersion.of(25)) })
    val cache = layout.buildDirectory.file("aot-training/$aotCacheName")
    outputs.file(cache)
    val corpus = aotTrainingCorpus
    val cases = aotTrainingCases
    inputs.files(cases.map { corpus.file(it.first()) }).withPathSensitivity(PathSensitivity.RELATIVE)
    inputs.property("trainingCases", cases)
    jvmArgs(cliTierJvmOpt, aotLogJvmOpt)
    jvmArgumentProviders += CommandLineArgumentProvider {
        listOf("-XX:AOTCacheOutput=${cache.get().asFile.absolutePath}")
    }
    argumentProviders += CommandLineArgumentProvider {
        cases.flatMapIndexed { index, case ->
            val separator = if (index == 0) emptyList() else listOf("::")
            separator + corpus.file(case.first()).asFile.absolutePath + case.drop(1) + listOf("-t", "10000")
        }
    }
    doFirst { cache.get().asFile.delete() }
    doLast { check(cache.get().asFile.isFile) { "the training run wrote no AOT cache" } }
}

the<DistributionContainer>().named("jvm") {
    contents { from(recordAotCache) { into("lib") } }
}

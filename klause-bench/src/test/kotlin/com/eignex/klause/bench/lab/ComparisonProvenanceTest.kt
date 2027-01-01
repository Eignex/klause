package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.BuildProvenance
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarEntry
import java.util.jar.JarOutputStream
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals

class ComparisonProvenanceTest {
    @ParameterizedTest
    @ValueSource(strings = ["", "\""])
    fun `managed recording destinations do not change runtime identity`(quote: String) {
        val arguments = "\"-Xmx2560m\"\n" +
            "$quote-XX:StartFlightRecording=filename=/local/cases/1/out/report/cli.jfr," +
            "settings=profile,dumponexit=true$quote"
        val before = BuildProvenance(
            emptyMap(), emptyMap(), mapOf("lab.cli.args" to arguments), "Linux", "amd64",
        )
        val after = before.copy(runtimeOptions = mapOf("lab.cli.args" to arguments.replace("cases/1", "cases/2")))

        assertEquals(ComparisonProvenance.runtimeFingerprint(before), ComparisonProvenance.runtimeFingerprint(after))
        assertEquals(arguments, before.runtimeOptions["lab.cli.args"])
        assertNotEquals(before.fingerprint, after.fingerprint)
    }

    @ParameterizedTest
    @ValueSource(strings = ["-Dproperty=", "\"-Dproperty=", "prefix"])
    fun `recording flag text embedded in another argument retains runtime identity`(prefix: String) {
        val arguments = "$prefix-XX:StartFlightRecording=filename=/local/cases/1/out/report/cli.jfr,settings=profile"
        val before = BuildProvenance(
            emptyMap(), emptyMap(), mapOf("lab.cli.args" to arguments), "Linux", "amd64",
        )
        val after = before.copy(runtimeOptions = mapOf("lab.cli.args" to arguments.replace("cases/1", "cases/2")))

        assertNotEquals(ComparisonProvenance.runtimeFingerprint(before), ComparisonProvenance.runtimeFingerprint(after))
    }

    @ParameterizedTest
    @ValueSource(strings = ["settings=default", "-Xmx1280m", "stackdepth=64", "custom.jfr", "unknown=true"])
    fun `runtime identity retains recording settings and other JVM arguments`(change: String) {
        val arguments = "-Xmx2560m\n-XX:FlightRecorderOptions=stackdepth=128\n" +
            "-XX:StartFlightRecording=filename=/local/cases/1/out/report/cli.jfr,settings=profile,dumponexit=true"
        val before = BuildProvenance(
            emptyMap(), emptyMap(), mapOf("lab.cli.args" to arguments), "Linux", "amd64",
        )
        val changed = when (change) {
            "settings=default" -> arguments.replace("settings=profile", change)
            "-Xmx1280m" -> arguments.replace("-Xmx2560m", change)
            "stackdepth=64" -> arguments.replace("stackdepth=128", change)
            "custom.jfr" -> arguments.replace("cli.jfr", change)
            else -> "$arguments\n$change"
        }
        val after = before.copy(runtimeOptions = mapOf("lab.cli.args" to changed))

        assertNotEquals(ComparisonProvenance.runtimeFingerprint(before), ComparisonProvenance.runtimeFingerprint(after))
    }

    @Test
    fun `cached harness classes retain exact identities and recheck changed files`(@TempDir root: Path) {
        val classes = Files.createDirectory(root.resolve("classes"))
        val file = classes.resolve("com/eignex/klause/bench/Fixture.class")
        Files.createDirectories(file.parent)
        Files.writeString(file, "original")
        val library = Files.writeString(root.resolve("library.jar"), "library").toFile()
        val classpath = listOf(classes.toFile(), library)
        val cache = root.resolve("cache")
        val fresh = ComparisonProvenance.capture(classes.toFile(), classpath, null)
        assertEquals(fresh, ComparisonProvenance.capture(classes.toFile(), classpath, cache))
        assertEquals(fresh, ComparisonProvenance.capture(classes.toFile(), classpath, cache))
        val modified = Files.getLastModifiedTime(file)

        Files.writeString(file, "modified")
        Files.setLastModifiedTime(file, modified)

        val changed = ComparisonProvenance.capture(classes.toFile(), classpath, cache)
        assertNotEquals(fresh, changed)
        assertEquals(ComparisonProvenance.capture(classes.toFile(), classpath, null), changed)
    }

    @ParameterizedTest
    @ValueSource(
        strings = [
            "harness",
            "catalog",
            "library",
            "solver",
            "solver-core",
            "solver-cp",
            "solver-dsl",
            "solver-exact-linear",
            "solver-format-discrete",
            "solver-format-flatzinc",
            "solver-format-math",
            "solver-format-smtlib",
            "solver-localsearch",
            "solver-lp",
            "solver-numerical",
            "solver-polynomial",
            "solver-portfolio",
            "solver-presolve",
            "solver-simplex",
            "solver-simplex-exact",
            "solver-smt",
            "solver-orchestrator",
            "solver-transcendental",
            "solver-cli",
            "solver-cli-core",
            "solver-cli-minizinc",
            "solver-cli-mip",
            "solver-cli-sat",
            "solver-cli-smt",
        ],
    )
    fun `comparison identities separate harness and library changes from solver revisions`(
        kind: String,
        @TempDir root: File,
    ) {
        val harness = root.resolve("bench.jar")
        val library = root.resolve("sdk.jar")
        val solver = root.resolve("klause-jvm-SNAPSHOT.jar")
        val solverCore = root.resolve("klause-core-jvm-SNAPSHOT.jar")
        val solverCp = root.resolve("klause-cp-jvm-SNAPSHOT.jar")
        val solverDsl = root.resolve("klause-dsl-jvm-SNAPSHOT.jar")
        val solverExactLinear = root.resolve("klause-exact-linear-jvm-SNAPSHOT.jar")
        val solverFormatDiscrete = root.resolve("klause-format-discrete-jvm-SNAPSHOT.jar")
        val solverFormatFlatzinc = root.resolve("klause-format-flatzinc-jvm-SNAPSHOT.jar")
        val solverFormatMath = root.resolve("klause-format-math-jvm-SNAPSHOT.jar")
        val solverFormatSmtlib = root.resolve("klause-format-smtlib-jvm-SNAPSHOT.jar")
        val solverLocalSearch = root.resolve("klause-localsearch-jvm-SNAPSHOT.jar")
        val solverLp = root.resolve("klause-lp-jvm-SNAPSHOT.jar")
        val solverNumerical = root.resolve("klause-numerical-jvm-SNAPSHOT.jar")
        val solverPolynomial = root.resolve("klause-polynomial-jvm-SNAPSHOT.jar")
        val solverPortfolio = root.resolve("klause-portfolio-jvm-SNAPSHOT.jar")
        val solverPresolve = root.resolve("klause-presolve-jvm-SNAPSHOT.jar")
        val solverSimplex = root.resolve("klause-simplex-jvm-SNAPSHOT.jar")
        val solverSimplexExact = root.resolve("klause-simplex-exact-jvm-SNAPSHOT.jar")
        val solverSmt = root.resolve("klause-smt-jvm-SNAPSHOT.jar")
        val solverOrchestrator = root.resolve("klause-solver-jvm-SNAPSHOT.jar")
        val solverTranscendental = root.resolve("klause-transcendental-jvm-SNAPSHOT.jar")
        val solverCli = root.resolve("klause-cli-jvm-SNAPSHOT.jar")
        val solverCliCore = root.resolve("klause-cli-core-jvm-SNAPSHOT.jar")
        val solverCliMinizinc = root.resolve("klause-cli-minizinc-jvm-SNAPSHOT.jar")
        val solverCliMip = root.resolve("klause-cli-mip-jvm-SNAPSHOT.jar")
        val solverCliSat = root.resolve("klause-cli-sat-jvm-SNAPSHOT.jar")
        val solverCliSmt = root.resolve("klause-cli-smt-jvm-SNAPSHOT.jar")
        val classpath = listOf(
            harness, library, solver, solverCore, solverCp, solverDsl, solverExactLinear, solverFormatDiscrete,
            solverFormatFlatzinc, solverFormatMath, solverFormatSmtlib, solverLocalSearch, solverLp, solverNumerical,
            solverPolynomial, solverPortfolio, solverPresolve, solverSimplex, solverSimplexExact, solverSmt,
            solverOrchestrator,
            solverTranscendental, solverCli, solverCliCore, solverCliMinizinc, solverCliMip, solverCliSat, solverCliSmt,
        )
        for (file in classpath) {
            JarOutputStream(file.outputStream()).use { jar ->
                jar.putNextEntry(JarEntry("com/eignex/klause/bench/Fixture.class"))
                jar.write("original".toByteArray())
                jar.closeEntry()
            }
        }
        val before = ComparisonProvenance.capture(harness, classpath)
        val changed = when (kind) {
            "harness", "catalog" -> harness
            "library" -> library
            "solver-core" -> solverCore
            "solver-cp" -> solverCp
            "solver-dsl" -> solverDsl
            "solver-exact-linear" -> solverExactLinear
            "solver-format-discrete" -> solverFormatDiscrete
            "solver-format-flatzinc" -> solverFormatFlatzinc
            "solver-format-math" -> solverFormatMath
            "solver-format-smtlib" -> solverFormatSmtlib
            "solver-localsearch" -> solverLocalSearch
            "solver-lp" -> solverLp
            "solver-numerical" -> solverNumerical
            "solver-polynomial" -> solverPolynomial
            "solver-portfolio" -> solverPortfolio
            "solver-presolve" -> solverPresolve
            "solver-simplex" -> solverSimplex
            "solver-simplex-exact" -> solverSimplexExact
            "solver-smt" -> solverSmt
            "solver-orchestrator" -> solverOrchestrator
            "solver-transcendental" -> solverTranscendental
            "solver-cli" -> solverCli
            "solver-cli-core" -> solverCliCore
            "solver-cli-minizinc" -> solverCliMinizinc
            "solver-cli-mip" -> solverCliMip
            "solver-cli-sat" -> solverCliSat
            "solver-cli-smt" -> solverCliSmt
            else -> solver
        }

        JarOutputStream(changed.outputStream()).use { jar ->
            jar.putNextEntry(JarEntry("com/eignex/klause/bench/Fixture.class"))
            jar.write((if (kind == "catalog") "original" else "changed").toByteArray())
            jar.closeEntry()
            if (kind == "catalog") {
                jar.putNextEntry(JarEntry("com/eignex/klause/bench/catalog/fixtures.tsv"))
                jar.write("row".toByteArray())
                jar.closeEntry()
            }
        }
        val after = ComparisonProvenance.capture(harness, classpath)

        assertEquals(changed == harness, before.harnessFingerprint != after.harnessFingerprint)
        assertEquals(kind == "library", before.libraryFingerprint != after.libraryFingerprint)
    }

    @ParameterizedTest
    @ValueSource(
        strings = [
            "solver",
            "solver-core",
            "solver-cp",
            "solver-dsl",
            "solver-exact-linear",
            "solver-format-discrete",
            "solver-format-flatzinc",
            "solver-format-math",
            "solver-format-smtlib",
            "solver-localsearch",
            "solver-lp",
            "solver-numerical",
            "solver-polynomial",
            "solver-portfolio",
            "solver-presolve",
            "solver-simplex",
            "solver-simplex-exact",
            "solver-smt",
            "solver-orchestrator",
            "solver-transcendental",
            "solver-cli",
            "solver-cli-core",
            "solver-cli-minizinc",
            "solver-cli-mip",
            "solver-cli-sat",
            "solver-cli-smt",
            "aot-cache",
            "aot-release",
            "library",
            "launcher",
        ],
    )
    fun `runtime identity retains launchers and dependency bytes across solver revisions`(kind: String) {
        val before = BuildProvenance(
            mapOf(
                "bin/klause-cli" to "launcher",
                "lib/klause-jvm-SNAPSHOT.jar" to "solver",
                "lib/klause-core-jvm-SNAPSHOT.jar" to "solver-core",
                "lib/klause-cp-jvm-SNAPSHOT.jar" to "solver-cp",
                "lib/klause-dsl-jvm-SNAPSHOT.jar" to "solver-dsl",
                "lib/klause-exact-linear-jvm-SNAPSHOT.jar" to "solver-exact-linear",
                "lib/klause-format-discrete-jvm-SNAPSHOT.jar" to "solver-format-discrete",
                "lib/klause-format-flatzinc-jvm-SNAPSHOT.jar" to "solver-format-flatzinc",
                "lib/klause-format-math-jvm-SNAPSHOT.jar" to "solver-format-math",
                "lib/klause-format-smtlib-jvm-SNAPSHOT.jar" to "solver-format-smtlib",
                "lib/klause-localsearch-jvm-SNAPSHOT.jar" to "solver-localsearch",
                "lib/klause-lp-jvm-SNAPSHOT.jar" to "solver-lp",
                "lib/klause-numerical-jvm-SNAPSHOT.jar" to "solver-numerical",
                "lib/klause-polynomial-jvm-SNAPSHOT.jar" to "solver-polynomial",
                "lib/klause-portfolio-jvm-SNAPSHOT.jar" to "solver-portfolio",
                "lib/klause-presolve-jvm-SNAPSHOT.jar" to "solver-presolve",
                "lib/klause-simplex-jvm-SNAPSHOT.jar" to "solver-simplex",
                "lib/klause-simplex-exact-jvm-SNAPSHOT.jar" to "solver-simplex-exact",
                "lib/klause-smt-jvm-SNAPSHOT.jar" to "solver-smt",
                "lib/klause-solver-jvm-SNAPSHOT.jar" to "solver-orchestrator",
                "lib/klause-transcendental-jvm-SNAPSHOT.jar" to "solver-transcendental",
                "lib/klause-cli-jvm-SNAPSHOT.jar" to "solver-cli",
                "lib/klause-cli-core-jvm-SNAPSHOT.jar" to "solver-cli-core",
                "lib/klause-cli-minizinc-jvm-SNAPSHOT.jar" to "solver-cli-minizinc",
                "lib/klause-cli-mip-jvm-SNAPSHOT.jar" to "solver-cli-mip",
                "lib/klause-cli-sat-jvm-SNAPSHOT.jar" to "solver-cli-sat",
                "lib/klause-cli-smt-jvm-SNAPSHOT.jar" to "solver-cli-smt",
                "lib/klause-cli.aot" to "cache",
                "lib/klause-cli.aot.release" to "release",
                "lib/dependency.jar" to "library",
            ),
            mapOf("bin/java" to "java"), emptyMap(), "Linux", "amd64"
        )
        val key = when (kind) {
            "solver" -> "lib/klause-jvm-SNAPSHOT.jar"
            "solver-core" -> "lib/klause-core-jvm-SNAPSHOT.jar"
            "solver-cp" -> "lib/klause-cp-jvm-SNAPSHOT.jar"
            "solver-dsl" -> "lib/klause-dsl-jvm-SNAPSHOT.jar"
            "solver-exact-linear" -> "lib/klause-exact-linear-jvm-SNAPSHOT.jar"
            "solver-format-discrete" -> "lib/klause-format-discrete-jvm-SNAPSHOT.jar"
            "solver-format-flatzinc" -> "lib/klause-format-flatzinc-jvm-SNAPSHOT.jar"
            "solver-format-math" -> "lib/klause-format-math-jvm-SNAPSHOT.jar"
            "solver-format-smtlib" -> "lib/klause-format-smtlib-jvm-SNAPSHOT.jar"
            "solver-localsearch" -> "lib/klause-localsearch-jvm-SNAPSHOT.jar"
            "solver-lp" -> "lib/klause-lp-jvm-SNAPSHOT.jar"
            "solver-numerical" -> "lib/klause-numerical-jvm-SNAPSHOT.jar"
            "solver-polynomial" -> "lib/klause-polynomial-jvm-SNAPSHOT.jar"
            "solver-portfolio" -> "lib/klause-portfolio-jvm-SNAPSHOT.jar"
            "solver-presolve" -> "lib/klause-presolve-jvm-SNAPSHOT.jar"
            "solver-simplex" -> "lib/klause-simplex-jvm-SNAPSHOT.jar"
            "solver-simplex-exact" -> "lib/klause-simplex-exact-jvm-SNAPSHOT.jar"
            "solver-smt" -> "lib/klause-smt-jvm-SNAPSHOT.jar"
            "solver-orchestrator" -> "lib/klause-solver-jvm-SNAPSHOT.jar"
            "solver-transcendental" -> "lib/klause-transcendental-jvm-SNAPSHOT.jar"
            "solver-cli" -> "lib/klause-cli-jvm-SNAPSHOT.jar"
            "solver-cli-core" -> "lib/klause-cli-core-jvm-SNAPSHOT.jar"
            "solver-cli-minizinc" -> "lib/klause-cli-minizinc-jvm-SNAPSHOT.jar"
            "solver-cli-mip" -> "lib/klause-cli-mip-jvm-SNAPSHOT.jar"
            "solver-cli-sat" -> "lib/klause-cli-sat-jvm-SNAPSHOT.jar"
            "solver-cli-smt" -> "lib/klause-cli-smt-jvm-SNAPSHOT.jar"
            "aot-cache" -> "lib/klause-cli.aot"
            "aot-release" -> "lib/klause-cli.aot.release"
            "library" -> "lib/dependency.jar"
            else -> "bin/klause-cli"
        }
        val after = before.copy(distribution = before.distribution + (key to "other"))

        assertEquals(
            kind.startsWith("solver") || kind == "aot-cache",
            ComparisonProvenance.runtimeFingerprint(before) == ComparisonProvenance.runtimeFingerprint(after),
        )
        assertNotEquals(before.fingerprint, after.fingerprint)
    }
}

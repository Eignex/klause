package com.eignex.klause.bench.catalog

import kotlinx.serialization.json.Json
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class ProblemSetsTest {
    @ParameterizedTest
    @ValueSource(strings = ["bench.json", "bench-mps.json"])
    fun `declared private workspaces should retain every frozen set`(manifest: String, @TempDir workspace: File) {
        val inputs = Json.parseToJsonElement(File("lab/$manifest").readText()).jsonObject
            .getValue("workspaceInputs").jsonArray.map { it.jsonPrimitive.content.trimEnd('/') }
        val source = File("sets")
        val expected = ProblemSets.names(source).associateWith { ProblemSets.load(listOf(it), source) }
        for (file in source.listFiles().orEmpty()) {
            val relative = "klause-bench/sets/${file.name}"
            if (inputs.any { relative == it || relative.startsWith("$it/") }) {
                val target = workspace.resolve(relative)
                target.parentFile.mkdirs()
                file.copyTo(target)
            }
        }

        val sets = workspace.resolve("klause-bench/sets")
        assertTrue(expected.getValue("reference-v3").isNotEmpty())
        assertTrue(expected.getValue("reference-v2").isNotEmpty())
        assertTrue(expected.getValue("sweep-v9").isNotEmpty())
        assertTrue(expected.getValue("sweep-v8").isNotEmpty())
        assertTrue(expected.getValue("sweep-v3").isNotEmpty())
        assertTrue(expected.getValue("sweep-v2").isNotEmpty())
        assertEquals(expected.keys.toList(), ProblemSets.names(sets))
        assertEquals(expected, expected.keys.associateWith { ProblemSets.load(listOf(it), sets) })
    }

    @Test
    fun `a set should read its problems and includes in order each once`(@TempDir root: File) {
        root.resolve("a.txt").writeText("# a\nhakank/x/x\nsatlib/uf20-01  # one\n")
        root.resolve("b.txt").writeText("@a\nhakank/x/x\nmiplib2017/air04\n")

        assertEquals(
            listOf(SetEntry("hakank", "x/x"), SetEntry("satlib", "uf20-01"), SetEntry("miplib2017", "air04")),
            ProblemSets.load(listOf("b"), root),
        )
        assertEquals(listOf("a", "b"), ProblemSets.names(root))
    }

    @Test
    fun `a set that includes itself should be refused`(@TempDir root: File) {
        root.resolve("a.txt").writeText("@b\n")
        root.resolve("b.txt").writeText("@a\n")

        assertFailsWith<IllegalArgumentException> { ProblemSets.load(listOf("a"), root) }
    }

    @Test
    fun `every committed set should load without retired Mittelmann suites`() {
        val root = File("sets")
        val knownSuites = Catalog.suiteIds.toSet()
        val mpAndCohortSets = setOf(
            "sweep", "sweep-v2", "sweep-v3", "sweep-v8", "sweep-v9", "reference-v2", "reference-v3",
            "lp", "mp-mip", "qp", "miqp", "minlp", "nlp", "mp-nonlinear",
            "netlib-lp", "netlib-infeas", "kennington-lp", "meszaros-problematic",
            "orlib-bqp", "orlib-pmedcap", "orlib-stein", "satcomp-medium-v1",
        )
        for (name in ProblemSets.names(root)) {
            val entries = ProblemSets.load(listOf(name), root)
            assertTrue(entries.isNotEmpty(), "set '$name' is empty")
            assertTrue(entries.none { it.suite.startsWith("mittelmann-") }, "set '$name' still references Mittelmann")
            if (name in mpAndCohortSets) {
                val unknown = entries.map { it.suite }.filter { it !in knownSuites }.distinct()
                assertTrue(unknown.isEmpty(), "set '$name' references unknown suites: $unknown")
            }
        }
    }

    @ParameterizedTest
    @ValueSource(strings = ["sweep-v2", "sweep-v3"])
    fun `sweep balances SMT with CSP and COP while retaining every ground logic`(name: String) {
        val sweep = ProblemSets.load(listOf(name), File("sets"))
        val ground = ProblemSets.load(listOf("smt-ground-v2"), File("sets"))
        val smt = sweep.filter { it.suite.startsWith("smtlib-") }
        val cp = sweep.filter { it.suite in setOf("hakank", "mzn-bench", "xcsp3-cop", "xcsp3-csp") }

        assertEquals(cp.size, smt.size)
        assertTrue(smt.map { it.suite }.containsAll(ground.map { it.suite }))
        val datatypeCases = ProblemSets.load(listOf("smt-ground-v1"), File("sets")) - ground.toSet()
        assertTrue(datatypeCases.none { it in sweep })
    }

    @Test
    fun `sweep v2 changes only the ground SMT sample`() {
        val root = File("sets")
        val before = ProblemSets.load(listOf("sweep"), root).toSet()
        val after = ProblemSets.load(listOf("sweep-v2"), root).toSet()
        val groundBefore = ProblemSets.load(listOf("smt-ground-sweep-v1"), root).toSet()
        val groundAfter = ProblemSets.load(listOf("smt-ground-sweep-v2"), root).toSet()

        assertEquals(groundBefore - groundAfter, before - after)
        assertEquals(groundAfter - groundBefore, after - before)
    }

    @Test
    fun `sweep v8 and reference v2 replace retired Mittelmann LPs with pure LP suites`() {
        val v8 = ProblemSets.load(listOf("sweep-v8"), File("sets"))
        val r2 = ProblemSets.load(listOf("reference-v2"), File("sets"))
        val cpSuites = setOf("mzn-bench", "hakank", "xcsp3-cop", "xcsp3-csp")
        val mpSuites = setOf(
            "miplib2017", "miplib2010", "miplib2003", "miplib3", "orlib",
            "minlplib", "qplib", "maros-meszaros",
            "netlib-lp", "netlib-infeas", "kennington-lp",
            "meszaros-problematic", "meszaros-misc", "meszaros-stochlp",
        )
        val pbSuites = setOf("pb-comp", "pb-comp-wbo", "pb-comp-2025", "pb07-opb")
        val satSuites = setOf("satcomp-compact-v1", "satcomp-xor-v1", "satlib")
        val maxsatSuites = setOf("maxsat-unweighted", "maxsat-weighted")

        assertEquals(180, v8.size)
        assertEquals(500, r2.size)
        assertTrue(r2.toSet().containsAll(v8))
        assertTrue(v8.none { it.suite.startsWith("mittelmann-") })
        assertTrue(r2.none { it.suite.startsWith("mittelmann-") })
        assertEquals(54, v8.count { it.suite in cpSuites })
        assertEquals(54, v8.count { it.suite.startsWith("smtlib-") })
        assertEquals(36, v8.count { it.suite in mpSuites })
        assertEquals(15, v8.count { it.suite in pbSuites })
        assertEquals(12, v8.count { it.suite in satSuites })
        assertEquals(9, v8.count { it.suite in maxsatSuites })
        assertEquals(150, r2.count { it.suite in cpSuites })
        assertEquals(150, r2.count { it.suite.startsWith("smtlib-") })
        assertEquals(100, r2.count { it.suite in mpSuites })
        assertEquals(40, r2.count { it.suite in pbSuites })
        assertEquals(34, r2.count { it.suite in satSuites })
        assertEquals(26, r2.count { it.suite in maxsatSuites })
    }

    @Test
    fun `sweep v9 and reference v3 balance equal CP SMT MP pillars with PB ahead of SAT and MaxSAT`() {
        val v9 = ProblemSets.load(listOf("sweep-v9"), File("sets"))
        val r3 = ProblemSets.load(listOf("reference-v3"), File("sets"))
        val cpSuites = setOf("mzn-bench", "hakank", "xcsp3-cop", "xcsp3-csp")
        val mpSuites = setOf(
            "miplib2017", "miplib2010", "miplib2003", "miplib3",
            "orlib", "orlib-pmedcap", "orlib-stein", "orlib-bqp",
            "minlplib", "qplib", "maros-meszaros",
            "netlib-lp", "netlib-infeas", "kennington-lp",
            "meszaros-problematic", "meszaros-misc", "meszaros-stochlp",
        )
        val lpSuites = setOf(
            "netlib-lp", "netlib-infeas", "kennington-lp",
            "meszaros-problematic", "meszaros-misc", "meszaros-stochlp",
        )
        val pbSuites = setOf("pb-comp", "pb-comp-wbo", "pb-comp-2025", "pb07-opb")
        val satSuites = setOf("satcomp-compact-v1", "satcomp-xor-v1", "satlib")
        val maxsatSuites = setOf("maxsat-unweighted", "maxsat-weighted")

        assertEquals(180, v9.size)
        assertEquals(500, r3.size)
        assertTrue(r3.toSet().containsAll(v9))
        assertEquals(48, v9.count { it.suite in cpSuites })
        assertEquals(3, v9.count { it.suite == "hakank" })
        assertEquals(48, v9.count { it.suite.startsWith("smtlib-") })
        assertEquals(31, v9.filter { it.suite.startsWith("smtlib-") }.map { it.suite }.toSet().size)
        assertEquals(48, v9.count { it.suite in mpSuites })
        assertEquals(10, v9.count { it.suite in lpSuites })
        assertEquals(6, v9.filter { it.suite in lpSuites }.map { it.suite }.toSet().size)
        assertEquals(16, v9.count { it.suite in pbSuites })
        assertEquals(10, v9.count { it.suite in satSuites })
        assertEquals(10, v9.count { it.suite in maxsatSuites })
        assertEquals(132, r3.count { it.suite in cpSuites })
        assertEquals(6, r3.count { it.suite == "hakank" })
        assertEquals(132, r3.count { it.suite.startsWith("smtlib-") })
        assertEquals(31, r3.filter { it.suite.startsWith("smtlib-") }.map { it.suite }.toSet().size)
        assertEquals(132, r3.count { it.suite in mpSuites })
        assertEquals(28, r3.count { it.suite in lpSuites })
        assertEquals(6, r3.filter { it.suite in lpSuites }.map { it.suite }.toSet().size)
        assertEquals(44, r3.count { it.suite in pbSuites })
        assertEquals(30, r3.count { it.suite in satSuites })
        assertEquals(30, r3.count { it.suite in maxsatSuites })
    }
}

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
        assertTrue(expected.getValue("reference-v2").isNotEmpty())
        assertTrue(expected.getValue("reference-v1").isNotEmpty())
        assertTrue(expected.getValue("sweep-v8").isNotEmpty())
        assertTrue(expected.getValue("sweep-v7").isNotEmpty())
        assertTrue(expected.getValue("sweep-v5").isNotEmpty())
        assertTrue(expected.getValue("sweep-v4").isNotEmpty())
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
    fun `every committed set should load`() {
        val root = File("sets")
        for (name in ProblemSets.names(root)) {
            val entries = ProblemSets.load(listOf(name), root)
            assertTrue(entries.isNotEmpty(), "set '$name' is empty")
        }
    }

    @ParameterizedTest
    @ValueSource(strings = ["sweep-v2", "sweep-v3", "sweep-v4"])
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
    fun `sweep v4 retains sweep v3 and adds compact Mittelmann optimization cases`() {
        val root = File("sets")
        val v3 = ProblemSets.load(listOf("sweep-v3"), root).toSet()
        val v4 = ProblemSets.load(listOf("sweep-v4"), root).toSet()
        val added = v4 - v3

        assertTrue(v4.containsAll(v3))
        assertEquals(30, added.size)
        assertEquals(
            setOf(
                "mittelmann-lp", "mittelmann-network-lp", "mittelmann-milp-path",
                "maros-meszaros", "qplib", "minlplib",
            ),
            added.map { it.suite }.toSet(),
        )
    }

    @Test
    fun `sweep v5 retains sweep v4 and adds algebraic datatype cases`() {
        val root = File("sets")
        val v4 = ProblemSets.load(listOf("sweep-v4"), root).toSet()
        val v5 = ProblemSets.load(listOf("sweep-v5"), root).toSet()
        val dt = ProblemSets.load(listOf("smt-datatypes-v1"), root).toSet()
        val added = v5 - v4

        assertTrue(v5.containsAll(v4))
        assertEquals(dt, added)
        assertEquals(12, added.size)
        assertEquals(
            setOf(
                "smtlib-qfdt", "smtlib-qfufdt", "smtlib-qfufbvdt",
                "smtlib-qfufdtlia", "smtlib-qfufdtlira", "smtlib-qfufdtnia",
            ),
            added.map { it.suite }.toSet(),
        )
    }

    @Test
    fun `sweep v7 balances competition families and covers all 31 supported QF SMT logics`() {
        val v7 = ProblemSets.load(listOf("sweep-v7"), File("sets"))
        val cpSuites = setOf("mzn-bench", "hakank", "xcsp3-cop", "xcsp3-csp")
        val mpSuites = setOf(
            "miplib2017", "miplib2010", "miplib2003", "miplib3", "orlib",
            "minlplib", "qplib", "maros-meszaros", "mittelmann-lp",
        )
        val pbSuites = setOf("pb-comp", "pb-comp-wbo", "pb-comp-2025", "pb07-opb")
        val satSuites = setOf("satcomp-compact-v1", "satcomp-xor-v1", "satlib")
        val maxsatSuites = setOf("maxsat-unweighted", "maxsat-weighted")

        assertEquals(180, v7.size)
        assertEquals(54, v7.count { it.suite in cpSuites })
        assertEquals(3, v7.count { it.suite == "hakank" })
        assertEquals(54, v7.count { it.suite.startsWith("smtlib-") })
        assertEquals(31, v7.filter { it.suite.startsWith("smtlib-") }.map { it.suite }.toSet().size)
        assertEquals(36, v7.count { it.suite in mpSuites })
        assertEquals(15, v7.count { it.suite in pbSuites })
        assertEquals(12, v7.count { it.suite in satSuites })
        assertEquals(9, v7.count { it.suite in maxsatSuites })
    }

    @Test
    fun `reference v1 extends sweep v7 to 500 balanced cases across all 31 supported QF SMT logics`() {
        val v7 = ProblemSets.load(listOf("sweep-v7"), File("sets"))
        val r1 = ProblemSets.load(listOf("reference-v1"), File("sets"))
        val cpSuites = setOf("mzn-bench", "hakank", "xcsp3-cop", "xcsp3-csp")
        val mpSuites = setOf(
            "miplib2017", "miplib2010", "miplib2003", "miplib3", "orlib",
            "minlplib", "qplib", "maros-meszaros", "mittelmann-lp",
        )
        val pbSuites = setOf("pb-comp", "pb-comp-wbo", "pb-comp-2025", "pb07-opb")
        val satSuites = setOf("satcomp-compact-v1", "satcomp-xor-v1", "satlib")
        val maxsatSuites = setOf("maxsat-unweighted", "maxsat-weighted")

        assertEquals(500, r1.size)
        assertTrue(r1.toSet().containsAll(v7))
        assertEquals(150, r1.count { it.suite in cpSuites })
        assertEquals(6, r1.count { it.suite == "hakank" })
        assertEquals(150, r1.count { it.suite.startsWith("smtlib-") })
        assertEquals(31, r1.filter { it.suite.startsWith("smtlib-") }.map { it.suite }.toSet().size)
        assertEquals(100, r1.count { it.suite in mpSuites })
        assertEquals(40, r1.count { it.suite in pbSuites })
        assertEquals(34, r1.count { it.suite in satSuites })
        assertEquals(26, r1.count { it.suite in maxsatSuites })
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
}

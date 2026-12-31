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
}

package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.ProblemSets
import com.eignex.klause.bench.target.BenchCli
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchProtocol
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.ValueSource
import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class LabSelectionsTest {
    @ParameterizedTest
    @ValueSource(strings = ["reference", "reference-cvc5"])
    fun `reference recipes include every ground SMT sweep suite`(name: String) {
        val recipe = BenchProtocol.json.parseToJsonElement(Files.readString(Path.of("lab/recipes/$name.json")))
            .jsonObject.getValue("bench").jsonObject
        val parameters = recipe.getValue("request").jsonObject.getValue("parameters").jsonObject
        val selections = BenchProtocol.json.parseToJsonElement(parameters.getValue("selections").jsonPrimitive.content)
            .jsonArray.map { it.jsonObject.getValue("suite").jsonPrimitive.content }.toSet()
        val filters = recipe.getValue("referenceFilters").jsonObject
        val suites = ProblemSets.load(listOf("smt-ground-v1")).map { it.suite }.toSet()

        assertTrue(selections.containsAll(suites))
        assertTrue(filters.keys.containsAll(suites))
    }

    @ParameterizedTest
    @CsvSource(
        "smtcomp-qf-linearintarith,smtlib-qfidl smtlib-qflia smtlib-qflira",
        "smtcomp-qf-linearrealarith,smtlib-qflra smtlib-qfrdl",
        "smtcomp-qf-nonlinearintarith,smtlib-qfnia smtlib-qfnira",
        "smtcomp-qf-nonlinearrealarith,smtlib-qfnra",
        "smtcomp-qf-equality-lineararith," +
            "smtlib-qfalia smtlib-qfauflia smtlib-qfufdtlia smtlib-qfufdtlira " +
            "smtlib-qfufidl smtlib-qfuflia smtlib-qfuflira smtlib-qfuflra",
        "smtcomp-qf-datatypes,smtlib-qfdt smtlib-qfufdt",
    )
    fun `smtcomp division baseline recipe covers target division with validation and auto placement`(
        name: String,
        expectedSuites: String,
    ) {
        val knownSuites = Catalog.dynamicSuites.map { it.id }.toSet()
        val suites = expectedSuites.split(' ').toSet()
        val path = Path.of("lab/recipes/$name.json")
        val recipe = BenchProtocol.json.parseToJsonElement(Files.readString(path)).jsonObject
        val bench = recipe.getValue("bench").jsonObject
        val parameters = bench.getValue("request").jsonObject.getValue("parameters").jsonObject
        val rawSelections = parameters.getValue("selections").jsonPrimitive.content
        val selections = BenchProtocol.json.parseToJsonElement(rawSelections).jsonArray.map { it.jsonObject }

        assertEquals(name, recipe.getValue("name").jsonPrimitive.content)
        assertEquals(null, recipe["tags"], name)
        assertEquals(null, recipe["confirm"], name)
        assertTrue(bench.getValue("sourceValidation").jsonPrimitive.content.toBooleanStrict(), name)
        assertTrue(knownSuites.containsAll(suites), name)
        assertEquals(suites, selections.map { it.getValue("suite").jsonPrimitive.content }.toSet(), name)
        assertTrue(
            selections.all { it.getValue("per-family").jsonPrimitive.content == "1000000" },
            name,
        )
        assertEquals("1", parameters.getValue("cpus").jsonPrimitive.content, name)
        assertEquals("10000", parameters.getValue("timeout-ms").jsonPrimitive.content, name)
        assertEquals("1", parameters.getValue("solver-seeds").jsonPrimitive.content, name)
        assertEquals("1", parameters.getValue("repeats").jsonPrimitive.content, name)
    }

    @Test
    fun `input only planner has no solver platform requirements and cannot execute`(@TempDir output: Path) {
        val settings = LabSettings(mapOf("input-only" to "true"))
        assertEquals(emptySet(), settings.resources().requiredTags)
        val case = BenchCase("input", settings.caseParameters("default", 1), settings.resources())
        assertFailsWith<IllegalStateException> { ReferenceLabSuite.run(case, BenchContext(output)) }
        assertFailsWith<IllegalArgumentException> { KlauseLabSuite.run(case, BenchContext(output)) }
    }

    @ParameterizedTest
    @ValueSource(strings = ["[]", "[{}]", "[{\"out\":\"escape\"}]", "not-json"])
    fun `empty malformed and nonselector groups fail validation`(encoded: String) {
        assertFailsWith<IllegalArgumentException> { LabSettings(mapOf("selections" to encoded)) }
    }

    @Test
    fun `committed recipes use the repository manifest and supported request controls`() {
        Files.list(Path.of("lab/recipes")).use { files ->
            val recipes = files.filter { it.toString().endsWith(".json") }.toList()
            assertTrue(recipes.isNotEmpty())
            for (file in recipes) {
                val recipe = BenchProtocol.json.parseToJsonElement(Files.readString(file)).jsonObject
                val bench = recipe.getValue("bench").jsonObject
                val parameters = bench.getValue("request").jsonObject.getValue("parameters").jsonObject
                    .mapValues { it.value.jsonPrimitive.content }

                assertEquals("Eignex/klause", recipe.getValue("repository").jsonPrimitive.content)
                val name = recipe.getValue("name").jsonPrimitive.content
                val sweep = name.startsWith("status-sweep")
                if (sweep) {
                    assertEquals("1", recipe.getValue("parallel").jsonPrimitive.content)
                    assertEquals(null, recipe["tags"], "the sweep runs wherever the lab places it")
                    assertEquals("sdk-v9", parameters["comparison-series"])
                    assertEquals(listOf(mapOf("set" to "sweep-v9")), LabSettings(parameters).selections)
                    assertEquals("1", parameters["compiler-seed"])
                    assertEquals("1", parameters["cpus"])
                } else if (name == "klause-regression-full") {
                    assertEquals(null, recipe["tags"], "full regression fans out to cloud auto placement")
                    assertTrue(bench.getValue("sourceValidation").jsonPrimitive.content.toBooleanStrict())
                } else if (name.startsWith("klause-regression")) {
                    assertEquals("[\"local\"]", recipe.getValue("tags").toString())
                }
                val reference = recipe["base"]?.jsonObject?.get("backend")?.jsonPrimitive?.content == "reference"
                val manifest = if (reference) "reference" else "bench"
                assertEquals("klause-bench/lab/$manifest.json", bench.getValue("manifest").jsonPrimitive.content)
                val shards = recipe["shards"]?.jsonArray
                if (shards != null) {
                    assertTrue(shards.isNotEmpty())
                    val labels = HashSet<String>()
                    for (entry in shards) {
                        val shardObj = entry.jsonObject
                        assertTrue(labels.add(shardObj.getValue("label").jsonPrimitive.content))
                        val overrides = shardObj.getValue("parameters").jsonObject
                            .mapValues { it.value.jsonPrimitive.content }
                        LabSettings(parameters + overrides)
                    }
                } else {
                    LabSettings(parameters)
                }
            }
        }
    }

    @Test
    fun `full regression recipe covers every indexed corpus suite with complete disjoint shards`() {
        val recipe = BenchProtocol.json.parseToJsonElement(
            Files.readString(Path.of("lab/recipes/klause-regression-full.json")),
        ).jsonObject
        val shards = recipe.getValue("shards").jsonArray
        val knownSuites = Catalog.dynamicSuites.map { it.id }.toSet()
        val shardSpecsBySuite = LinkedHashMap<String, MutableList<Pair<Int, Int>?>>()
        for (entry in shards) {
            val raw = entry.jsonObject.getValue("parameters").jsonObject.getValue("selections").jsonPrimitive.content
            for (sel in BenchProtocol.json.parseToJsonElement(raw).jsonArray) {
                val obj = sel.jsonObject
                val suite = obj.getValue("suite").jsonPrimitive.content
                assertTrue(suite in knownSuites, "unknown suite: $suite")
                assertEquals("1000000", obj.getValue("per-family").jsonPrimitive.content, suite)
                val shard = obj["shard"]?.jsonPrimitive?.content?.let(LabSettings::parseShard)
                shardSpecsBySuite.getOrPut(suite) { ArrayList() }.add(shard)
            }
        }
        // Every suite is either selected once unsharded, or partitioned cleanly across 1..N of N.
        for ((suite, slices) in shardSpecsBySuite) {
            if (slices.size == 1 && slices.single() == null) continue
            val parsed = slices.map { requireNotNull(it) { "suite $suite mixes sharded and unsharded entries" } }
            val counts = parsed.map { it.second }.distinct()
            assertEquals(1, counts.size, "suite $suite has mismatched shard counts: $counts")
            assertEquals((1..counts.single()).toList(), parsed.map { it.first }.sorted(), "suite $suite shards")
        }
        val expectedNonDerived = knownSuites - setOf(
            "mzn-bench-compatible-v1",
            "miplib2017-csp",
            "miplib2017-lp",
            "dimacs-classic",
            "maxsat-maxcut",
            "maxsat-haplotyping",
        )
        assertEquals(expectedNonDerived, shardSpecsBySuite.keys)
    }

    @Test
    fun `shard selector partitions a suite into pairwise disjoint complete slices`() {
        val full = BenchCli.selectProblems(mapOf("suite" to "dimacs-core"))
            .map { it.suite to it.ref.name }
        assertTrue(full.size >= 4)
        val slices = (1..3).map { k ->
            BenchCli.selectProblems(mapOf("suite" to "dimacs-core", "shard" to "$k/3"))
                .map { it.suite to it.ref.name }
        }
        assertEquals(full.size, slices.sumOf { it.size })
        assertEquals(full.toSet(), slices.flatten().toSet())
        assertFailsWith<IllegalArgumentException> { LabSettings.parseShard("0/3") }
        assertFailsWith<IllegalArgumentException> { LabSettings.parseShard("4/3") }
        assertFailsWith<IllegalArgumentException> { LabSettings.parseShard("1/1") }
    }
}

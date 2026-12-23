package com.eignex.klause.bench.catalog

import com.eignex.klause.bench.source.CommittedCorpusIndexes
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SuitesTest {
    companion object {
        private lateinit var byId: Map<String, DynamicSuite>

        @BeforeAll
        @JvmStatic
        fun initializeCatalog() {
            byId = Catalog.dynamicSuites.associateBy { it.id }
        }
    }

    private val largeCorpusSuites = listOf(
        "mzn-bench",
        "libminizinc-tests",
        "hakank",
        "smtlib-qflia",
        "smtlib-qflra",
        "smtlib-qfnra",
        "smtlib-qflira",
        "smtlib-qfidl",
        "smtlib-qfrdl",
        "miplib2017",
        "pb-comp",
        "pb-comp-wbo",
        "pb-comp-2025",
        "maxsat-unweighted",
        "maxsat-weighted",
        "minlplib",
    )

    @Test
    fun `every large dynamic suite should declare a per-family default`() {
        for (id in largeCorpusSuites) {
            val suite = assertNotNull(byId[id], "no such dynamic suite: $id")
            assertNotNull(
                suite.defaultPerFamily,
                "dynamic suite '$id' is over a large corpus but declares no defaultPerFamily; " +
                    "an uncapped suite ingests every instance into memory and OOMs the bench",
            )
        }
    }

    @Test
    fun `a ground SMT sweep source has committed identities and capped catalog discovery`() {
        val logic = "QF_UFLIA"
        val id = "smtlib-${logic.lowercase().replace("_", "")}"
        val suite = byId.getValue(id)
        val layout = assertNotNull(suite.sourceLayout)
        val index = assertNotNull(CommittedCorpusIndexes.load(layout.collection.id))
        val cases = ProblemSets.load(listOf("smt-ground-v2")).filter { it.suite == id }

        assertEquals(1, suite.defaultPerFamily)
        assertTrue(cases.isNotEmpty(), "no sweep cases for $logic")
        for (case in cases) {
            assertNotNull(index.entry("non-incremental/$logic/${case.problem}.smt2"), case.problem)
        }
    }

    @ParameterizedTest
    @ValueSource(strings = [
        "pb-comp", "pb-comp-wbo", "pb07-opb", "xcsp3-csp", "miplib2017", "mittelmann-lp", "smtlib-qfrdl",
    ])
    fun `a committed index classifies every source of a suite`(id: String) {
        val layout = assertNotNull(byId.getValue(id).sourceLayout)
        val index = assertNotNull(CommittedCorpusIndexes.load(layout.collection.id))

        val sources = layout.layout.discover(index.files.map { it.path })

        assertTrue(sources.isNotEmpty())
        assertEquals(emptyList(), sources.filter { index.entry(layout.member(it.name))?.kind == null })
    }

    @Test
    fun `every committed Mittelmann set resolves offline against committed corpus indexes`() {
        val sets = listOf(
            "mittelmann-lpopt",
            "mittelmann-lpfeas",
            "mittelmann-network-lp",
            "mittelmann-milp",
            "mittelmann-mipfeas",
            "mittelmann-milp-infeas",
            "mittelmann-milp-path",
            "mittelmann-qpbench",
            "mittelmann-qubo",
            "mittelmann-qplib-binary",
            "mittelmann-qplib-nonbinary",
            "mittelmann-qplib-cnconv",
            "mittelmann-qplib-cconvex",
            "mittelmann-qplib-convex",
            "mittelmann-minlp",
            "mittelmann-minlp-convex",
            "mittelmann-minlp-nonconvex",
            "minlplib-nlp",
        )
        for (setName in sets) {
            val entries = ProblemSets.load(listOf(setName))
            assertTrue(entries.isNotEmpty(), "set '$setName' is empty")
            for ((suiteId, members) in entries.groupBy { it.suite }) {
                val suite = assertNotNull(byId[suiteId], "missing suite '$suiteId' for set '$setName'")
                val layout = assertNotNull(suite.sourceLayout, "suite '$suiteId' has no sourceLayout")
                val index = assertNotNull(
                    CommittedCorpusIndexes.load(layout.collection.id),
                    "missing committed index for '${layout.collection.id}'",
                )
                for (member in members) {
                    assertNotNull(
                        index.entry(layout.member(member.problem)),
                        "missing '${layout.member(member.problem)}' in '${layout.collection.id}' for set '$setName'",
                    )
                }
            }
        }
    }

    @Test
    fun `floating point smoke set resolves against smtlib-core and full SMT-LIB 2026 suites are indexed`() {
        val fpEntries = ProblemSets.load(listOf("smt-fp-v1"))
        assertEquals(8, fpEntries.size)
        for (entry in fpEntries) {
            val suite = Catalog.suite(entry.suite)
            assertTrue(suite.problems.any { it.name == entry.problem }, "missing ${entry.suite}/${entry.problem}")
        }
        val allSmt = ExternalCollections.smtlibGround + ExternalCollections.smtlibQuantified
        assertEquals(85, allSmt.size)
        val sampled = setOf("QF_FP", "QF_SLIA", "QF_UFLIRA", "QF_UFNIRA", "AUFLIA")
        for ((logic, collection) in allSmt) {
            val id = "smtlib-${logic.lowercase().replace("_", "")}"
            val suite = assertNotNull(byId[id], "missing suite '$id'")
            assertNotNull(suite.sourceLayout, "suite '$id' has no sourceLayout")
            assertEquals(1, suite.defaultPerFamily)
            assertTrue(
                File("corpus-index/${collection.id}.tsv.gz").isFile,
                "missing committed index file for '${collection.id}'",
            )
            if (logic in sampled) {
                val index = assertNotNull(
                    CommittedCorpusIndexes.load(collection.id),
                    "missing committed index for '${collection.id}'",
                )
                assertTrue(index.files.isNotEmpty(), "empty committed index for '${collection.id}'")
            }
        }
    }

    @Test
    fun `datatype set resolves offline against committed corpus indexes`() {
        val entries = ProblemSets.load(listOf("smt-datatypes-v1"))
        assertEquals(12, entries.size)
        for ((suiteId, members) in entries.groupBy { it.suite }) {
            val suite = assertNotNull(byId[suiteId], "missing suite '$suiteId'")
            val layout = assertNotNull(suite.sourceLayout, "suite '$suiteId' has no sourceLayout")
            val index = assertNotNull(
                CommittedCorpusIndexes.load(layout.collection.id),
                "missing committed index for '${layout.collection.id}'",
            )
            for (member in members) {
                assertNotNull(
                    index.entry(layout.member(member.problem)),
                    "missing '${layout.member(member.problem)}' in '${layout.collection.id}'",
                )
            }
        }
    }
}

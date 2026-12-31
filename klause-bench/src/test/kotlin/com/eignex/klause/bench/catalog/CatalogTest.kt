package com.eignex.klause.bench.catalog

import com.eignex.klause.bench.runner.ResolvedProblem
import com.eignex.klause.bench.source.CorpusFetcher
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CatalogTest {

    @Test
    fun `file backed suite and problem names should identify a single fixture`() {
        val suites = Catalog.suites

        assertTrue(suites.map { it.id }.distinct().size == suites.size)
        for (suite in suites) {
            val names = suite.problems.map { it.name }
            assertTrue(names.distinct().size == names.size, suite.id)
        }
    }

    @Test
    fun `smoke models and data files should exist in the checkout`() {
        val root = CorpusFetcher.workspaceRoot()

        for (ref in Catalog.suites.flatMap { it.problems }) {
            for (source in listOfNotNull(ref.source, ref.data)) {
                val path = assertIs<ProblemSource.Vendored>(source).workspaceRelPath
                assertTrue(root.resolve(path).isFile, path)
            }
        }
    }

    @Test
    fun `xcsp3-core maximization should resolve its sense from the source`() {
        val ref = Catalog.suite("xcsp3-core").problems.single { it.name == "sum-opt-tiny" }
        val resolved = ResolvedProblem(ref)

        assertTrue(resolved.maximize)
    }
}

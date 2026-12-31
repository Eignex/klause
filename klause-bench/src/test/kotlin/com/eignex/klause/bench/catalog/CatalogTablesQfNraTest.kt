package com.eignex.klause.bench.catalog

import kotlin.test.Test
import kotlin.test.assertTrue

class CatalogTablesQfNraTest {
    @Test
    fun `polynomial selections should exclude the explicit extension controls`() {
        val polynomial = ProblemSets.load(listOf("qfnra-core-v1", "qfnra-holdout-v1"))
        val controls = ProblemSets.load(listOf("qfnra-extensions-v1"))

        assertTrue(polynomial.toSet().intersect(controls.toSet()).isEmpty())
        assertTrue(listOf("core", "holdout").flatMap { Catalog.suite("smtlib-qfnra-$it-v1").problems }
            .all { "polynomial-real" in it.tags })
        assertTrue(Catalog.suite("smtlib-qfnra-extensions-v1").problems.all { it.expected == Expected.Unknown })
    }
}

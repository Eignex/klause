package com.eignex.klause.bench.target

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.corpus
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class BenchSelectionTest {
    private fun problem(suite: String, name: String, family: String? = null, default: Int? = null) = SelectedProblem(
        suite,
        ProblemRef(name, Format.XCSP3, corpus(name), Category.OPTIMIZATION, Expected.Unknown, family = family),
        default,
    )

    private fun names(selected: List<SelectedProblem>) = selected.map { it.ref.name }

    @Test
    fun `a per-family cap should count the provider family rather than the name prefix`() {
        val candidates = listOf(
            problem("xcsp3-cop", "Rack-1", family = "Rack"),
            problem("xcsp3-cop", "Rack-2", family = "Rack"),
            problem("xcsp3-cop", "Mario-1", family = "Mario"),
        )

        val selected = BenchSelection.select(candidates, perFamily = 1, seed = null)

        assertEquals(listOf("Rack-1", "Mario-1"), names(selected))
    }

    @Test
    fun `a suite default should cap its families only when no per-family cap is given`() {
        val candidates = listOf(problem("hakank", "a/1", default = 1), problem("hakank", "a/2", default = 1))

        assertEquals(
            listOf(listOf("a/1"), listOf("a/1", "a/2")),
            listOf(null, 2).map { names(BenchSelection.select(candidates, perFamily = it, seed = null)) },
        )
    }

    @Test
    fun `families of the same name in two suites should be capped apart`() {
        val candidates = listOf(problem("one", "a/1"), problem("one", "a/2"), problem("two", "a/1"))

        val selected = BenchSelection.select(candidates, perFamily = 1, seed = null)

        assertEquals(listOf("one", "two"), selected.map { it.suite })
    }

    @Test
    fun `a filter should fill the cap and read no instance past it`() {
        val candidates = listOf(
            problem("s", "f/csp"),
            problem("s", "f/cop1"),
            problem("s", "f/cop2"),
            problem("s", "f/cop3"),
        )
        val read = mutableListOf<String>()

        val selected = BenchSelection.select(candidates, perFamily = 2, seed = null) {
            read += it.name
            "cop" in it.name
        }

        assertEquals(
            listOf(listOf("f/cop1", "f/cop2"), listOf("f/csp", "f/cop1", "f/cop2")),
            listOf(names(selected), read),
        )
    }

    @Test
    fun `seeded selection should fill caps deterministically`() {
        val candidates = (1..8).map { problem("s", "f/$it") }
        val selections = List(2) { _ ->
            BenchSelection.select(candidates, perFamily = 3, seed = 7, accept = { candidate ->
                candidate.name.substringAfter('/').toInt() % 2 == 0
            })
        }

        assertEquals(names(selections[0]), names(selections[1]))
        assertEquals(3, selections[0].size)
        assertEquals(true, selections[0].all { it.ref.name.substringAfter('/').toInt() % 2 == 0 })
    }

    @Test
    fun `format balancing alternates formats and then families up to the overall cap`() {
        val mzn = problem("two", "z/1")
        val candidates = listOf(
            problem("one", "a/1"), problem("one", "a/2"), problem("one", "b/1"),
            mzn.copy(ref = mzn.ref.copy(format = Format.MINIZINC)),
        )

        val selected = BenchSelection.select(candidates, null, null, maxInstances = 3, balanceFormats = true)

        assertEquals(listOf("a/1", "z/1", "b/1"), names(selected))
    }

    @Test
    fun `overall cap stops admission within a family round without checking later families`() {
        val candidates = listOf(
            problem("s", "a/1"), problem("s", "a/2"), problem("s", "a/3"),
            problem("s", "b/1"), problem("s", "b/2"), problem("s", "b/3"),
            problem("s", "c/1"), problem("s", "c/2"),
        )
        val reached = mutableListOf<String>()

        val selected = BenchSelection.select(candidates, perFamily = 3, seed = null, maxInstances = 4, accept = {
            reached += it.name
            true
        })

        assertEquals(listOf("a/1", "b/1", "c/1", "a/2"), names(selected))
        assertEquals(names(selected), reached)
    }

    @Test
    fun `rejected members and empty families do not consume slots`() {
        val candidates = listOf(
            problem("s", "empty/no"), problem("s", "a/no"), problem("s", "a/broken"),
            problem("s", "a/valid"), problem("s", "a/unused"), problem("s", "b/valid"),
        )
        val read = mutableListOf<String>()

        val selected = BenchSelection.select(candidates, perFamily = 1, seed = null, maxInstances = 2, accept = {
            read += it.name
            !it.name.endsWith("/no") && it.name != "a/broken"
        })

        assertEquals(listOf("a/valid", "b/valid"), names(selected))
        assertEquals(listOf("empty/no", "a/no", "a/broken", "a/valid", "b/valid"), read)
    }

    @ParameterizedTest
    @CsvSource("1,false", "2,true")
    fun `infrastructure failure propagates exactly when its candidate is reached`(maxInstances: Int, fails: Boolean) {
        val candidates = listOf(problem("s", "a/valid"), problem("s", "a/unavailable"))
        val reached = mutableListOf<String>()
        val select = {
            BenchSelection.select(candidates, perFamily = 3, seed = null, maxInstances = maxInstances, accept = {
                reached += it.name
                check(it.name != "a/unavailable") { "source unavailable" }
                true
            })
        }

        if (fails) {
            assertFailsWith<IllegalStateException> { select() }
            assertEquals(listOf("a/valid", "a/unavailable"), reached)
        } else {
            assertEquals(listOf("a/valid"), names(select()))
            assertEquals(listOf("a/valid"), reached)
        }
    }
}

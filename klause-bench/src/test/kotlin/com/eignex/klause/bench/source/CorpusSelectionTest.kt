package com.eignex.klause.bench.source

import com.eignex.klause.bench.source.CorpusSelection.Discovered
import com.eignex.klause.bench.source.CorpusSelection.Layout
import com.eignex.klause.bench.source.CorpusSelection.Selection
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class CorpusSelectionTest {
    @Test
    fun `named flat selection should match discovery and reject paths outside its layout`() {
        val paths = listOf("set/a/one.smt2", "set/b/two.smt2.zst", "set/unrelated/other.smt2")
        val layout = Layout.Flat("set", "smt2")
        val names = listOf("b/two", "a/one", "missing/three", "a/one")
        val expected = layout.discover(paths).associateBy { it.name }
        assertEquals(
            listOf(expected.getValue("b/two"), expected.getValue("a/one")),
            layout.named(names, paths::contains),
        )
        for (name in listOf("../escape", "/absolute", "a//one", "a/./one", "a\\one", "a/one\n")) {
            assertFailsWith<IllegalArgumentException> { layout.named(listOf(name), paths::contains) }
        }
    }

    @Test
    fun `pickPrimaryMzn should prefer exact then model then non-mznc prefix`() {
        fun f(n: String) = "$n.mzn"
        assertEquals(
            "queens.mzn",
            CorpusSelection.pickPrimaryMzn(
                "queens",
                listOf(f("mznc2009_queens"), f("queens"), f("queens_alt")),
            ),
        )
        assertEquals(
            "rost_model.mzn",
            CorpusSelection.pickPrimaryMzn(
                "rost",
                listOf(f("mznc2009_rost"), f("rost_model")),
            ),
        )
        assertEquals(
            "amaze3.mzn",
            CorpusSelection.pickPrimaryMzn(
                "amaze",
                listOf(f("mznc2012_amaze"), f("amaze3")),
            ),
        )
    }

    @Test
    fun `equal-priority primary models should be independent of directory enumeration`() {
        val candidates = listOf("bacp-9.mzn", "bacp-19.mzn")

        val forward = CorpusSelection.pickPrimaryMzn("bacp", candidates)
        val reversed = CorpusSelection.pickPrimaryMzn("bacp", candidates.reversed())

        assertEquals("bacp-19.mzn", forward)
        assertEquals(forward, reversed)
    }

    @Test
    fun `data-free challenge keys should distinguish the selected model within a family`() {
        val paths = listOf("2011/bacp/bacp-9.mzn")
        val original = Layout.MznChallenge.discover(paths).single()
        val selected = Layout.MznChallenge.discover(paths + "2011/bacp/bacp-19.mzn").single()

        assertEquals("2011/bacp/bacp-9", original.name)
        assertEquals("2011/bacp/bacp-19", selected.name)
        assertEquals("2011/bacp/bacp-19.mzn", selected.mznRelPath)
        assertEquals(original.family, selected.family)
        assertEquals("2011/bacp", selected.family)
    }

    @Test
    fun `selection should apply per-family cap then interleave then overall cap`() {
        val all = (1..4).map { Discovered("famA/$it", "famA/m.mzn", "famA/$it.dzn") } +
            (1..4).map { Discovered("famB/$it", "famB/m.mzn", "famB/$it.dzn") }
        val sel = CorpusSelection.applySelection(all, Selection(perFamily = 2, maxInstances = 3))
        assertEquals(3, sel.size)
        assertEquals(listOf("famA/1", "famB/1", "famA/2"), sel.map { it.name })
    }

    @Test
    fun `seeded sampling should be deterministic`() {
        val all = (1..10).map { Discovered("fam/$it", "fam/m.mzn") }
        val a = CorpusSelection.applySelection(all, Selection(perFamily = 3, sampleSeed = 42))
        val b = CorpusSelection.applySelection(all, Selection(perFamily = 3, sampleSeed = 42))
        assertEquals(a.map { it.name }, b.map { it.name })
        assertEquals(3, a.size)
    }

    @Test
    fun `MznChallenge layout should pair dzn with the primary model across nested dirs`() {
        val paths = listOf(
            "2012/alpha/alpha.mzn",
            "2012/alpha/mznc2009_alpha.mzn",
            "2012/alpha/data/i1.dzn",
            "2012/alpha/data/i2.dzn",
        )
        val found = Layout.MznChallenge.discover(paths).sortedBy { it.name }
        assertEquals(2, found.size)
        assertTrue(found.all { it.mznRelPath == "2012/alpha/alpha.mzn" })
        assertEquals(listOf("2012/alpha/data/i1", "2012/alpha/data/i2"), found.map { it.name })
        assertTrue(found[0].dznRelPath!!.endsWith("i1.dzn"))
    }

    @Test
    fun `MznChallenge layout should pair json data like dzn`() {
        val paths = listOf("2012/accap/accap.mzn", "2012/accap/a4.json", "2012/accap/a5.dzn")
        val found = Layout.MznChallenge.discover(paths).sortedBy { it.name }
        assertEquals(
            listOf("2012/accap/a4" to "2012/accap/a4.json", "2012/accap/a5" to "2012/accap/a5.dzn"),
            found.map { it.name to it.dznRelPath },
        )
    }

    @Test
    fun `MznChallenge layout should discover models inside family subdirectories`() {
        val paths = listOf("2012/alpha/models/alpha.mzn", "2012/alpha/i1.dzn")

        val found = Layout.MznChallenge.discover(paths)

        assertEquals(
            listOf(
                Discovered("2012/alpha/i1", "2012/alpha/models/alpha.mzn", "2012/alpha/i1.dzn", "2012/alpha"),
            ),
            found,
        )
    }

    @Test
    fun `MznChallenge layout should year-prefix families so a repeated name does not collide`() {
        val paths = listOf("2013/black-hole/black-hole.mzn", "2025/black-hole/black-hole.mzn")
        val found = Layout.MznChallenge.discover(paths).sortedBy { it.name }
        assertEquals(listOf("2013/black-hole/black-hole", "2025/black-hole/black-hole"), found.map { it.name })
        assertEquals(listOf("2013/black-hole", "2025/black-hole"), found.map { it.family })
    }

    @Test
    fun `MznChallenge should exclude model-only 2026 families before capping`() {
        val paths = listOf("2026/atp-stage2/stage2_disjunctive_search.mzn", "2020/bnn-planner/model.mzn")

        val found = Layout.MznChallenge.discover(paths)
        val selected = CorpusSelection.applySelection(found, Selection(maxInstances = 1))

        assertEquals(listOf("2020/bnn-planner/model"), selected.map { it.name })
        assertEquals(listOf("2020/bnn-planner/model"), found.map { it.name })
    }

    @Test
    fun `MznChallenge layout should exclude the incompatible 2010 depot placement family`() {
        val paths = listOf(
            "2010/depot_placement/depot_placement.mzn",
            "2010/depot_placement/st70_5.dzn",
            "2010/alpha/alpha.mzn",
            "2010/alpha/i1.dzn",
        )

        val found = Layout.MznChallenge.discover(paths)

        assertEquals(listOf("2010/alpha/i1"), found.map { it.name })
    }

    @Test
    fun `Flat layout should group by familyOf so per-family samples across series`() {
        val paths = listOf(
            "AircraftAssemblyLine-1-178-00-0_c23",
            "AircraftAssemblyLine-2-178-20-0_c23",
            "BinPacking-n1c1w1a_c24",
            "CVRP-A-n32-k5_c22",
        ).map { "COP/$it.xml" }
        val found = Layout.Flat("COP", "xml", familyOf = { it.substringBefore('-') }).discover(paths)
        assertEquals("AircraftAssemblyLine", found.first { it.name.startsWith("Aircraft") }.family)
        val sampled = CorpusSelection.applySelection(found, Selection(perFamily = 1))
        assertEquals(listOf("AircraftAssemblyLine", "BinPacking", "CVRP"), sampled.map { it.family })
    }

    @Test
    fun `Flat layout resolves a plain copy beside the stored form to the stored form in every listing order`() {
        val paths = listOf("COP/Mkp-1.xml", "COP/Mkp-1.xml.zst", "COP/Other-2.xml.zst")
        val layout = Layout.Flat("COP", "xml")
        val stored = listOf("COP/Mkp-1.xml.zst", "COP/Other-2.xml.zst")

        assertEquals(stored, layout.discover(paths).map { it.mznRelPath })
        assertEquals(stored, layout.discover(paths.reversed()).map { it.mznRelPath })
        assertEquals(listOf("COP/Mkp-1.xml.zst"), layout.named(listOf("Mkp-1"), paths::contains).map { it.mznRelPath })
        assertEquals(
            listOf("COP/Mkp-1.xml.zst"),
            layout.named(listOf("Mkp-1"), paths.reversed()::contains).map { it.mznRelPath },
        )
    }

    @Test
    fun `Flat layout should find a compressed instance and name it without the suffix`() {
        val paths = listOf("PB24/fam/inst.opb.zst")

        val found = Layout.Flat("PB24", "opb").discover(paths)

        assertEquals(listOf("fam/inst"), found.map { it.name })
        assertEquals(listOf("PB24/fam/inst.opb.zst"), found.map { it.mznRelPath })
    }

    private fun items(format: String, count: Int) = (1..count).map { format to "$format$it/x" }
    private val family = { item: Pair<String, String> -> item.second.substringBefore('/') }
    private val byFormat = { item: Pair<String, String> -> item.first as Any }

    @Test
    fun `balance should split the cap evenly across the groups present`() {
        val all = items("mzn", 10) + items("xcsp", 3) + items("sat", 3)
        val out = CorpusSelection.sample(all, Selection(maxInstances = 6), family, balance = byFormat)
        assertEquals(mapOf("mzn" to 2, "xcsp" to 2, "sat" to 2), out.groupingBy { it.first }.eachCount())
    }

    @Test
    fun `balance should water-fill a short group surplus into groups with room`() {
        val all = items("big", 10) + items("small", 1)
        val out = CorpusSelection.sample(all, Selection(maxInstances = 6), family, balance = byFormat)
        // Even share is 3/3, but 'small' can only supply 1, so 'big' absorbs the surplus to 5.
        assertEquals(6, out.size)
        assertEquals(mapOf("big" to 5, "small" to 1), out.groupingBy { it.first }.eachCount())
    }

    @Test
    fun `balance without a cap should keep every group in full`() {
        val all = items("big", 10) + items("small", 1)
        val out = CorpusSelection.sample(all, Selection(), family, balance = byFormat)
        assertEquals(11, out.size)
    }

    @Test
    fun `FlatMzn layout should discover self-contained models with family from the first path component`() {
        val paths = listOf("unit/globals/alldiff.mzn", "unit/int/lin.mzn")
        val found = Layout.FlatMzn("unit").discover(paths).sortedBy { it.name }
        assertEquals(listOf("globals/alldiff", "int/lin"), found.map { it.name })
        assertEquals("globals", found[0].family)
    }
}

package com.eignex.klause.bench.source

import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.mps.Mps
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class OrLibraryTest {
    @Test
    fun `a set covering instance should cover each row at least once`() {
        val (name, mps) = OrLibrary.setCovering("scp0", "2 3\n1 2 3\n2 1 2\n1 3\n").single()

        assertEquals("scp0", name)
        assertTrue(" G r1" in mps && " G r2" in mps && "x2 r1 1" in mps && "x3 r2 1" in mps, mps)
    }

    @Test
    fun `a generalised assignment file should yield one maximised model per problem`() {
        val text = "2\n1 2\n5 6\n1 1\n2\n1 1\n7\n3\n4\n"

        val models = OrLibrary.generalisedAssignment("gap0", text)

        assertEquals(listOf("gap0-1", "gap0-2"), models.map { it.first })
        assertTrue(models.all { "OBJSENSE\n    MAX" in it.second })
    }

    @Test
    fun `a bin packing model should have a tenth spare bins above the best known count`() {
        val text = "1\nu0\n10 20 10\n" + List(20) { "5" }.joinToString(" ")

        val mps = OrLibrary.binPacking("binpack0", text).single().second

        assertEquals(11, Regex("^ {4}y\\d+ obj", RegexOption.MULTILINE).findAll(mps).count())
    }

    @Test
    fun `a converted model should read back as MPS`() {
        val mps = OrLibrary.multidimensionalKnapsack("mknap0", "1\n2 1 0\n3 4\n1 2\n2\n").single().second

        val model = Mps.parse(mps)

        assertEquals(2 to 1, model.variables.size to model.constraints.size)
    }

    @Test
    fun `a binary quadratic instance should emit symmetric quadratic terms readable as LP`() {
        val text = """
            1
            2 2
            1 1 5
            1 2 -3
        """.trimIndent()
        val (name, lp) = OrLibrary.binaryQuadratic("bqp0", text).single()

        val parsed = Lp.parse(lp)

        assertEquals("bqp0-1", name)
        assertTrue(parsed.isQuadratic)
        assertTrue("+ 10 x1 ^ 2" in lp && "- 12 x1 * x2" in lp, lp)
    }

    @Test
    fun `a capacitated p median file should convert to a valid MPS model`() {
        val text = """
            1
            1 10
            2 1 5
            1 0 0 2
            2 3 4 3
        """.trimIndent()

        val (name, mps) = OrLibrary.capacitatedPMedian("pmedcap0", text).single()
        val model = Mps.parse(mps)

        assertEquals("pmedcap0-1", name)
        assertEquals(6, model.variables.size)
        assertEquals(9, model.constraints.size)
    }

    @Test
    fun `a steiner tree instance should convert to a multicommodity flow MPS model`() {
        val text = """
            3 2
            1 2 4
            2 3 5
            2
            1 3
        """.trimIndent()

        val (name, mps) = OrLibrary.steinerTree("stein0", text).single()
        val model = Mps.parse(mps)

        assertEquals("stein0", name)
        assertEquals(6, model.variables.size)
        assertEquals(7, model.constraints.size)
    }
}

package com.eignex.klause.ir

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull

class VarRemapTest {
    @Test
    fun `source remapping should own its caller supplied tables`() {
        val booleans = intArrayOf(2)
        val integers = intArrayOf(3)
        val reals = intArrayOf(4)
        val mapping = VarRemap(booleans, integers, reals)

        booleans[0] = 0
        integers[0] = 0
        reals[0] = 0

        assertEquals(SourceBoolId(2), mapping.bool(SourceBoolId(0)))
        assertEquals(SourceIntId(3), mapping.int(SourceIntId(0)))
        assertEquals(SourceRealId(4), mapping.real(SourceRealId(0)))
    }

    @Test
    fun `absent variables should have no typed target identity`() {
        val mapping = VarRemap(intArrayOf(-1), intArrayOf(-1), intArrayOf(-1))

        assertNull(mapping.bool(SourceBoolId(0)))
        assertNull(mapping.int(SourceIntId(0)))
        assertNull(mapping.real(SourceRealId(0)))
    }

    @Test
    fun `an integer alias matches the equivalent table remap`() {
        val alias = VarRemap.intAlias(boolCount = 2, intCount = 3, source = 1, target = 2)
        val dense = VarRemap(intArrayOf(0, 1), intArrayOf(0, 2, 2))
        val bools = intArrayOf(1, 0)
        val ints = intArrayOf(2, 0, 1, 1)
        val reals = intArrayOf(7, 3)
        val lits = intArrayOf(Lit.make(1, positive = false), Lit.make(0, positive = true))

        assertEquals(dense.boolCount, alias.boolCount)
        assertEquals(dense.intCount, alias.intCount)
        assertEquals(dense.bool(SourceBoolId(1)), alias.bool(SourceBoolId(1)))
        assertEquals(dense.int(SourceIntId(1)), alias.int(SourceIntId(1)))
        assertEquals(dense.real(SourceRealId(7)), alias.real(SourceRealId(7)))
        assertContentEquals(dense.bools(bools), alias.bools(bools))
        assertContentEquals(dense.ints(ints), alias.ints(ints))
        assertContentEquals(dense.reals(reals), alias.reals(reals))
        assertContentEquals(dense.lits(lits), alias.lits(lits))
    }

    @Test
    fun `an integer alias rejects indices outside its finite namespaces`() {
        val alias = VarRemap.intAlias(boolCount = 0, intCount = 2, source = 0, target = 1)

        assertFailsWith<IndexOutOfBoundsException> { alias.bool(0) }
        assertFailsWith<IndexOutOfBoundsException> { alias.int(-1) }
        assertFailsWith<IndexOutOfBoundsException> { alias.int(2) }
    }
}

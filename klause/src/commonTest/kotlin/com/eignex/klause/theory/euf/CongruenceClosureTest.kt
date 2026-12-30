package com.eignex.klause.theory.euf

import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CongruenceClosureTest {
    private fun explainChainWork(length: Int): Long {
        val cc = CongruenceClosure()
        val terms = IntArray(length + 1) { cc.addConstant() }
        for (i in 0 until length) {
            cc.enqueueEquality(terms[i], terms[i + 1], Lit.make(i, true))
        }
        val complete = CongruenceClosure.MergeHandler { _, _ -> CongruenceClosure.MergeResult.Complete }
        assertTrue(cc.propagate(charge = {}, cancelled = { false }, onMerge = complete))
        var work = 0L
        for (i in 0 until length) {
            val expected = intArrayOf(Lit.make(i, false))
            assertContentEquals(expected, assertNotNull(cc.explainEquality(terms[i], terms[i + 1]) { work += it }))
            assertContentEquals(expected, assertNotNull(cc.explainEquality(terms[i + 1], terms[i]) { work += it }))
        }
        return work
    }

    @Test
    fun `explaining adjacent equalities in a chain scales linearly with chain length`() {
        val shortWork = explainChainWork(64)
        val longWork = explainChainWork(256)

        assertTrue(shortWork > 0L)
        assertTrue(longWork <= shortWork * 5L, "Expected linear scaling, got short=$shortWork long=$longWork")
    }

    @Test
    fun `explaining equalities across branches congruence and retract returns minimal literals`() {
        val cc = CongruenceClosure()
        val f = cc.addConstant()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()
        val e = cc.addConstant()
        val fa = cc.addApp(f, a)
        val fd = cc.addApp(f, d)
        val l0 = Lit.make(0, true)
        val l1 = Lit.make(1, true)
        val l2 = Lit.make(2, true)
        val l3 = Lit.make(3, true)
        val l4 = Lit.make(4, true)
        val complete = CongruenceClosure.MergeHandler { _, _ -> CongruenceClosure.MergeResult.Complete }

        cc.enqueueEquality(a, b, l0)
        cc.enqueueEquality(b, c, l1)
        assertTrue(cc.propagate(charge = {}, cancelled = { false }, onMerge = complete))
        cc.setLevel(1)
        cc.enqueueEquality(b, d, l2)
        cc.enqueueEquality(d, e, l3)
        assertTrue(cc.propagate(charge = {}, cancelled = { false }, onMerge = complete))

        assertEquals(setOf(l0 xor 1, l2 xor 1), assertNotNull(cc.explainEquality(a, d)).toSet())
        assertEquals(setOf(l0 xor 1, l2 xor 1), assertNotNull(cc.explainEquality(d, a)).toSet())
        assertEquals(setOf(l0 xor 1, l2 xor 1), assertNotNull(cc.explainEquality(fa, fd)).toSet())
        assertEquals(setOf(l1 xor 1, l2 xor 1, l3 xor 1), assertNotNull(cc.explainEquality(c, e)).toSet())

        cc.retract(0)
        assertNull(cc.explainEquality(a, d))
        assertNull(cc.explainEquality(fa, fd))
        assertEquals(setOf(l0 xor 1, l1 xor 1), assertNotNull(cc.explainEquality(a, c)).toSet())

        cc.setLevel(1)
        cc.enqueueEquality(c, d, l4)
        assertTrue(cc.propagate(charge = {}, cancelled = { false }, onMerge = complete))
        assertEquals(setOf(l0 xor 1, l1 xor 1, l4 xor 1), assertNotNull(cc.explainEquality(fa, fd)).toSet())
    }
}

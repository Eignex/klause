package com.eignex.klause.theory.euf

import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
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

    @Test
    fun `multi hop congruence explanation deduplicates premises and preserves order across frame reuse`() {
        val cc = CongruenceClosure()
        val f = cc.addConstant()
        val g = cc.addConstant()
        val chain = IntArray(8) { cc.addConstant() }
        val lits = IntArray(7) { Lit.make(it, true) }
        for (i in lits.indices) {
            cc.enqueueEquality(chain[i], chain[i + 1], lits[i])
        }
        val g01 = cc.addApp(cc.addApp(g, chain[0]), chain[1])
        val g23 = cc.addApp(cc.addApp(g, chain[2]), chain[3])
        val fg01 = cc.addApp(f, g01)
        val fg23 = cc.addApp(f, g23)
        val f0 = cc.addApp(f, chain[0])
        val f7 = cc.addApp(f, chain[7])
        val complete = CongruenceClosure.MergeHandler { _, _ -> CongruenceClosure.MergeResult.Complete }
        assertTrue(cc.propagate(charge = {}, cancelled = { false }, onMerge = complete))

        val smallBefore = assertNotNull(cc.explainEquality(fg01, fg23))
        assertEquals(setOf(lits[0] xor 1, lits[1] xor 1, lits[2] xor 1), smallBefore.toSet())
        assertEquals(3, smallBefore.size)

        val large = assertNotNull(cc.explainEquality(f0, f7))
        assertEquals(lits.map { it xor 1 }.toSet(), large.toSet())
        assertEquals(lits.size, large.size)

        val smallAfter = assertNotNull(cc.explainEquality(fg01, fg23))
        assertContentEquals(smallBefore, smallAfter)
    }

    @Test
    fun `extra literal appends at end when absent from equality premises`() {
        val cc = CongruenceClosure()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val l0 = Lit.make(0, true)
        val l1 = Lit.make(1, true)
        val extra = Lit.make(99, true)
        val complete = CongruenceClosure.MergeHandler { _, _ -> CongruenceClosure.MergeResult.Complete }
        cc.enqueueEquality(a, b, l0)
        cc.enqueueEquality(b, c, l1)
        assertTrue(cc.propagate(charge = {}, cancelled = { false }, onMerge = complete))
        val base = assertNotNull(cc.explainEquality(a, c))

        val explained = assertNotNull(cc.explainEquality(a, c, extraLiteral = extra))

        assertContentEquals(base + extra, explained)
    }

    @Test
    fun `extra literal is not duplicated when already present in equality premises`() {
        val cc = CongruenceClosure()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val l0 = Lit.make(0, true)
        val l1 = Lit.make(1, true)
        val complete = CongruenceClosure.MergeHandler { _, _ -> CongruenceClosure.MergeResult.Complete }
        cc.enqueueEquality(a, b, l0)
        cc.enqueueEquality(b, c, l1)
        assertTrue(cc.propagate(charge = {}, cancelled = { false }, onMerge = complete))
        val base = assertNotNull(cc.explainEquality(a, c))

        val explained = assertNotNull(cc.explainEquality(a, c, extraLiteral = l1 xor 1))

        assertContentEquals(base, explained)
    }

    @Test
    fun `reflexive equality with extra literal returns only that literal`() {
        val cc = CongruenceClosure()
        val a = cc.addConstant()
        val extra = Lit.make(99, true)

        val explained = assertNotNull(cc.explainEquality(a, a, extraLiteral = extra))

        assertContentEquals(intArrayOf(extra), explained)
    }

    @Test
    fun `nested explanations from work charge preserve outer middle and inner results`() {
        val cc = CongruenceClosure()
        val f = cc.addConstant()
        val g = cc.addConstant()
        val a = IntArray(4) { cc.addConstant() }
        val b = IntArray(4) { cc.addConstant() }
        val c = IntArray(3) { cc.addConstant() }
        val lA = IntArray(3) { Lit.make(it, true) }
        val lB = IntArray(3) { Lit.make(10 + it, true) }
        val lC = IntArray(2) { Lit.make(20 + it, true) }
        for (i in lA.indices) cc.enqueueEquality(a[i], a[i + 1], lA[i])
        for (i in lB.indices) cc.enqueueEquality(b[i], b[i + 1], lB[i])
        for (i in lC.indices) cc.enqueueEquality(c[i], c[i + 1], lC[i])
        val fa0 = cc.addApp(f, cc.addApp(g, a[0]))
        val fa3 = cc.addApp(f, cc.addApp(g, a[3]))
        val fb0 = cc.addApp(f, b[0])
        val fb3 = cc.addApp(f, b[3])
        val fc0 = cc.addApp(g, c[0])
        val fc2 = cc.addApp(g, c[2])
        val complete = CongruenceClosure.MergeHandler { _, _ -> CongruenceClosure.MergeResult.Complete }
        assertTrue(cc.propagate(charge = {}, cancelled = { false }, onMerge = complete))

        val expectedOuter = assertNotNull(cc.explainEquality(fa0, fa3))
        val expectedMiddle = assertNotNull(cc.explainEquality(fb0, fb3))
        val expectedInner = assertNotNull(cc.explainEquality(fc0, fc2))

        var outerCalls = 0
        var middleCalls = 0
        var middleResult: IntArray? = null
        var innerResult: IntArray? = null
        var laterNestedResult: IntArray? = null
        val outerResult = assertNotNull(
            cc.explainEquality(fa0, fa3) {
                outerCalls++
                if (outerCalls == 2) {
                    middleResult = cc.explainEquality(fb0, fb3) {
                        middleCalls++
                        if (middleCalls == 2) {
                            innerResult = cc.explainEquality(fc0, fc2)
                        }
                    }
                } else if (outerCalls == 8) {
                    laterNestedResult = cc.explainEquality(fc0, fc2)
                }
            },
        )

        assertContentEquals(expectedOuter, outerResult)
        assertContentEquals(expectedMiddle, assertNotNull(middleResult))
        assertContentEquals(expectedInner, assertNotNull(innerResult))
        assertContentEquals(expectedInner, assertNotNull(laterNestedResult))
        assertContentEquals(expectedOuter, assertNotNull(cc.explainEquality(fa0, fa3)))
    }

    @Test
    fun `explanation recovers cleanly when a work charge throws mid proof`() {
        val cc = CongruenceClosure()
        val f = cc.addConstant()
        val a = cc.addConstant()
        val b = cc.addConstant()
        val c = cc.addConstant()
        val d = cc.addConstant()
        val l0 = Lit.make(0, true)
        val l1 = Lit.make(1, true)
        val l2 = Lit.make(2, true)
        val complete = CongruenceClosure.MergeHandler { _, _ -> CongruenceClosure.MergeResult.Complete }
        cc.enqueueEquality(a, b, l0)
        cc.enqueueEquality(b, c, l1)
        cc.enqueueEquality(c, d, l2)
        val fa = cc.addApp(f, a)
        val fd = cc.addApp(f, d)
        assertTrue(cc.propagate(charge = {}, cancelled = { false }, onMerge = complete))

        val expected = assertNotNull(cc.explainEquality(a, c))
        var ticks = 0
        assertFailsWith<IllegalStateException> {
            cc.explainEquality(fa, fd) {
                if (++ticks == 3) throw IllegalStateException("stop")
            }
        }

        assertContentEquals(expected, assertNotNull(cc.explainEquality(a, c)))
    }
}

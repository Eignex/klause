package com.eignex.klause.factor.global.internals

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ReginMatcherTest {

    @Test
    fun `augmenting across a long chain of displaced holders should match every variable`() {
        val chainLength = 40_000
        val n = chainLength + 1
        val valuesPerVar = Array(n) { i -> if (i < chainLength) intArrayOf(i, i + 1) else intArrayOf(0) }
        val matchVar = IntArray(n) { -1 }
        val matchVal = IntArray(n) { -1 }
        val scratch = ReginAugmentScratch(n, n)

        for (i in 0 until n) {
            assertTrue(reginTryAugment(i, valuesPerVar, matchVar, matchVal, scratch, scratch.nextStamp()))
        }

        assertEquals(0, matchVar[chainLength])
        assertEquals(chainLength, matchVal[0])
        for (i in 0 until chainLength) {
            assertEquals(i + 1, matchVar[i])
            assertEquals(i, matchVal[i + 1])
        }
    }

    @Test
    fun `a partial seed should reach maximum cardinality even when some variables must stay free`() {
        val rows = arrayOf(intArrayOf(0, 1), intArrayOf(0), intArrayOf(2), intArrayOf(2))
        val matchVar = intArrayOf(0, -1, 2, -1)
        val matchVal = intArrayOf(0, -1, 2)

        val size = reginMaximumMatching(rows.size, rows, matchVar, matchVal, IntArray(rows.size), IntArray(rows.size))

        assertEquals(3, size)
    }

    @Test
    fun `hopcroft karp should complete a long augmenting chain without overflowing the stack`() {
        val chainLength = 40_000
        val n = chainLength + 1
        val valuesPerVar = Array(n) { i -> if (i < chainLength) intArrayOf(i, i + 1) else intArrayOf(0) }
        val matchVar = IntArray(n) { if (it < chainLength) it else -1 }
        val matchVal = IntArray(n) { if (it < chainLength) it else -1 }

        assertTrue(reginHopcroftKarp(n, valuesPerVar, matchVar, matchVal, IntArray(n), IntArray(n)))

        assertEquals(0, matchVar[chainLength])
        assertEquals(chainLength, matchVal[0])
        for (i in 0 until chainLength) {
            assertEquals(i + 1, matchVar[i])
            assertEquals(i, matchVal[i + 1])
        }
    }
}

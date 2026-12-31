package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotSame
import kotlin.test.assertSame
import kotlin.test.assertTrue

class IncrementalBitVectorOpComponentRegistrationTest {
    @Test
    fun `commutative registration deduplicates across operand order without reallocating result bits`() {
        val component = IncrementalBitVectorOpComponent(onBoolAllocated = {})
        component.configure(trueLiteral = 0)
        val lhs = intArrayOf(2, 4, 6, 8)
        val rhs = intArrayOf(10, 12, 14, 16)
        var nextVar = 10
        var allocations = 0
        val allocator = IncrementalBitVectorOpComponent.LiteralAllocator {
            allocations++
            (nextVar++) shl 1
        }

        val first = component.registerOp(LazyBvOpKind.ADD, lhs, rhs, allocateLit = allocator)
        val firstSnapshot = first.copyOf()
        val reversed = component.registerOp(LazyBvOpKind.ADD, rhs, lhs, allocateLit = allocator)

        assertSame(first, reversed)
        assertContentEquals(firstSnapshot, reversed)
        assertEquals(4, allocations)
    }

    @Test
    fun `non-commutative registration preserves operand order`() {
        val component = IncrementalBitVectorOpComponent(onBoolAllocated = {})
        component.configure(trueLiteral = 0)
        val lhs = intArrayOf(2, 4, 6, 8)
        val rhs = intArrayOf(10, 12, 14, 16)
        var nextVar = 10
        val allocator = IncrementalBitVectorOpComponent.LiteralAllocator { (nextVar++) shl 1 }

        val subLr = component.registerOp(LazyBvOpKind.SUB, lhs, rhs, allocateLit = allocator)
        val subRl = component.registerOp(LazyBvOpKind.SUB, rhs, lhs, allocateLit = allocator)

        assertNotSame(subLr, subRl)
    }

    @Test
    fun `ite registration distinguishes condition literals`() {
        val component = IncrementalBitVectorOpComponent(onBoolAllocated = {})
        component.configure(trueLiteral = 0)
        val lhs = intArrayOf(2, 4, 6, 8)
        val rhs = intArrayOf(10, 12, 14, 16)
        var nextVar = 10
        val allocator = IncrementalBitVectorOpComponent.LiteralAllocator { (nextVar++) shl 1 }

        val iteTrue = component.registerOp(LazyBvOpKind.ITE, lhs, rhs, condLit = 2, allocateLit = allocator)
        val iteFalse = component.registerOp(LazyBvOpKind.ITE, lhs, rhs, condLit = 3, allocateLit = allocator)

        assertNotSame(iteTrue, iteFalse)
    }

    @Test
    fun `predicate registration allocates a single result bit`() {
        val component = IncrementalBitVectorOpComponent(onBoolAllocated = {})
        component.configure(trueLiteral = 0)
        val lhs = intArrayOf(2, 4, 6, 8)
        val rhs = intArrayOf(10, 12, 14, 16)
        var nextVar = 10
        var allocations = 0
        val allocator = IncrementalBitVectorOpComponent.LiteralAllocator {
            allocations++
            (nextVar++) shl 1
        }

        val pred = component.registerOp(LazyBvOpKind.ULT, lhs, rhs, allocateLit = allocator)

        assertEquals(1, pred.size)
        assertEquals(1, allocations)
    }

    @Test
    fun `distinct operands with the same hash retain their own result bits`() {
        val component = IncrementalBitVectorOpComponent(onBoolAllocated = {})
        component.configure(trueLiteral = 0)
        var nextVar = 100
        val allocator = IncrementalBitVectorOpComponent.LiteralAllocator { (nextVar++) shl 1 }
        val lhs = intArrayOf(2, 66)
        val collision = intArrayOf(4, 4)
        val rhs = intArrayOf(8, 10)

        val first = component.registerOp(LazyBvOpKind.SUB, lhs, rhs, allocateLit = allocator)
        val second = component.registerOp(LazyBvOpKind.SUB, collision, rhs, allocateLit = allocator)

        assertNotSame(first, second)
        assertSame(first, component.registerOp(LazyBvOpKind.SUB, lhs, rhs, allocateLit = allocator))
    }

    @Test
    fun `deduplication table retains earlier entries across rehashes`() {
        val component = IncrementalBitVectorOpComponent(onBoolAllocated = {})
        component.configure(trueLiteral = 0)
        var nextVar = 100
        var allocations = 0
        val allocator = IncrementalBitVectorOpComponent.LiteralAllocator {
            allocations++
            (nextVar++) shl 1
        }
        val count = 48
        val lhsOperands = Array(count) { i -> intArrayOf((2 + i * 2) shl 1, (3 + i * 2) shl 1) }
        val rhsOperands = Array(count) { i -> intArrayOf((1000 + i * 2) shl 1, (1001 + i * 2) shl 1) }
        val registered = Array(count) { i ->
            component.registerOp(LazyBvOpKind.XOR, lhsOperands[i], rhsOperands[i], allocateLit = allocator)
        }
        val allocationsAfterInsert = allocations

        for (i in 0 until count) {
            val lookup = component.registerOp(LazyBvOpKind.XOR, rhsOperands[i], lhsOperands[i], allocateLit = allocator)
            assertSame(registered[i], lookup)
        }
        assertEquals(allocationsAfterInsert, allocations)
    }

    @Test
    fun `inverted whole-word producer match reuses cached producer word with bit inversion`() {
        val width = 4
        val lhs = IntArray(width) { (1 + it) shl 1 }
        val rhs = IntArray(width) { (1 + width + it) shl 1 }
        val component = IncrementalBitVectorOpComponent(onBoolAllocated = {})
        component.configure(trueLiteral = 0)
        var nextVar = 1 + 2 * width
        val allocator = IncrementalBitVectorOpComponent.LiteralAllocator { (nextVar++) shl 1 }
        val xorResult = component.registerOp(LazyBvOpKind.XOR, lhs, rhs, allocateLit = allocator)
        val invertedXor = IntArray(width) { xorResult[it] xor 1 }
        val sumResult = component.registerOp(LazyBvOpKind.ADD, invertedXor, rhs, allocateLit = allocator)

        val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(64))
        assertIs<ComponentResult.Consistent>(session.initialize())
        // lhs = 0b0101 (5), rhs = 0b0011 (3) -> xor = 0b0110 (6) -> ~xor = 0b1001 (9) -> ~xor + rhs = 0b1100 (12).
        val lhsBits = booleanArrayOf(true, false, true, false)
        val rhsBits = booleanArrayOf(true, true, false, false)
        for (i in 0 until width) {
            assertIs<ComponentResult.Consistent>(
                session.push(SearchDecision.Bool(if (lhsBits[i]) lhs[i] else lhs[i] xor 1)),
            )
            assertIs<ComponentResult.Consistent>(
                session.push(SearchDecision.Bool(if (rhsBits[i]) rhs[i] else rhs[i] xor 1)),
            )
        }
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(sumResult[2])))
        assertIs<ComponentCheck.Feasible>(component.check(session))

        assertTrue(component.wholeProducerHits > 0L)
        val expectedSum = intArrayOf(0, 0, 1, 1)
        for (i in 0 until width) {
            assertEquals(expectedSum[i], component.completedBoolValue(session, sumResult[i] ushr 1))
        }
    }

    @Test
    fun `udiv blasting pairs its urem sibling through the primitive key index`() {
        val width = 4
        val lhs = IntArray(width) { (1 + it) shl 1 }
        val rhs = IntArray(width) { (1 + width + it) shl 1 }
        val component = IncrementalBitVectorOpComponent(onBoolAllocated = {})
        component.configure(trueLiteral = 0)
        var nextVar = 1 + 2 * width
        val allocator = IncrementalBitVectorOpComponent.LiteralAllocator { (nextVar++) shl 1 }
        val quot = component.registerOp(LazyBvOpKind.UDIV, lhs, rhs, allocateLit = allocator)
        val rem = component.registerOp(LazyBvOpKind.UREM, lhs, rhs, allocateLit = allocator)

        val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(nextVar))
        assertIs<ComponentResult.Consistent>(session.initialize())
        // lhs = 7 (0b0111), rhs = 2 (0b0010) -> quot = 3 (0b0011), rem = 1 (0b0001).
        val lhsBits = booleanArrayOf(true, true, true, false)
        val rhsBits = booleanArrayOf(false, true, false, false)
        for (i in 0 until width) {
            assertIs<ComponentResult.Consistent>(
                session.push(SearchDecision.Bool(if (lhsBits[i]) lhs[i] else lhs[i] xor 1)),
            )
            assertIs<ComponentResult.Consistent>(
                session.push(SearchDecision.Bool(if (rhsBits[i]) rhs[i] else rhs[i] xor 1)),
            )
        }
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(quot[0] xor 1)))
        repeat(SmtTuning.LAZY_BV_BLAST_THRESHOLD - 1) {
            assertIs<ComponentCheck.Infeasible>(component.check(session))
        }
        assertIs<ComponentCheck.Infeasible>(component.check(session))

        // After blasting, flush remaining clauses at root so the paired urem sibling enforces rem = 1.
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(component.flushPendingClauses(session))
        for (i in 0 until width) {
            assertIs<ComponentResult.Consistent>(
                session.push(SearchDecision.Bool(if (lhsBits[i]) lhs[i] else lhs[i] xor 1)),
            )
            assertIs<ComponentResult.Consistent>(
                session.push(SearchDecision.Bool(if (rhsBits[i]) rhs[i] else rhs[i] xor 1)),
            )
        }
        assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(rem[0] xor 1)))
    }

    @Test
    fun `blasting a deferred operation notifies the primitive gate listener for every allocated gate`() {
        val width = 4
        val lhs = IntArray(width) { (1 + it) shl 1 }
        val rhs = IntArray(width) { (1 + width + it) shl 1 }
        val notified = IntArrayList()
        val component = IncrementalBitVectorOpComponent(
            onBoolAllocated = { literal -> notified.add(literal) },
        )
        component.configure(trueLiteral = 0)
        var nextVar = 1 + 2 * width
        val allocator = IncrementalBitVectorOpComponent.LiteralAllocator { (nextVar++) shl 1 }
        val result = component.registerOp(LazyBvOpKind.AND, lhs, rhs, allocateLit = allocator)

        val registry = SearchAtomRegistry(nextVar)
        val session = SearchSession(listOf(component), atoms = registry)
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lhs[0])))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(rhs[0])))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(result[0] xor 1)))
        repeat(SmtTuning.LAZY_BV_BLAST_THRESHOLD - 1) {
            assertIs<ComponentCheck.Infeasible>(component.check(session))
        }

        assertIs<ComponentCheck.Infeasible>(component.check(session))
        val allocatedGates = registry.booleanCount - nextVar
        assertTrue(allocatedGates > 0)
        assertEquals(allocatedGates, notified.size)
        for (i in 0 until allocatedGates) {
            assertEquals((nextVar + i) shl 1, notified[i])
        }
    }
}

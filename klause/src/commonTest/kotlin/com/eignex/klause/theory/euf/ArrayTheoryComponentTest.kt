package com.eignex.klause.theory.euf

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ArrayTheoryComponentTest {
    private val cc = CongruenceClosureComponent()
    private val arrays = ArrayTheoryComponent(cc).apply { registerArraySort(ARRAY_SORT, INDEX_SORT, VALUE_SORT) }

    @Test
    fun `read-over-write at same index should refute value mismatch`() {
        val a = cc.addConstant(ARRAY_SORT)
        val i = cc.addConstant(INDEX_SORT)
        val v = cc.addConstant(VALUE_SORT)
        val stored = arrays.addStore(a, i, v)
        val read = arrays.addSelect(stored, i)
        cc.separate(read, v)

        val session = SearchSession(listOf(cc, arrays), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Conflict>(session.initialize())
    }

    @Test
    fun `read-over-write at different indices should refute base mismatch`() {
        val a = cc.addConstant(ARRAY_SORT)
        val i = cc.addConstant(INDEX_SORT)
        val j = cc.addConstant(INDEX_SORT)
        val v = cc.addConstant(VALUE_SORT)
        val stored = arrays.addStore(a, i, v)
        val readStored = arrays.addSelect(stored, j)
        val readBase = arrays.addSelect(a, j)
        cc.separate(i, j)
        cc.separate(readStored, readBase)

        val session = startedSession(0, cc, arrays)
        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `read-over-write mismatch with unconstrained indices should force index equality`() {
        val a = cc.addConstant(ARRAY_SORT)
        val i = cc.addConstant(INDEX_SORT)
        val j = cc.addConstant(INDEX_SORT)
        val v = cc.addConstant(VALUE_SORT)
        val stored = arrays.addStore(a, i, v)
        val readStored = arrays.addSelect(stored, j)
        val readBase = arrays.addSelect(a, j)
        cc.separate(readStored, readBase)

        val session = startedSession(0, cc, arrays)
        assertIs<SearchResult.Satisfied>(session.solve(0))
        val model = cc.snapshotModel()
        assertTrue(model.areEqual(i, j))
        assertFalse(model.areEqual(readStored, readBase))
    }

    @Test
    fun `extensionality should refute redundant store disequality`() {
        val a = cc.addConstant(ARRAY_SORT)
        val i = cc.addConstant(INDEX_SORT)
        val ai = arrays.addSelect(a, i)
        val same = arrays.addStore(a, i, ai)
        cc.separate(same, a)

        val session = startedSession(0, cc, arrays)
        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `extensionality should refute non-explicit array separation under uninterpreted function`() {
        val f = cc.addFunctionSymbol()
        val a = cc.addConstant(ARRAY_SORT)
        val i = cc.addConstant(INDEX_SORT)
        val v = cc.addConstant(VALUE_SORT)
        val ai = arrays.addSelect(a, i)
        val stored = arrays.addStore(a, i, v)
        val fStored = cc.addApplication(f, intArrayOf(stored), VALUE_SORT)
        val fA = cc.addApplication(f, intArrayOf(a), VALUE_SORT)
        assertTrue(cc.addUnconditionalEquality(ai, v))
        cc.separate(fStored, fA)

        val session = startedSession(0, arrays, cc)
        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `nested arrays should compose read-over-write and extensionality across sort levels`() {
        arrays.registerArraySort(INNER_ARRAY_SORT, INDEX_SORT, VALUE_SORT)
        arrays.registerArraySort(OUTER_ARRAY_SORT, INDEX_SORT, INNER_ARRAY_SORT)

        val outer = cc.addConstant(OUTER_ARRAY_SORT)
        val i = cc.addConstant(INDEX_SORT)
        val j = cc.addConstant(INDEX_SORT)
        val inner = arrays.addSelect(outer, i)
        val v = arrays.addSelect(inner, j)
        val innerSame = arrays.addStore(inner, j, v)
        val outerSame = arrays.addStore(outer, i, innerSame)
        cc.separate(outerSame, outer)

        val session = startedSession(0, cc, arrays)
        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `combined arrays EUF and linear integer arithmetic should coordinate via equality sharing`() {
        IncrementalLiraComponent().use { lira ->
            val sharer = EqualitySharingComponent(cc, lira)
            val arrays = ArrayTheoryComponent(
                cc = cc,
                equalityLiteralProvider = { ctx, a, b -> sharer.equalityLiteral(ctx, a, b) },
                onNewTerm = { term, sort ->
                    if (sort == INT_SORT) {
                        val v = lira.addIntVariable()
                        sharer.shareIntTerm(term, v)
                    }
                },
            )
            arrays.registerArraySort(ARRAY_SORT, INT_SORT, INT_SORT)

            val a = cc.addConstant(ARRAY_SORT)
            val i = cc.addConstant(INT_SORT)
            val j = cc.addConstant(INT_SORT)
            val v = cc.addConstant(INT_SORT)
            val vi = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(1))
            val vj = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(1))
            val vv = lira.addIntVariable(lower = bigIntOf(10), upper = bigIntOf(10))
            sharer.shareIntTerm(i, vi)
            sharer.shareIntTerm(j, vj)
            sharer.shareIntTerm(v, vv)

            // j = i + 1 (so i = 0, j = 1, hence i != j), select(a, j) = 3, select(store(a, i, 10), j) <= 5.
            assertTrue(
                lira.addRow(
                    listOf(
                        SourceBoundTerm(SearchIntValue(vj), BigFraction.ONE),
                        SourceBoundTerm(SearchIntValue(vi), BigFraction.MINUS_ONE),
                    ),
                    LinearOp.EQ,
                    BigFraction.ONE,
                ),
            )
            val stored = arrays.addStore(a, i, v)
            val readStoredJ = arrays.addSelect(stored, j)
            val readBaseJ = arrays.addSelect(a, j)
            val vBaseJ = lira.addIntVariable(lower = bigIntOf(3), upper = bigIntOf(3))
            val vStoredJ = lira.addIntVariable(upper = bigIntOf(5))
            // Share select terms if not already shared via onNewTerm: bind via equality.
            val readBaseLit = assertNotNull(cc.addConstant(INT_SORT))
            sharer.shareIntTerm(readBaseLit, vBaseJ)
            assertTrue(cc.addUnconditionalEquality(readBaseJ, readBaseLit))
            val readStoredLit = assertNotNull(cc.addConstant(INT_SORT))
            sharer.shareIntTerm(readStoredLit, vStoredJ)
            assertTrue(cc.addUnconditionalEquality(readStoredJ, readStoredLit))

            val session = startedSession(0, cc, lira, sharer, arrays)
            val sat = assertIs<SearchResult.Satisfied>(session.solve(0))
            assertEquals(bigIntOf(0), sat.model.valueOf(SearchExactIntValue(SourceIntId(vi))))
            assertEquals(bigIntOf(1), sat.model.valueOf(SearchExactIntValue(SourceIntId(vj))))
            assertEquals(bigIntOf(3), sat.model.valueOf(SearchExactIntValue(SourceIntId(vStoredJ))))
            assertNotEquals(
                sat.model.valueOf(SearchExactIntValue(SourceIntId(vi))),
                sat.model.valueOf(SearchExactIntValue(SourceIntId(vj))),
            )
        }
    }

    @Test
    fun `extensionality read separation should charge work and respect cancellation`() {
        val a = cc.addConstant(ARRAY_SORT)
        val b = cc.addConstant(ARRAY_SORT)
        cc.separate(a, b)
        repeat(500) {
            arrays.addSelect(a, cc.addConstant(INDEX_SORT))
            arrays.addSelect(b, cc.addConstant(INDEX_SORT))
        }

        var work = 0L
        val tight = ExecutionControl(Cancellation { work >= 2_500L }, WorkMeter { work += it })
        val interrupted = SearchSession(listOf(cc, arrays), cancellation = tight, atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(interrupted.initialize())
        assertIs<SearchResult.Indeterminate>(interrupted.solve(0))

        work = 0L
        val generous = ExecutionControl(Cancellation { work >= 20_000L }, WorkMeter { work += it })
        val completed = SearchSession(listOf(cc, arrays), cancellation = generous, atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(completed.initialize())
        assertIs<SearchResult.Satisfied>(completed.solve(0))
    }

    @Test
    fun `extensionality should detect existing separating read across many disjoint reads`() {
        val a = cc.addConstant(ARRAY_SORT)
        val b = cc.addConstant(ARRAY_SORT)
        cc.separate(a, b)
        val shared = cc.addConstant(INDEX_SORT)
        val readA = arrays.addSelect(a, shared)
        val readB = arrays.addSelect(b, shared)
        cc.separate(readA, readB)
        repeat(200) {
            arrays.addSelect(a, cc.addConstant(INDEX_SORT))
            arrays.addSelect(b, cc.addConstant(INDEX_SORT))
        }
        val readsBefore = arrays.selectsSnapshot().size

        val session = startedSession(0, cc, arrays)
        assertIs<SearchResult.Satisfied>(session.solve(0))
        assertEquals(readsBefore, arrays.selectsSnapshot().size)
    }

    @Test
    fun `unshared non-disequal arrays should not allocate extensionality witnesses`() {
        repeat(20) {
            val arr = cc.addConstant(ARRAY_SORT)
            arrays.addSelect(arr, cc.addConstant(INDEX_SORT))
        }
        val readsBefore = arrays.selectsSnapshot().size
        val termsBefore = cc.termCount

        val session = startedSession(0, cc, arrays)
        assertIs<SearchResult.Satisfied>(session.solve(0))
        assertEquals(readsBefore, arrays.selectsSnapshot().size)
        assertEquals(termsBefore, cc.termCount)
    }

    @Test
    fun `unshared non-disequal store chain should not allocate extensionality index witnesses`() {
        val localCc = CongruenceClosureComponent()
        var newIndexTerms = 0
        val trackedArrays = ArrayTheoryComponent(
            cc = localCc,
            onNewTerm = { _, sort -> if (sort == INDEX_SORT) newIndexTerms++ },
        ).apply { registerArraySort(ARRAY_SORT, INDEX_SORT, VALUE_SORT) }
        var current = localCc.addConstant(ARRAY_SORT)
        repeat(10) {
            current = trackedArrays.addStore(
                current,
                localCc.addConstant(INDEX_SORT),
                localCc.addConstant(VALUE_SORT),
            )
        }

        val session = startedSession(0, localCc, trackedArrays)
        assertIs<SearchResult.Satisfied>(session.solve(0))
        assertEquals(0, newIndexTerms)
    }

    @Test
    fun `active disequality should allocate extensionality witness only for disequal pair`() {
        val arrayTerms = IntArray(8) { cc.addConstant(ARRAY_SORT) }
        val session = startedSession(0, cc, arrays)
        val eqFirstTwo = assertNotNull(cc.equalityLiteral(session, arrayTerms[0], arrayTerms[1]))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(eqFirstTwo xor 1))))

        assertIs<SearchResult.Satisfied>(session.solve(0))
        val reads = arrays.selectsSnapshot()
        assertEquals(2, reads.size)
        assertEquals(setOf(arrayTerms[0], arrayTerms[1]), reads.map { it.second }.toSet())
    }

    @Test
    fun `extensionality should refute active disequality literal on redundant store`() {
        val a = cc.addConstant(ARRAY_SORT)
        val i = cc.addConstant(INDEX_SORT)
        val ai = arrays.addSelect(a, i)
        val same = arrays.addStore(a, i, ai)
        val session = startedSession(0, cc, arrays)
        val eqSame = assertNotNull(cc.equalityLiteral(session, same, a))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(eqSame xor 1))))

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `extensionality should refute non-explicit separation of arrays used as select indices`() {
        arrays.registerArraySort(INNER_ARRAY_SORT, INDEX_SORT, VALUE_SORT)
        arrays.registerArraySort(OUTER_ARRAY_SORT, INNER_ARRAY_SORT, VALUE_SORT)

        val outer = cc.addConstant(OUTER_ARRAY_SORT)
        val a = cc.addConstant(INNER_ARRAY_SORT)
        val i = cc.addConstant(INDEX_SORT)
        val ai = arrays.addSelect(a, i)
        val same = arrays.addStore(a, i, ai)
        val readA = arrays.addSelect(outer, a)
        val readSame = arrays.addSelect(outer, same)
        cc.separate(readA, readSame)

        val session = startedSession(0, cc, arrays)
        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `extensionality should track shared array arguments created before sort registration`() {
        val localCc = CongruenceClosureComponent()
        val f = localCc.addFunctionSymbol()
        val a = localCc.addConstant(ARRAY_SORT)
        val b = localCc.addConstant(ARRAY_SORT)
        val fA = localCc.addApplication(f, intArrayOf(a), VALUE_SORT)
        val fB = localCc.addApplication(f, intArrayOf(b), VALUE_SORT)
        val localArrays = ArrayTheoryComponent(localCc).apply {
            registerArraySort(ARRAY_SORT, INDEX_SORT, VALUE_SORT)
        }
        val i = localCc.addConstant(INDEX_SORT)
        val ai = localArrays.addSelect(a, i)
        val same = localArrays.addStore(a, i, ai)
        assertTrue(localCc.addUnconditionalEquality(b, same))
        localCc.separate(fA, fB)

        val session = startedSession(0, localCc, localArrays)
        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `retracted array disequality should not allocate witnesses after backtracking`() {
        val a = cc.addConstant(ARRAY_SORT)
        val b = cc.addConstant(ARRAY_SORT)
        val session = startedSession(0, cc, arrays)
        val eqAB = assertNotNull(cc.equalityLiteral(session, a, b))

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(eqAB xor 1)))
        session.popTo(0)
        assertIs<ComponentCheck.Feasible>(session.check())
        assertEquals(0, arrays.selectsSnapshot().size)
    }

    private companion object {
        const val INDEX_SORT = 1
        const val VALUE_SORT = 2
        const val INT_SORT = 3
        const val ARRAY_SORT = 10
        const val INNER_ARRAY_SORT = 11
        const val OUTER_ARRAY_SORT = 12
    }
}

package com.eignex.klause.theory.euf

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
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
    @Test
    fun `read-over-write at same and different indices should enforce McCarthy axioms`() {
        // Unsat: select(store(a, i, v), i) != v
        run {
            val cc = CongruenceClosureComponent()
            val arrays = ArrayTheoryComponent(cc)
            arrays.registerArraySort(ARRAY_SORT, INDEX_SORT, VALUE_SORT)

            val a = cc.addConstant(ARRAY_SORT)
            val i = cc.addConstant(INDEX_SORT)
            val v = cc.addConstant(VALUE_SORT)
            val stored = arrays.addStore(a, i, v)
            val read = arrays.addSelect(stored, i)
            assertTrue(cc.addUnconditionalDisequality(read, v))

            val session = SearchSession(listOf(cc, arrays), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Conflict>(session.initialize())
        }

        // Unsat: i != j and select(store(a, i, v), j) != select(a, j)
        run {
            val cc = CongruenceClosureComponent()
            val arrays = ArrayTheoryComponent(cc)
            arrays.registerArraySort(ARRAY_SORT, INDEX_SORT, VALUE_SORT)

            val a = cc.addConstant(ARRAY_SORT)
            val i = cc.addConstant(INDEX_SORT)
            val j = cc.addConstant(INDEX_SORT)
            val v = cc.addConstant(VALUE_SORT)
            val stored = arrays.addStore(a, i, v)
            val readStored = arrays.addSelect(stored, j)
            val readBase = arrays.addSelect(a, j)
            assertTrue(cc.addUnconditionalDisequality(i, j))
            assertTrue(cc.addUnconditionalDisequality(readStored, readBase))

            val session = SearchSession(listOf(cc, arrays), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<SearchResult.Exhausted>(session.solve(0))
        }

        // Sat: select(store(a, i, v), j) != select(a, j) with unconstrained i, j forces i = j.
        run {
            val cc = CongruenceClosureComponent()
            val arrays = ArrayTheoryComponent(cc)
            arrays.registerArraySort(ARRAY_SORT, INDEX_SORT, VALUE_SORT)

            val a = cc.addConstant(ARRAY_SORT)
            val i = cc.addConstant(INDEX_SORT)
            val j = cc.addConstant(INDEX_SORT)
            val v = cc.addConstant(VALUE_SORT)
            val stored = arrays.addStore(a, i, v)
            val readStored = arrays.addSelect(stored, j)
            val readBase = arrays.addSelect(a, j)
            assertTrue(cc.addUnconditionalDisequality(readStored, readBase))

            val session = SearchSession(listOf(cc, arrays), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<SearchResult.Satisfied>(session.solve(0))
            val model = cc.snapshotModel()
            assertTrue(model.areEqual(i, j))
            assertFalse(model.areEqual(readStored, readBase))
        }
    }

    @Test
    fun `extensionality should refute redundant store and non-explicit array separation under UF`() {
        // Unsat: store(a, i, select(a, i)) != a
        run {
            val cc = CongruenceClosureComponent()
            val arrays = ArrayTheoryComponent(cc)
            arrays.registerArraySort(ARRAY_SORT, INDEX_SORT, VALUE_SORT)

            val a = cc.addConstant(ARRAY_SORT)
            val i = cc.addConstant(INDEX_SORT)
            val ai = arrays.addSelect(a, i)
            val same = arrays.addStore(a, i, ai)
            assertTrue(cc.addUnconditionalDisequality(same, a))

            val session = SearchSession(listOf(cc, arrays), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<SearchResult.Exhausted>(session.solve(0))
        }

        // Unsat: select(a, i) = v and f(store(a, i, v)) != f(a) (no explicit disequality between arrays).
        run {
            val cc = CongruenceClosureComponent()
            val arrays = ArrayTheoryComponent(cc)
            arrays.registerArraySort(ARRAY_SORT, INDEX_SORT, VALUE_SORT)

            val f = cc.addFunctionSymbol()
            val a = cc.addConstant(ARRAY_SORT)
            val i = cc.addConstant(INDEX_SORT)
            val v = cc.addConstant(VALUE_SORT)
            val ai = arrays.addSelect(a, i)
            val stored = arrays.addStore(a, i, v)
            val fStored = cc.addApplication(f, intArrayOf(stored), VALUE_SORT)
            val fA = cc.addApplication(f, intArrayOf(a), VALUE_SORT)
            assertTrue(cc.addUnconditionalEquality(ai, v))
            assertTrue(cc.addUnconditionalDisequality(fStored, fA))

            val session = SearchSession(listOf(arrays, cc), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<SearchResult.Exhausted>(session.solve(0))
        }
    }

    @Test
    fun `nested arrays should compose read-over-write and extensionality across sort levels`() {
        val cc = CongruenceClosureComponent()
        val arrays = ArrayTheoryComponent(cc)
        arrays.registerArraySort(INNER_ARRAY_SORT, INDEX_SORT, VALUE_SORT)
        arrays.registerArraySort(OUTER_ARRAY_SORT, INDEX_SORT, INNER_ARRAY_SORT)

        val outer = cc.addConstant(OUTER_ARRAY_SORT)
        val i = cc.addConstant(INDEX_SORT)
        val j = cc.addConstant(INDEX_SORT)
        val inner = arrays.addSelect(outer, i)
        val v = arrays.addSelect(inner, j)
        val innerSame = arrays.addStore(inner, j, v)
        val outerSame = arrays.addStore(outer, i, innerSame)
        assertTrue(cc.addUnconditionalDisequality(outerSame, outer))

        val session = SearchSession(listOf(cc, arrays), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `combined arrays EUF and linear integer arithmetic should coordinate via equality sharing`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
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

            val session = SearchSession(listOf(cc, lira, sharer, arrays), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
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

    private companion object {
        const val INDEX_SORT = 1
        const val VALUE_SORT = 2
        const val INT_SORT = 3
        const val ARRAY_SORT = 10
        const val INNER_ARRAY_SORT = 11
        const val OUTER_ARRAY_SORT = 12
    }
}

package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class DatatypeTheoryComponentTest {
    private val boolSort = 0
    private val intSort = 1
    private val dtSortA = 2
    private val dtSortB = 3
    private val arrSort = 4

    @Test
    fun `distinct constructors in the same equivalence class are unsat`() {
        val cc = CongruenceClosureComponent()
        val dt = DatatypeTheoryComponent(cc)
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    DatatypeConstructorSpec("none", IntArray(0), emptyList()),
                    DatatypeConstructorSpec("some", intArrayOf(intSort), listOf("val")),
                ),
            ),
        )
        val x = cc.addConstant(intSort)
        val none = dt.addConstructor(dtSortA, 0, IntArray(0))
        val someX = dt.addConstructor(dtSortA, 1, intArrayOf(x))

        val session = SearchSession(components = listOf(cc, dt), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val eqLit = cc.equalityLiteral(session, none, someX)!!
        session.addLemma(SearchExplanation(intArrayOf(eqLit)))

        assertIs<SearchResult.Exhausted>(solveAtRoot(session))
    }

    @Test
    fun `constructor injectivity propagates field equalities`() {
        val cc = CongruenceClosureComponent()
        val dt = DatatypeTheoryComponent(cc)
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    DatatypeConstructorSpec("pair", intArrayOf(intSort, intSort), listOf("fst", "snd")),
                ),
            ),
        )
        val a = cc.addConstant(intSort)
        val b = cc.addConstant(intSort)
        val c = cc.addConstant(intSort)
        val p1 = dt.addConstructor(dtSortA, 0, intArrayOf(a, c))
        val p2 = dt.addConstructor(dtSortA, 0, intArrayOf(b, c))

        val session = SearchSession(components = listOf(cc, dt), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val eqPair = cc.equalityLiteral(session, p1, p2)!!
        val eqAB = cc.equalityLiteral(session, a, b)!!
        session.addLemma(SearchExplanation(intArrayOf(eqPair)))
        session.addLemma(SearchExplanation(intArrayOf(eqAB xor 1)))

        assertIs<SearchResult.Exhausted>(solveAtRoot(session))
    }

    @Test
    fun `recursive self containment cycle is refuted by occurs check`() {
        val cc = CongruenceClosureComponent()
        val dt = DatatypeTheoryComponent(cc)
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    DatatypeConstructorSpec("zero", IntArray(0), emptyList()),
                    DatatypeConstructorSpec("succ", intArrayOf(dtSortA), listOf("pred")),
                ),
            ),
        )
        val x = cc.addConstant(dtSortA)
        val sx = dt.addConstructor(dtSortA, 1, intArrayOf(x))
        val ssx = dt.addConstructor(dtSortA, 1, intArrayOf(sx))

        val session = SearchSession(components = listOf(cc, dt), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val eqCycle = cc.equalityLiteral(session, x, ssx)!!
        session.addLemma(SearchExplanation(intArrayOf(eqCycle)))

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `mutually recursive cycle is refuted by occurs check`() {
        val cc = CongruenceClosureComponent()
        val dt = DatatypeTheoryComponent(cc)
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    DatatypeConstructorSpec("leafA", IntArray(0), emptyList()),
                    DatatypeConstructorSpec("wrapB", intArrayOf(dtSortB), listOf("childB")),
                ),
                dtSortB to listOf(
                    DatatypeConstructorSpec("leafB", IntArray(0), emptyList()),
                    DatatypeConstructorSpec("wrapA", intArrayOf(dtSortA), listOf("childA")),
                ),
            ),
        )
        val a = cc.addConstant(dtSortA)
        val b = cc.addConstant(dtSortB)
        val wrapB = dt.addConstructor(dtSortA, 1, intArrayOf(b))
        val wrapA = dt.addConstructor(dtSortB, 1, intArrayOf(a))

        val session = SearchSession(components = listOf(cc, dt), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val eqA = cc.equalityLiteral(session, a, wrapB)!!
        val eqB = cc.equalityLiteral(session, b, wrapA)!!
        session.addLemma(SearchExplanation(intArrayOf(eqA)))
        session.addLemma(SearchExplanation(intArrayOf(eqB)))

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `finite enumeration cardinality refutes three distinct values in two constructor sort`() {
        val cc = CongruenceClosureComponent()
        val dt = DatatypeTheoryComponent(cc)
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    DatatypeConstructorSpec("red", IntArray(0), emptyList()),
                    DatatypeConstructorSpec("green", IntArray(0), emptyList()),
                ),
            ),
        )
        val a = cc.addConstant(dtSortA)
        val b = cc.addConstant(dtSortA)
        val c = cc.addConstant(dtSortA)
        dt.registerTerm(a, dtSortA)
        dt.registerTerm(b, dtSortA)
        dt.registerTerm(c, dtSortA)

        val session = SearchSession(components = listOf(cc, dt), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val eqAB = cc.equalityLiteral(session, a, b)!!
        val eqAC = cc.equalityLiteral(session, a, c)!!
        val eqBC = cc.equalityLiteral(session, b, c)!!
        session.addLemma(SearchExplanation(intArrayOf(eqAB xor 1)))
        session.addLemma(SearchExplanation(intArrayOf(eqAC xor 1)))
        session.addLemma(SearchExplanation(intArrayOf(eqBC xor 1)))

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `selector projection and collapse combine with arithmetic sharing`() {
        val cc = CongruenceClosureComponent()
        val lira = IncrementalLiraComponent()
        val sharer = EqualitySharingComponent(cc, lira)
        lateinit var dt: DatatypeTheoryComponent
        dt = DatatypeTheoryComponent(
            cc = cc,
            equalityLiteralProvider = { ctx, a, b -> sharer.equalityLiteral(ctx, a, b) },
            onNewTerm = { node, sort ->
                if (sort == intSort) {
                    val v = lira.addIntVariable()
                    sharer.shareIntTerm(node, v)
                }
            },
        )
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    DatatypeConstructorSpec("box", intArrayOf(intSort), listOf("value")),
                ),
            ),
        )
        val x = cc.addConstant(dtSortA)
        val y = cc.addConstant(dtSortA)
        dt.registerTerm(x, dtSortA)
        dt.registerTerm(y, dtSortA)
        val vx = dt.addSelector(dtSortA, 0, 0, x)
        val vy = dt.addSelector(dtSortA, 0, 0, y)
        val five = lira.addIntVariable(lower = bigIntOf(5), upper = bigIntOf(5))
        val fiveCc = cc.addConstant(intSort)
        sharer.shareIntTerm(fiveCc, five)

        val session = SearchSession(components = listOf(cc, lira, sharer, dt), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val eqVx = sharer.equalityLiteral(session, vx, fiveCc)!!
        val eqVy = sharer.equalityLiteral(session, vy, fiveCc)!!
        val eqXY = cc.equalityLiteral(session, x, y)!!
        session.addLemma(SearchExplanation(intArrayOf(eqVx)))
        session.addLemma(SearchExplanation(intArrayOf(eqVy)))
        session.addLemma(SearchExplanation(intArrayOf(eqXY xor 1)))

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `wrong constructor selectors remain total and congruent`() {
        val cc = CongruenceClosureComponent()
        val dt = DatatypeTheoryComponent(cc)
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    DatatypeConstructorSpec("none", IntArray(0), emptyList()),
                    DatatypeConstructorSpec("some", intArrayOf(intSort), listOf("value")),
                ),
            ),
        )
        val x = cc.addConstant(dtSortA)
        val none = dt.addConstructor(dtSortA, 0, IntArray(0))
        val selX = dt.addSelector(dtSortA, 1, 0, x)
        val selNone = dt.addSelector(dtSortA, 1, 0, none)

        val session = SearchSession(components = listOf(cc, dt), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val eqXNone = cc.equalityLiteral(session, x, none)!!
        val eqSels = cc.equalityLiteral(session, selX, selNone)!!
        session.addLemma(SearchExplanation(intArrayOf(eqXNone)))
        assertIs<SearchResult.Satisfied>(solveAtRoot(session))

        assertIs<ComponentResult.Conflict>(session.addLemma(SearchExplanation(intArrayOf(eqSels xor 1))))
    }

    @Test
    fun `extensional arrays over finite datatype index sort detect equality`() {
        val cc = CongruenceClosureComponent()
        lateinit var dt: DatatypeTheoryComponent
        dt = DatatypeTheoryComponent(cc = cc, isFiniteNonDatatypeSort = { it == boolSort })
        val arrays = ArrayTheoryComponent(
            cc = cc,
            onNewTerm = { node, sort ->
                if (dt.isDatatypeSort(sort)) dt.registerTerm(node, sort, userTerm = false)
            },
        )
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    DatatypeConstructorSpec("red", IntArray(0), emptyList()),
                    DatatypeConstructorSpec("green", IntArray(0), emptyList()),
                ),
            ),
        )
        arrays.registerArraySort(arrSort, dtSortA, intSort)
        val red = dt.addConstructor(dtSortA, 0, IntArray(0))
        val green = dt.addConstructor(dtSortA, 1, IntArray(0))
        val a = cc.addConstant(arrSort)
        val b = cc.addConstant(arrSort)
        val aRed = arrays.addSelect(a, red)
        val bRed = arrays.addSelect(b, red)
        val aGreen = arrays.addSelect(a, green)
        val bGreen = arrays.addSelect(b, green)

        val session = SearchSession(components = listOf(cc, arrays, dt), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        session.addLemma(SearchExplanation(intArrayOf(cc.equalityLiteral(session, aRed, bRed)!!)))
        session.addLemma(SearchExplanation(intArrayOf(cc.equalityLiteral(session, aGreen, bGreen)!!)))
        session.addLemma(SearchExplanation(intArrayOf(cc.equalityLiteral(session, a, b)!! xor 1)))

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `non well founded datatype group is rejected`() {
        val cc = CongruenceClosureComponent()
        val dt = DatatypeTheoryComponent(cc)

        assertFailsWith<IllegalArgumentException> {
            dt.registerDatatypeGroup(
                listOf(
                    dtSortA to listOf(
                        DatatypeConstructorSpec("loop", intArrayOf(dtSortA), listOf("next")),
                    ),
                ),
            )
        }
    }

    @Test
    fun `unconstrained recursive datatype constants remain satisfiable without infinite expansion`() {
        val cc = CongruenceClosureComponent()
        val dt = DatatypeTheoryComponent(cc)
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    DatatypeConstructorSpec("zero", IntArray(0), emptyList()),
                    DatatypeConstructorSpec("succ", intArrayOf(dtSortA), listOf("pred")),
                ),
            ),
        )
        val zero = dt.addConstructor(dtSortA, 0, IntArray(0))
        val x = cc.addConstant(dtSortA)
        val y = cc.addConstant(dtSortA)
        dt.registerTerm(x, dtSortA)
        dt.registerTerm(y, dtSortA)

        val session = SearchSession(components = listOf(cc, dt), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        session.addLemma(SearchExplanation(intArrayOf(cc.equalityLiteral(session, x, zero)!! xor 1)))
        session.addLemma(SearchExplanation(intArrayOf(cc.equalityLiteral(session, y, zero)!! xor 1)))
        session.addLemma(SearchExplanation(intArrayOf(cc.equalityLiteral(session, x, y)!! xor 1)))

        assertIs<SearchResult.Satisfied>(session.solve(0))
        val snap = dt.snapshotModel()
        assertEquals(1, snap.constructorForRep(cc.representative(x))?.ctorIndex)
        assertEquals(1, snap.constructorForRep(cc.representative(y))?.ctorIndex)
    }

    private fun solveAtRoot(session: SearchSession): SearchResult = when (session.propagate()) {
        ComponentResult.Consistent -> session.solve(0)
        is ComponentResult.Conflict -> SearchResult.Exhausted
        ComponentResult.Indeterminate -> SearchResult.Indeterminate
    }
}

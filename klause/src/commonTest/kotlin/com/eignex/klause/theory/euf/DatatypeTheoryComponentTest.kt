package com.eignex.klause.theory.euf

import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentResult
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
    private val cc = CongruenceClosureComponent()
    private val dt = DatatypeTheoryComponent(cc)

    @Test
    fun `distinct constructors in the same equivalence class are unsat`() {
        dt.registerSort(constructor("none"), constructor("some", "val" to intSort))
        val x = cc.addConstant(intSort)
        val none = dt.addConstructor(dtSortA, 0, IntArray(0))
        val someX = dt.addConstructor(dtSortA, 1, intArrayOf(x))

        val session = startedSession(0, cc, dt)
        val eqLit = cc.equalityLiteral(session, none, someX)!!
        session.addUnits(eqLit)

        assertIs<SearchResult.Exhausted>(solveAtRoot(session))
    }

    @Test
    fun `constructor injectivity propagates field equalities`() {
        dt.registerSort(constructor("pair", "fst" to intSort, "snd" to intSort))
        val a = cc.addConstant(intSort)
        val b = cc.addConstant(intSort)
        val c = cc.addConstant(intSort)
        val p1 = dt.addConstructor(dtSortA, 0, intArrayOf(a, c))
        val p2 = dt.addConstructor(dtSortA, 0, intArrayOf(b, c))

        val session = startedSession(0, cc, dt)
        val eqPair = cc.equalityLiteral(session, p1, p2)!!
        val eqAB = cc.equalityLiteral(session, a, b)!!
        session.addUnits(eqPair, eqAB xor 1)

        assertIs<SearchResult.Exhausted>(solveAtRoot(session))
    }

    @Test
    fun `recursive self containment cycle is refuted by occurs check`() {
        dt.registerSort(constructor("zero"), constructor("succ", "pred" to dtSortA))
        val x = cc.addConstant(dtSortA)
        val sx = dt.addConstructor(dtSortA, 1, intArrayOf(x))
        val ssx = dt.addConstructor(dtSortA, 1, intArrayOf(sx))

        val session = startedSession(0, cc, dt)
        val eqCycle = cc.equalityLiteral(session, x, ssx)!!
        session.addUnits(eqCycle)

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `mutually recursive cycle is refuted by occurs check`() {
        dt.registerDatatypeGroup(
            listOf(
                dtSortA to listOf(
                    constructor("leafA"),
                    constructor("wrapB", "childB" to dtSortB),
                ),
                dtSortB to listOf(
                    constructor("leafB"),
                    constructor("wrapA", "childA" to dtSortA),
                ),
            ),
        )
        val a = cc.addConstant(dtSortA)
        val b = cc.addConstant(dtSortB)
        val wrapB = dt.addConstructor(dtSortA, 1, intArrayOf(b))
        val wrapA = dt.addConstructor(dtSortB, 1, intArrayOf(a))

        val session = startedSession(0, cc, dt)
        val eqA = cc.equalityLiteral(session, a, wrapB)!!
        val eqB = cc.equalityLiteral(session, b, wrapA)!!
        session.addUnits(eqA, eqB)

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `finite enumeration cardinality refutes three distinct values in two constructor sort`() {
        dt.registerSort(constructor("red"), constructor("green"))
        val a = cc.addConstant(dtSortA)
        val b = cc.addConstant(dtSortA)
        val c = cc.addConstant(dtSortA)
        dt.registerTerm(a, dtSortA)
        dt.registerTerm(b, dtSortA)
        dt.registerTerm(c, dtSortA)

        val session = startedSession(0, cc, dt)
        val eqAB = cc.equalityLiteral(session, a, b)!!
        val eqAC = cc.equalityLiteral(session, a, c)!!
        val eqBC = cc.equalityLiteral(session, b, c)!!
        session.addUnits(eqAB xor 1, eqAC xor 1, eqBC xor 1)

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `selector projection and collapse combine with arithmetic sharing`() {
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
        dt.registerSort(constructor("box", "value" to intSort))
        val x = cc.addConstant(dtSortA)
        val y = cc.addConstant(dtSortA)
        dt.registerTerm(x, dtSortA)
        dt.registerTerm(y, dtSortA)
        val vx = dt.addSelector(dtSortA, 0, 0, x)
        val vy = dt.addSelector(dtSortA, 0, 0, y)
        val five = lira.addIntVariable(lower = bigIntOf(5), upper = bigIntOf(5))
        val fiveCc = cc.addConstant(intSort)
        sharer.shareIntTerm(fiveCc, five)

        val session = startedSession(0, cc, lira, sharer, dt)
        val eqVx = sharer.equalityLiteral(session, vx, fiveCc)!!
        val eqVy = sharer.equalityLiteral(session, vy, fiveCc)!!
        val eqXY = cc.equalityLiteral(session, x, y)!!
        session.addUnits(eqVx, eqVy, eqXY xor 1)

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `wrong constructor selectors remain total and congruent`() {
        dt.registerSort(constructor("none"), constructor("some", "value" to intSort))
        val x = cc.addConstant(dtSortA)
        val none = dt.addConstructor(dtSortA, 0, IntArray(0))
        val selX = dt.addSelector(dtSortA, 1, 0, x)
        val selNone = dt.addSelector(dtSortA, 1, 0, none)

        val session = startedSession(0, cc, dt)
        val eqXNone = cc.equalityLiteral(session, x, none)!!
        val eqSels = cc.equalityLiteral(session, selX, selNone)!!
        session.addUnits(eqXNone)
        assertIs<SearchResult.Satisfied>(solveAtRoot(session))

        assertIs<ComponentResult.Conflict>(session.addLemma(SearchExplanation(intArrayOf(eqSels xor 1))))
    }

    @Test
    fun `extensional arrays over finite datatype index sort detect equality`() {
        lateinit var dt: DatatypeTheoryComponent
        dt = DatatypeTheoryComponent(cc = cc, isFiniteNonDatatypeSort = { it == boolSort })
        val arrays = ArrayTheoryComponent(
            cc = cc,
            onNewTerm = { node, sort ->
                if (dt.isDatatypeSort(sort)) dt.registerTerm(node, sort, userTerm = false)
            },
        )
        dt.registerSort(constructor("red"), constructor("green"))
        arrays.registerArraySort(arrSort, dtSortA, intSort)
        val red = dt.addConstructor(dtSortA, 0, IntArray(0))
        val green = dt.addConstructor(dtSortA, 1, IntArray(0))
        val a = cc.addConstant(arrSort)
        val b = cc.addConstant(arrSort)
        val aRed = arrays.addSelect(a, red)
        val bRed = arrays.addSelect(b, red)
        val aGreen = arrays.addSelect(a, green)
        val bGreen = arrays.addSelect(b, green)

        val session = startedSession(0, cc, arrays, dt)
        session.addUnits(cc.equalityLiteral(session, aRed, bRed)!!)
        session.addUnits(cc.equalityLiteral(session, aGreen, bGreen)!!)
        session.addUnits(cc.equalityLiteral(session, a, b)!! xor 1)

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `non well founded datatype group is rejected`() {
        assertFailsWith<IllegalArgumentException> {
            dt.registerSort(constructor("loop", "next" to dtSortA))
        }
    }

    @Test
    fun `unconstrained recursive datatype constants remain satisfiable without infinite expansion`() {
        dt.registerSort(constructor("zero"), constructor("succ", "pred" to dtSortA))
        val zero = dt.addConstructor(dtSortA, 0, IntArray(0))
        val x = cc.addConstant(dtSortA)
        val y = cc.addConstant(dtSortA)
        dt.registerTerm(x, dtSortA)
        dt.registerTerm(y, dtSortA)

        val session = startedSession(0, cc, dt)
        session.addUnits(cc.equalityLiteral(session, x, zero)!! xor 1)
        session.addUnits(cc.equalityLiteral(session, y, zero)!! xor 1)
        session.addUnits(cc.equalityLiteral(session, x, y)!! xor 1)

        assertIs<SearchResult.Satisfied>(session.solve(0))
        val snap = dt.snapshotModel()
        assertEquals(1, snap.constructorForRep(cc.representative(x))?.ctorIndex)
        assertEquals(1, snap.constructorForRep(cc.representative(y))?.ctorIndex)
    }

    @Test
    fun `occurs check rejects datatype cycles through array fields`() {
        val arrays = ArrayTheoryComponent(cc)
        arrays.registerArraySort(arrSort, boolSort, dtSortA)
        val combined = DatatypeTheoryComponent(
            cc = cc,
            isFiniteNonDatatypeSort = { it == boolSort },
        ).also { it.attachArrays(arrays) }
        combined.registerDatatypeGroup(
            listOf(dtSortA to listOf(constructor("leaf"), constructor("node", "children" to arrSort))),
        )
        val a = cc.addConstant(arrSort)
        val flag = cc.addConstant(boolSort)
        val read = arrays.addSelect(a, flag)
        val node = combined.addConstructor(dtSortA, 1, intArrayOf(a))

        val session = startedSession(0, cc, arrays, combined)
        session.addUnits(cc.equalityLiteral(session, read, node)!!)

        assertIs<SearchResult.Exhausted>(solveAtRoot(session))
    }

    private fun constructor(name: String, vararg fields: Pair<String, Int>) =
        DatatypeConstructorSpec(name, fields.map { it.second }.toIntArray(), fields.map { it.first })

    private fun DatatypeTheoryComponent.registerSort(vararg constructors: DatatypeConstructorSpec) =
        registerDatatypeGroup(listOf(dtSortA to constructors.asList()))

    private fun SearchSession.addUnits(vararg literals: Int) {
        for (literal in literals) addLemma(SearchExplanation(intArrayOf(literal)))
    }

    private fun solveAtRoot(session: SearchSession): SearchResult = when (session.propagate()) {
        ComponentResult.Consistent -> session.solve(0)
        is ComponentResult.Conflict -> SearchResult.Exhausted
        ComponentResult.Indeterminate -> SearchResult.Indeterminate
    }
}

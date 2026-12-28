package com.eignex.klause.theory.euf

import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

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

    @Test
    fun `tester mutual exclusion refutes two true testers on the same term`() {
        dt.registerSort(
            constructor("c0"),
            constructor("c1"),
            constructor("c2"),
            constructor("c3"),
        )
        val x = cc.addConstant(dtSortA)
        val session = startedSession(0, cc, dt)
        val isC0 = dt.getOrRegisterTesterLiteral(dtSortA, 0, x) { session.allocateBoolean()!! shl 1 }
        val isC2 = dt.getOrRegisterTesterLiteral(dtSortA, 2, x) { session.allocateBoolean()!! shl 1 }
        session.addUnits(isC0, isC2)

        assertIs<SearchResult.Exhausted>(solveAtRoot(session))
    }

    @Test
    fun `tester congruence propagates and refutes conflicting testers across equal terms`() {
        dt.registerSort(constructor("c0"), constructor("c1"), constructor("c2"))
        val x = cc.addConstant(dtSortA)
        val y = cc.addConstant(dtSortA)
        val session = startedSession(0, cc, dt)
        val isC0X = dt.getOrRegisterTesterLiteral(dtSortA, 0, x) { session.allocateBoolean()!! shl 1 }
        val isC2Y = dt.getOrRegisterTesterLiteral(dtSortA, 2, y) { session.allocateBoolean()!! shl 1 }
        val eqXY = cc.equalityLiteral(session, x, y)!!
        session.addUnits(eqXY, isC0X, isC2Y)

        assertIs<SearchResult.Exhausted>(solveAtRoot(session))
    }

    @Test
    fun `exhaustiveness conflict on all false testers terminates cleanly after backtracking`() {
        dt.registerSort(constructor("c0"), constructor("c1"), constructor("c2"))
        val x = cc.addConstant(dtSortA)
        val session = startedSession(1, cc, dt)
        val guardLit = 0
        val isC0 = dt.getOrRegisterTesterLiteral(dtSortA, 0, x) { session.allocateBoolean()!! shl 1 }
        val isC1 = dt.getOrRegisterTesterLiteral(dtSortA, 1, x) { session.allocateBoolean()!! shl 1 }
        val isC2 = dt.getOrRegisterTesterLiteral(dtSortA, 2, x) { session.allocateBoolean()!! shl 1 }
        session.addLemma(SearchExplanation(intArrayOf(guardLit xor 1, isC0 xor 1)))
        session.addLemma(SearchExplanation(intArrayOf(guardLit xor 1, isC1 xor 1)))
        session.addLemma(SearchExplanation(intArrayOf(guardLit xor 1, isC2 xor 1)))

        assertIs<SearchResult.Satisfied>(session.solve(1))
        val snap = dt.snapshotModel()
        assertTrue(snap.constructorForRep(cc.representative(x)) != null)
    }

    @Test
    fun `large constructor enumeration refutes local contradiction within bounded work`() {
        val ctorCount = 16
        val specs = Array(ctorCount) { i -> constructor("c$i") }
        dt.registerSort(*specs)
        val nullaries = IntArray(ctorCount) { i -> dt.addConstructor(dtSortA, i, IntArray(0)) }
        val terms = IntArray(32) {
            cc.addConstant(dtSortA).also { dt.registerTerm(it, dtSortA) }
        }
        var work = 0L
        val control = ExecutionControl(
            Cancellation { work >= 15_000L },
            WorkMeter { units -> work += units },
        )
        val session = SearchSession(
            components = listOf(cc, dt),
            cancellation = control,
            atoms = SearchAtomRegistry(0),
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        for (c in 0 until ctorCount) {
            session.addUnits(cc.equalityLiteral(session, terms[0], nullaries[c])!! xor 1)
        }

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `backtracking across merged classes restores split reasoning`() {
        dt.registerSort(constructor("red"), constructor("green"))
        val red = dt.addConstructor(dtSortA, 0, IntArray(0))
        val green = dt.addConstructor(dtSortA, 1, IntArray(0))
        val x = cc.addConstant(dtSortA)
        val y = cc.addConstant(dtSortA)
        val z = cc.addConstant(dtSortA)
        dt.registerTerm(x, dtSortA)
        dt.registerTerm(y, dtSortA)
        dt.registerTerm(z, dtSortA)

        val session = startedSession(1, cc, dt)
        val guardLit = 0
        val eqXY = cc.equalityLiteral(session, x, y)!!
        val eqXRed = cc.equalityLiteral(session, x, red)!!
        val eqYGreen = cc.equalityLiteral(session, y, green)!!
        val eqZRed = cc.equalityLiteral(session, z, red)!!
        val eqZGreen = cc.equalityLiteral(session, z, green)!!
        session.addUnits(eqXRed, eqYGreen xor 1)
        // Branch guardLit = true merges y into x = red and refutes via z; guardLit = false splits y and refutes.
        session.addLemma(SearchExplanation(intArrayOf(guardLit xor 1, eqXY)))
        session.addLemma(SearchExplanation(intArrayOf(guardLit xor 1, eqZRed xor 1)))
        session.addLemma(SearchExplanation(intArrayOf(guardLit xor 1, eqZGreen xor 1)))
        session.addLemma(SearchExplanation(intArrayOf(guardLit, eqXY xor 1)))

        assertIs<SearchResult.Exhausted>(session.solve(1))
    }

    @Test
    fun `backtracking after injectivity conflict recovers consistent selector model`() {
        dt.registerSort(
            constructor("none"),
            constructor("pair", "fst" to intSort, "snd" to intSort),
        )
        val a = cc.addConstant(intSort)
        val b = cc.addConstant(intSort)
        val d = cc.addConstant(intSort)
        val p1 = dt.addConstructor(dtSortA, 1, intArrayOf(a, d))
        val p2 = dt.addConstructor(dtSortA, 1, intArrayOf(b, d))
        val selFst = dt.addSelector(dtSortA, 1, 0, p1)

        val session = startedSession(1, cc, dt)
        val guardLit = 0
        val eqPairs = cc.equalityLiteral(session, p1, p2)!!
        val eqAB = cc.equalityLiteral(session, a, b)!!
        session.addUnits(eqAB xor 1)
        session.addLemma(SearchExplanation(intArrayOf(guardLit xor 1, eqPairs)))
        session.addLemma(SearchExplanation(intArrayOf(guardLit, eqPairs xor 1)))

        assertIs<SearchResult.Satisfied>(session.solve(1))
        assertTrue(cc.areEqual(selFst, a))
        assertFalse(cc.areEqual(p1, p2))
    }

    @Test
    fun `nullary constructor exhaustiveness should reuse equality literals and prune disequal constructors`() {
        dt.registerSort(
            constructor("c0"),
            constructor("c1"),
            constructor("c2"),
            constructor("c3"),
        )
        val c0 = dt.addConstructor(dtSortA, 0, IntArray(0))
        val c1 = dt.addConstructor(dtSortA, 1, IntArray(0))
        val c2 = dt.addConstructor(dtSortA, 2, IntArray(0))
        val c3 = dt.addConstructor(dtSortA, 3, IntArray(0))
        val x = cc.addConstant(dtSortA)
        dt.registerTerm(x, dtSortA)

        val session = startedSession(0, cc, dt)
        val eq0 = cc.equalityLiteral(session, x, c0)!!
        val eq1 = cc.equalityLiteral(session, x, c1)!!
        val eq2 = cc.equalityLiteral(session, x, c2)!!
        val eq3 = cc.equalityLiteral(session, x, c3)!!
        session.addUnits(eq0 xor 1, eq1 xor 1, eq2 xor 1)

        assertIs<SearchResult.Satisfied>(solveAtRoot(session))
        assertTrue(cc.areEqual(x, c3))
        assertEquals(c3, dt.nullaryNodeOf(dtSortA, 3))
        assertEquals(true, session.boolValue(eq3 ushr 1))

        assertIs<ComponentResult.Conflict>(session.addLemma(SearchExplanation(intArrayOf(eq3 xor 1))))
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

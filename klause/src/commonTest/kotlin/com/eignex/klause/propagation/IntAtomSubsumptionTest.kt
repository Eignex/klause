package com.eignex.klause.propagation

import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class IntAtomSubsumptionTest {

    private fun evalIntLit(state: PropagationState, lit: Int, value: Long): Boolean {
        val atomId = Lit.variable(lit) - state.numBoolVars
        val k = state.atoms.threshold[atomId]
        val raw = when (state.atoms.kind[atomId]) {
            AtomKind.LE -> value <= k
            AtomKind.GE -> value >= k
            AtomKind.EQ -> value == k
        }
        return if (Lit.isPositive(lit)) raw else !raw
    }

    private fun levelGraph(universe: Int, levels: (Int) -> Int) = object : ReasonGraph {
        override fun universeSize(): Int = universe
        override fun levelOf(v: Int): Int = levels(v)
        override fun antecedentsOf(v: Int): IntArray? = null
    }

    @Test
    fun `every same variable bound and equality pair should preserve exact logical semantics`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(-10, 20)), emptyArray()), Assumptions.None)
        val thresholds = longArrayOf(4L, 5L, 6L, 8L)
        val candidates = ArrayList<Int>()
        for (k in thresholds) {
            candidates.add(Lit.make(state.atomVarLe(0, k), true))
            candidates.add(Lit.make(state.atomVarLe(0, k), false))
            candidates.add(Lit.make(state.atomVarGe(0, k), true))
            candidates.add(Lit.make(state.atomVarGe(0, k), false))
            candidates.add(Lit.make(state.atomVarEq(0, k), true))
            candidates.add(Lit.make(state.atomVarEq(0, k), false))
        }
        val uip = Lit.make(0, false)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()
        val domainSample = (-2L..12L).toList() + listOf(Long.MIN_VALUE, Long.MAX_VALUE)

        var strictSubsumptions = 0
        var tautologies = 0
        for (a in candidates) {
            for (b in candidates) {
                val input = IntArrayList(3).apply {
                    add(a)
                    add(b)
                    add(uip)
                }
                val reduced = subsumer.subsume(input, state, graph)
                val isTautology = domainSample.all { x -> evalIntLit(state, a, x) || evalIntLit(state, b, x) }
                if (isTautology) {
                    assertNull(reduced, "expected tautology for pair ($a, $b)")
                    tautologies++
                } else {
                    val kept = assertNotNull(reduced, "unexpected tautology for pair ($a, $b)")
                    assertTrue(uip in kept.toIntArray())
                    val keptInt = kept.toIntArray().filter { it != uip }
                    for (x in domainSample) {
                        val expected = evalIntLit(state, a, x) || evalIntLit(state, b, x)
                        val actual = keptInt.any { evalIntLit(state, it, x) }
                        assertEquals(expected, actual, "semantics mismatch at x=$x for ($a, $b)")
                    }
                    val aImpliesB = domainSample.all { x -> !evalIntLit(state, a, x) || evalIntLit(state, b, x) }
                    val bImpliesA = domainSample.all { x -> !evalIntLit(state, b, x) || evalIntLit(state, a, x) }
                    if (aImpliesB || bImpliesA) {
                        assertEquals(1, keptInt.size, "expected subsumption for ($a, $b)")
                        strictSubsumptions++
                    } else {
                        assertEquals(2, keptInt.size, "expected both kept for ($a, $b)")
                    }
                }
            }
        }
        assertTrue(strictSubsumptions > 0)
        assertTrue(tautologies > 0)
    }

    @Test
    fun `long min and max boundary literals should normalize without overflow`() {
        val state = PropagationState(
            Problem(1, 1, arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)), emptyArray()),
            Assumptions.None,
        )
        val uip = Lit.make(0, false)
        val leMax = Lit.make(state.atomVarLe(0, Long.MAX_VALUE), true)
        val notLeMax = Lit.make(state.atomVarLe(0, Long.MAX_VALUE), false)
        val geMin = Lit.make(state.atomVarGe(0, Long.MIN_VALUE), true)
        val notGeMin = Lit.make(state.atomVarGe(0, Long.MIN_VALUE), false)
        val leMin = Lit.make(state.atomVarLe(0, Long.MIN_VALUE), true)
        val eqMin = Lit.make(state.atomVarEq(0, Long.MIN_VALUE), true)
        val leMaxMinus1 = Lit.make(state.atomVarLe(0, Long.MAX_VALUE - 1L), true)
        val neMax = Lit.make(state.atomVarEq(0, Long.MAX_VALUE), false)
        val geMinPlus1 = Lit.make(state.atomVarGe(0, Long.MIN_VALUE + 1L), true)
        val eqMax = Lit.make(state.atomVarEq(0, Long.MAX_VALUE), true)
        val geMax = Lit.make(state.atomVarGe(0, Long.MAX_VALUE), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()

        assertNull(subsumer.subsume(IntArrayList(2).apply { add(leMax); add(uip) }, state, graph))
        assertNull(subsumer.subsume(IntArrayList(2).apply { add(geMin); add(uip) }, state, graph))
        assertEquals(
            listOf(uip),
            assertNotNull(subsumer.subsume(IntArrayList(2).apply { add(notLeMax); add(uip) }, state, graph))
                .toIntArray().toList(),
        )
        assertEquals(
            listOf(uip),
            assertNotNull(subsumer.subsume(IntArrayList(2).apply { add(notGeMin); add(uip) }, state, graph))
                .toIntArray().toList(),
        )
        assertEquals(
            2,
            assertNotNull(subsumer.subsume(IntArrayList(3).apply { add(leMin); add(eqMin); add(uip) }, state, graph))
                .size,
        )
        assertEquals(
            2,
            assertNotNull(
                subsumer.subsume(IntArrayList(3).apply { add(leMaxMinus1); add(neMax); add(uip) }, state, graph),
            ).size,
        )
        assertEquals(
            2,
            assertNotNull(subsumer.subsume(IntArrayList(3).apply { add(geMax); add(eqMax); add(uip) }, state, graph))
                .size,
        )
        assertNull(subsumer.subsume(IntArrayList(3).apply { add(leMin); add(geMinPlus1); add(uip) }, state, graph))
        assertNull(subsumer.subsume(IntArrayList(3).apply { add(leMaxMinus1); add(eqMax); add(uip) }, state, graph))
    }

    @Test
    fun `three way gap coverage over bounds and equalities should be detected as a tautology`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 20)), emptyArray()), Assumptions.None)
        val uip = Lit.make(0, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val eq6 = Lit.make(state.atomVarEq(0, 6), true)
        val eq7 = Lit.make(state.atomVarEq(0, 7), true)
        val ge7 = Lit.make(state.atomVarGe(0, 7), true)
        val ge8 = Lit.make(state.atomVarGe(0, 8), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()

        assertNull(
            subsumer.subsume(IntArrayList(4).apply { add(le5); add(eq6); add(ge7); add(uip) }, state, graph),
        )
        assertNull(
            subsumer.subsume(IntArrayList(5).apply { add(le5); add(eq6); add(eq7); add(ge8); add(uip) }, state, graph),
        )
        val incomplete = assertNotNull(
            subsumer.subsume(IntArrayList(4).apply { add(le5); add(eq6); add(ge8); add(uip) }, state, graph),
        )
        assertEquals(setOf(le5, eq6, ge8, uip), incomplete.toIntArray().toSet())
    }

    @Test
    fun `subsumption should protect the unique asserting highest level literal`() {
        val state = PropagationState(Problem(2, 1, arrayOf(IntDomain(0, 20)), emptyArray()), Assumptions.None)
        val p = Lit.make(0, false)
        val q = Lit.make(1, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val notGe6 = Lit.make(state.atomVarGe(0, 6), false)
        val le10 = Lit.make(state.atomVarLe(0, 10), true)
        val subsumer = IntClauseSubsumer()
        val universe = state.numBoolVars + state.atoms.intVar.size

        // Normal order: stronger literal at level 1 is subsumed by asserting literal at level 3.
        val normalGraph = levelGraph(universe) { v ->
            when (v) {
                Lit.variable(le10) -> 3
                Lit.variable(p) -> 2
                else -> 1
            }
        }
        val normalOut = assertNotNull(
            subsumer.subsume(IntArrayList(3).apply { add(le5); add(p); add(le10) }, state, normalGraph),
        )
        assertEquals(setOf(p, le10), normalOut.toIntArray().toSet())

        // Anomalous order: sole level-3 literal is stronger than level-1 literal; keep asserting literal so
        // clause does not lose asserting status against two level-2 literals.
        val anomalousGraph = levelGraph(universe) { v ->
            when (v) {
                Lit.variable(le5) -> 3
                Lit.variable(p), Lit.variable(q) -> 2
                else -> 1
            }
        }
        val anomalousOut = assertNotNull(
            subsumer.subsume(IntArrayList(4).apply { add(le5); add(le10); add(p); add(q) }, state, anomalousGraph),
        )
        assertTrue(le5 in anomalousOut.toIntArray())

        // Equivalent pair where one is the sole asserting literal: keep the asserting literal.
        val equivOut = assertNotNull(
            subsumer.subsume(IntArrayList(3).apply { add(le5); add(notGe6); add(p) }, state, anomalousGraph),
        )
        assertEquals(setOf(le5, p), equivOut.toIntArray().toSet())

        // Two same-var literals both at highest level: drop the stronger one so the clause becomes asserting.
        val tieTopGraph = levelGraph(universe) { v ->
            when (v) {
                Lit.variable(le5), Lit.variable(le10) -> 3
                else -> 1
            }
        }
        val tieTopOut = assertNotNull(
            subsumer.subsume(IntArrayList(3).apply { add(le5); add(le10); add(p) }, state, tieTopGraph),
        )
        assertEquals(setOf(le10, p), tieTopOut.toIntArray().toSet())
    }

    @Test
    fun `conflict analysis should subsume weaker same variable bounds in learned clauses`() {
        val state = PropagationState(intColumns(IntDomain(0, 20), IntDomain(0, 20)), Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        assertTrue(state.tightenIntMin(0, 6))
        val le5 = Lit.make(state.atomVarGe(0, 6), false)
        state.currentLevel = 2
        assertTrue(state.tightenIntMin(1, 3))
        val yLe2 = Lit.make(state.atomVarGe(1, 3), false)
        state.currentLevel = 3
        assertTrue(state.tightenIntMin(0, 11))
        val le10 = Lit.make(state.atomVarGe(0, 11), false)

        val result = state.conflictAnalyzer.analyzeConflictClause(intArrayOf(le5, yLe2, le10))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(result)
        assertEquals(setOf(yLe2, le10), learned.literals.toSet())
        assertTrue(learned.asserting)
        assertEquals(2, learned.backjumpLevel)
        assertEquals(2, learned.lbd)
    }
}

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

    private fun litsOf(vararg lits: Int): IntArrayList = IntArrayList(lits.size).apply {
        for (lit in lits) add(lit)
    }

    private fun levelGraph(universe: Int, levels: (Int) -> Int) = object : ReasonGraph {
        override fun universeSize(): Int = universe
        override fun levelOf(v: Int): Int = levels(v)
        override fun antecedentsOf(v: Int): IntArray? = null
    }

    @Test
    fun `stronger same variable integer bounds and equalities should be subsumed`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(-10, 20)), emptyArray()), Assumptions.None)
        val uip = Lit.make(0, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val le10 = Lit.make(state.atomVarLe(0, 10), true)
        val notGe6 = Lit.make(state.atomVarGe(0, 6), false)
        val ge5 = Lit.make(state.atomVarGe(0, 5), true)
        val ge10 = Lit.make(state.atomVarGe(0, 10), true)
        val notLe4 = Lit.make(state.atomVarLe(0, 4), false)
        val eq5 = Lit.make(state.atomVarEq(0, 5), true)
        val eq6 = Lit.make(state.atomVarEq(0, 6), true)
        val ne6 = Lit.make(state.atomVarEq(0, 6), false)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()
        val cases = listOf(
            Triple(le5, le10, le10),
            Triple(ge10, ge5, ge5),
            Triple(eq5, le10, le10),
            Triple(eq6, ge5, ge5),
            Triple(eq5, ne6, ne6),
            Triple(le5, ne6, ne6),
            Triple(ge10, ne6, ne6),
            Triple(le5, notGe6, le5),
            Triple(ge5, notLe4, ge5),
            Triple(eq5, eq5, eq5),
            Triple(ne6, ne6, ne6),
        )

        for ((a, b, survivor) in cases) {
            val reduced = assertNotNull(subsumer.subsume(litsOf(a, b, uip), state, graph))
            assertEquals(setOf(survivor, uip), reduced.toIntArray().toSet())
        }
    }

    @Test
    fun `incomparable same variable integer bounds and equalities should both be kept`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(-10, 20)), emptyArray()), Assumptions.None)
        val uip = Lit.make(0, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val ge7 = Lit.make(state.atomVarGe(0, 7), true)
        val eq6 = Lit.make(state.atomVarEq(0, 6), true)
        val eq8 = Lit.make(state.atomVarEq(0, 8), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()
        val cases = listOf(
            le5 to ge7,
            le5 to eq6,
            ge7 to eq6,
            eq6 to eq8,
        )

        for ((a, b) in cases) {
            val reduced = assertNotNull(subsumer.subsume(litsOf(a, b, uip), state, graph))
            assertEquals(setOf(a, b, uip), reduced.toIntArray().toSet())
        }
    }

    @Test
    fun `same variable integer tautology pairs should return null`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(-10, 20)), emptyArray()), Assumptions.None)
        val uip = Lit.make(0, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val ge6 = Lit.make(state.atomVarGe(0, 6), true)
        val ge4 = Lit.make(state.atomVarGe(0, 4), true)
        val eq5 = Lit.make(state.atomVarEq(0, 5), true)
        val ne5 = Lit.make(state.atomVarEq(0, 5), false)
        val ne6 = Lit.make(state.atomVarEq(0, 6), false)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()
        val cases = listOf(
            le5 to ge6,
            le5 to ge4,
            eq5 to ne5,
            le5 to ne5,
            ge4 to ne5,
            ne5 to ne6,
        )

        for ((a, b) in cases) {
            assertNull(subsumer.subsume(litsOf(a, b, uip), state, graph))
        }
    }

    @Test
    fun `universal long boundary literals should be detected as tautologies`() {
        val state = PropagationState(
            Problem(1, 1, arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)), emptyArray()),
            Assumptions.None,
        )
        val uip = Lit.make(0, false)
        val leMax = Lit.make(state.atomVarLe(0, Long.MAX_VALUE), true)
        val geMin = Lit.make(state.atomVarGe(0, Long.MIN_VALUE), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()

        for (taut in intArrayOf(leMax, geMin)) {
            assertNull(subsumer.subsume(litsOf(taut, uip), state, graph))
        }
    }

    @Test
    fun `impossible long boundary literals should be dropped`() {
        val state = PropagationState(
            Problem(1, 1, arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)), emptyArray()),
            Assumptions.None,
        )
        val uip = Lit.make(0, false)
        val notLeMax = Lit.make(state.atomVarLe(0, Long.MAX_VALUE), false)
        val notGeMin = Lit.make(state.atomVarGe(0, Long.MIN_VALUE), false)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()

        for (impossible in intArrayOf(notLeMax, notGeMin)) {
            val reduced = assertNotNull(subsumer.subsume(litsOf(impossible, uip), state, graph))
            assertEquals(listOf(uip), reduced.toIntArray().toList())
        }
    }

    @Test
    fun `long min and max edge inequalities should collapse to equivalent equalities and disequalities`() {
        val state = PropagationState(
            Problem(1, 1, arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)), emptyArray()),
            Assumptions.None,
        )
        val uip = Lit.make(0, false)
        val leMin = Lit.make(state.atomVarLe(0, Long.MIN_VALUE), true)
        val eqMin = Lit.make(state.atomVarEq(0, Long.MIN_VALUE), true)
        val leMaxMinus1 = Lit.make(state.atomVarLe(0, Long.MAX_VALUE - 1L), true)
        val neMax = Lit.make(state.atomVarEq(0, Long.MAX_VALUE), false)
        val eqMax = Lit.make(state.atomVarEq(0, Long.MAX_VALUE), true)
        val geMax = Lit.make(state.atomVarGe(0, Long.MAX_VALUE), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()

        for ((a, b) in listOf(leMin to eqMin, leMaxMinus1 to neMax, geMax to eqMax)) {
            assertEquals(2, assertNotNull(subsumer.subsume(litsOf(a, b, uip), state, graph)).size)
        }
    }

    @Test
    fun `long min and max complementary edge bounds should be detected as tautologies`() {
        val state = PropagationState(
            Problem(1, 1, arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)), emptyArray()),
            Assumptions.None,
        )
        val uip = Lit.make(0, false)
        val leMin = Lit.make(state.atomVarLe(0, Long.MIN_VALUE), true)
        val geMinPlus1 = Lit.make(state.atomVarGe(0, Long.MIN_VALUE + 1L), true)
        val leMaxMinus1 = Lit.make(state.atomVarLe(0, Long.MAX_VALUE - 1L), true)
        val eqMax = Lit.make(state.atomVarEq(0, Long.MAX_VALUE), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()

        for ((a, b) in listOf(leMin to geMinPlus1, leMaxMinus1 to eqMax)) {
            assertNull(subsumer.subsume(litsOf(a, b, uip), state, graph))
        }
    }

    @Test
    fun `complete gap coverage over bounds and equalities should be detected as a tautology`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 20)), emptyArray()), Assumptions.None)
        val uip = Lit.make(0, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val eq6 = Lit.make(state.atomVarEq(0, 6), true)
        val eq7 = Lit.make(state.atomVarEq(0, 7), true)
        val ge7 = Lit.make(state.atomVarGe(0, 7), true)
        val ge8 = Lit.make(state.atomVarGe(0, 8), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }
        val subsumer = IntClauseSubsumer()

        assertNull(subsumer.subsume(litsOf(le5, eq6, ge7, uip), state, graph))
        assertNull(subsumer.subsume(litsOf(le5, eq6, eq7, ge8, uip), state, graph))
    }

    @Test
    fun `incomplete gap coverage over bounds and equalities should not be treated as a tautology`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 20)), emptyArray()), Assumptions.None)
        val uip = Lit.make(0, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val eq6 = Lit.make(state.atomVarEq(0, 6), true)
        val ge8 = Lit.make(state.atomVarGe(0, 8), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v -> if (v == 0) 2 else 1 }

        val kept = assertNotNull(IntClauseSubsumer().subsume(litsOf(le5, eq6, ge8, uip), state, graph))

        assertEquals(setOf(le5, eq6, ge8, uip), kept.toIntArray().toSet())
    }

    @Test
    fun `lower level stronger bound should be subsumed by the asserting highest level literal`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 20)), emptyArray()), Assumptions.None)
        val p = Lit.make(0, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val le10 = Lit.make(state.atomVarLe(0, 10), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v ->
            when (v) {
                Lit.variable(le10) -> 3
                Lit.variable(p) -> 2
                else -> 1
            }
        }

        val out = assertNotNull(IntClauseSubsumer().subsume(litsOf(le5, p, le10), state, graph))

        assertEquals(setOf(p, le10), out.toIntArray().toSet())
    }

    @Test
    fun `anomalous stronger asserting literal should not be dropped in favor of a lower level bound`() {
        val state = PropagationState(Problem(2, 1, arrayOf(IntDomain(0, 20)), emptyArray()), Assumptions.None)
        val p = Lit.make(0, false)
        val q = Lit.make(1, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val le10 = Lit.make(state.atomVarLe(0, 10), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v ->
            when (v) {
                Lit.variable(le5) -> 3
                Lit.variable(p), Lit.variable(q) -> 2
                else -> 1
            }
        }

        val out = assertNotNull(IntClauseSubsumer().subsume(litsOf(le5, le10, p, q), state, graph))

        assertTrue(le5 in out.toIntArray())
    }

    @Test
    fun `equivalent pair containing the unique asserting literal should keep the asserting literal`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 20)), emptyArray()), Assumptions.None)
        val p = Lit.make(0, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val notGe6 = Lit.make(state.atomVarGe(0, 6), false)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v ->
            when (v) {
                Lit.variable(le5) -> 3
                Lit.variable(p) -> 2
                else -> 1
            }
        }

        val out = assertNotNull(IntClauseSubsumer().subsume(litsOf(le5, notGe6, p), state, graph))

        assertEquals(setOf(le5, p), out.toIntArray().toSet())
    }

    @Test
    fun `subsuming one of two highest level bounds should leave a single asserting literal`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 20)), emptyArray()), Assumptions.None)
        val p = Lit.make(0, false)
        val le5 = Lit.make(state.atomVarLe(0, 5), true)
        val le10 = Lit.make(state.atomVarLe(0, 10), true)
        val graph = levelGraph(state.numBoolVars + state.atoms.intVar.size) { v ->
            when (v) {
                Lit.variable(le5), Lit.variable(le10) -> 3
                else -> 1
            }
        }

        val out = assertNotNull(IntClauseSubsumer().subsume(litsOf(le5, le10, p), state, graph))

        assertEquals(setOf(le10, p), out.toIntArray().toSet())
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

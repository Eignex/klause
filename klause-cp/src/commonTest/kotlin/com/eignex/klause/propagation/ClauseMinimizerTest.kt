package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ClauseMinimizerTest {

    private fun litsOf(vararg lits: Int): IntArrayList = IntArrayList(lits.size).apply {
        for (lit in lits) add(lit)
    }

    @Test
    fun `redundancy should follow the reason graph of each conflict`() {
        val state = PropagationState(Problem(3, 0, emptyArray(), emptyList()), Assumptions.None)
        var reason: IntArray? = intArrayOf(Lit.make(2, false))
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = 3

            override fun levelOf(v: Int): Int = when (v) {
                0 -> 1
                1 -> 2
                else -> 0
            }

            override fun antecedentsOf(v: Int): IntArray? = if (v == 0) reason else null
        }
        val minimizer = ClauseMinimizer(state, graph)
        val a = Lit.make(0, false)
        val b = Lit.make(1, false)
        assertContentEquals(intArrayOf(b), minimizer.reduce(litsOf(a, b), 2))

        reason = null

        assertContentEquals(intArrayOf(a, b), minimizer.reduce(litsOf(a, b), 2))
        reason = intArrayOf(Lit.make(2, false))
        assertContentEquals(intArrayOf(b), minimizer.reduce(litsOf(a, b), 2))
    }

    @Test
    fun `literals depending on levels absent from the clause should not be minimized away`() {
        val state = PropagationState(Problem(5, 0, emptyArray(), emptyList()), Assumptions.None)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = 5

            override fun levelOf(v: Int): Int = when (v) {
                0 -> 1
                1 -> 3
                2 -> 2
                3 -> 2
                else -> 1
            }

            override fun antecedentsOf(v: Int): IntArray? = when (v) {
                0 -> intArrayOf(Lit.make(2, false))
                2 -> intArrayOf(Lit.make(3, false))
                4 -> intArrayOf(Lit.make(0, false))
                else -> null
            }
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList().also {
            it.add(Lit.make(0, false))
            it.add(Lit.make(4, false))
            it.add(Lit.make(1, false))
        }

        val reduced = minimizer.reduce(learned, 3)

        assertContentEquals(intArrayOf(Lit.make(0, false), Lit.make(1, false)), reduced)
    }

    @Test
    fun `cyclic antecedent graphs should keep literals and leave marks clean for the next conflict`() {
        val state = PropagationState(Problem(4, 0, emptyArray(), emptyList()), Assumptions.None)
        var cyclic = true
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = 4

            override fun levelOf(v: Int): Int = when (v) {
                0, 1 -> 1
                2 -> 2
                else -> 0
            }

            override fun antecedentsOf(v: Int): IntArray? = when {
                cyclic && v == 0 -> intArrayOf(Lit.make(1, false))
                cyclic && v == 1 -> intArrayOf(Lit.make(0, false))
                !cyclic && v == 0 -> intArrayOf(Lit.make(3, false))
                else -> null
            }
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList().also {
            it.add(Lit.make(0, false))
            it.add(Lit.make(2, false))
        }

        assertContentEquals(
            intArrayOf(Lit.make(0, false), Lit.make(2, false)),
            minimizer.reduce(learned, 2),
        )
        cyclic = false
        assertContentEquals(intArrayOf(Lit.make(2, false)), minimizer.reduce(learned, 2))
    }

    @Test
    fun `recursive minimization should follow same variable integer antecedent edges`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 10)), emptyArray()), Assumptions.None)
        val ge5 = state.atomVarGe(0, 5)
        val le5 = state.atomVarLe(0, 5)
        val uip = Lit.make(0, false)
        val negGe5 = Lit.make(ge5, false)
        val negLe5 = Lit.make(le5, false)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = state.numBoolVars + state.atoms.intVar.size
            override fun levelOf(v: Int): Int = if (v == 0) 2 else 1
            override fun antecedentsOf(v: Int): IntArray? = if (v == le5) intArrayOf(negGe5) else null
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList(3).apply {
            add(negGe5)
            add(negLe5)
            add(uip)
        }

        val reduced = minimizer.reduce(learned, 2)

        assertContentEquals(intArrayOf(negGe5, uip), reduced)
    }

    @Test
    fun `recursive minimization should drop integer literals whose premises are subsumed by kept literals`() {
        val state = PropagationState(
            Problem(0, 2, arrayOf(IntDomain(0, 20), IntDomain(0, 20)), emptyArray()),
            Assumptions.None,
        )
        val xGe6 = state.atomVarGe(0, 6)
        val xGe11 = state.atomVarGe(0, 11)
        val yGe4 = state.atomVarGe(1, 4)
        val xLe5 = Lit.make(xGe6, false)
        val xLe10 = Lit.make(xGe11, false)
        val yLe3 = Lit.make(yGe4, false)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = state.atoms.intVar.size
            override fun levelOf(v: Int): Int = if (v == xGe11) 2 else 1
            override fun antecedentsOf(v: Int): IntArray? = if (v == yGe4) intArrayOf(xLe5) else null
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList(2).apply {
            add(yLe3)
            add(xLe10)
        }

        val reduced = minimizer.reduce(learned, 2)

        assertContentEquals(intArrayOf(xLe10), reduced)
    }

    @Test
    fun `snapped bound literal should not self subsume its own prior bound and hole premises`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 10)), emptyArray()), Assumptions.None)
        val ge5 = state.atomVarGe(0, 5)
        val eq5 = state.atomVarEq(0, 5)
        val ge6 = state.atomVarGe(0, 6)
        val uip = Lit.make(0, false)
        val xLe5 = Lit.make(ge6, false)
        val xLe4 = Lit.make(ge5, false)
        val xEq5 = Lit.make(eq5, true)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = state.numBoolVars + state.atoms.intVar.size
            override fun levelOf(v: Int): Int = if (v == 0) 2 else 1
            override fun antecedentsOf(v: Int): IntArray? = if (v == ge6) intArrayOf(xLe4, xEq5) else null
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList(2).apply {
            add(xLe5)
            add(uip)
        }

        val reduced = minimizer.reduce(learned, 2)

        assertContentEquals(intArrayOf(xLe5, uip), reduced)
    }

    @Test
    fun `direct cycle between two integer clause literals should keep at least one literal`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 10)), emptyArray()), Assumptions.None)
        val ge5 = state.atomVarGe(0, 5)
        val le5 = state.atomVarLe(0, 5)
        val uip = Lit.make(0, false)
        val a = Lit.make(ge5, false)
        val b = Lit.make(le5, false)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = state.numBoolVars + state.atoms.intVar.size
            override fun levelOf(v: Int): Int = if (v == 0) 2 else 1
            override fun antecedentsOf(v: Int): IntArray? = when (v) {
                ge5 -> intArrayOf(b)
                le5 -> intArrayOf(a)
                else -> null
            }
        }

        val reduced = ClauseMinimizer(state, graph).reduce(litsOf(a, b, uip), 2)

        assertEquals(2, reduced.size)
        assertTrue(uip in reduced)
        assertTrue(a in reduced || b in reduced)
    }

    @Test
    fun `indirect cycle through an intermediate integer atom should keep at least one clause literal`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 10)), emptyArray()), Assumptions.None)
        val ge5 = state.atomVarGe(0, 5)
        val le5 = state.atomVarLe(0, 5)
        val mid = state.atomVarEq(0, 5)
        val uip = Lit.make(0, false)
        val a = Lit.make(ge5, false)
        val b = Lit.make(le5, false)
        val w = Lit.make(mid, false)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = state.numBoolVars + state.atoms.intVar.size
            override fun levelOf(v: Int): Int = if (v == 0) 2 else 1
            override fun antecedentsOf(v: Int): IntArray? = when (v) {
                ge5 -> intArrayOf(w)
                mid -> intArrayOf(b)
                le5 -> intArrayOf(a)
                else -> null
            }
        }

        val reduced = ClauseMinimizer(state, graph).reduce(litsOf(a, b, uip), 2)

        assertEquals(2, reduced.size)
        assertTrue(uip in reduced)
        assertTrue(a in reduced || b in reduced)
    }

    @Test
    fun `failed first root should not leave stale redundancy on a cyclic intermediate integer atom`() {
        val state = PropagationState(Problem(2, 1, arrayOf(IntDomain(0, 10)), emptyArray()), Assumptions.None)
        val ge5 = state.atomVarGe(0, 5)
        val le5 = state.atomVarLe(0, 5)
        val mid = state.atomVarEq(0, 5)
        val uip = Lit.make(0, false)
        val decision = Lit.make(1, false)
        val a = Lit.make(ge5, false)
        val b = Lit.make(le5, false)
        val w = Lit.make(mid, false)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = state.numBoolVars + state.atoms.intVar.size
            override fun levelOf(v: Int): Int = if (v == 0) 2 else 1
            override fun antecedentsOf(v: Int): IntArray? = when (v) {
                ge5 -> intArrayOf(w, decision)
                mid -> intArrayOf(b)
                le5 -> intArrayOf(w)
                else -> null
            }
        }

        val reduced = ClauseMinimizer(state, graph).reduce(litsOf(a, b, uip), 2)

        assertEquals(setOf(a, b, uip), reduced.toSet())
    }

    @Test
    fun `binary minimization should shrink clauses when the UIP is an integer atom`() {
        val state = PropagationState(
            Problem(1, 2, arrayOf(IntDomain(0, 20), IntDomain(0, 20)), emptyArray()),
            Assumptions.None,
        )
        val bLit = Lit.make(0, false)
        val uip = Lit.make(state.atomVarLe(0, 5), true)
        val dualUip = Lit.make(state.atomVarGe(0, 6), false)
        val yGe4 = Lit.make(state.atomVarGe(1, 4), true)
        val yLe2 = Lit.make(state.atomVarLe(1, 2), true)
        val yLe5 = Lit.make(state.atomVarLe(1, 5), true)
        val yEq3 = Lit.make(state.atomVarEq(1, 3), true)
        // Binary clauses: (uip ∨ y >= 4) drops y <= 2 and y == 3 (but not y <= 5); (dualUip ∨ ¬b) drops b.
        state.addLearnedClause(Clause(intArrayOf(uip, yGe4)), lbd = 2)
        state.addLearnedClause(Clause(intArrayOf(dualUip, Lit.negate(bLit))), lbd = 2)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = state.numBoolVars + state.atoms.intVar.size
            override fun levelOf(v: Int): Int = if (v == Lit.variable(uip)) 2 else 1
            override fun antecedentsOf(v: Int): IntArray? = null
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList(5).apply {
            add(bLit)
            add(yLe2)
            add(yEq3)
            add(yLe5)
            add(uip)
        }

        val reduced = minimizer.reduce(learned, 2)

        assertEquals(setOf(yLe5, uip), reduced.toSet())
    }

    @Test
    fun `binary minimization with a boolean UIP should drop implied integer literals`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 20)), emptyArray()), Assumptions.None)
        val uip = Lit.make(0, false)
        val yGe4 = Lit.make(state.atomVarGe(0, 4), true)
        val yLe2 = Lit.make(state.atomVarLe(0, 2), true)
        val yLe5 = Lit.make(state.atomVarLe(0, 5), true)
        state.addLearnedClause(Clause(intArrayOf(uip, yGe4)), lbd = 2)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = state.numBoolVars + state.atoms.intVar.size
            override fun levelOf(v: Int): Int = if (v == 0) 2 else 1
            override fun antecedentsOf(v: Int): IntArray? = null
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList(3).apply {
            add(yLe2)
            add(yLe5)
            add(uip)
        }

        val reduced = minimizer.reduce(learned, 2)

        assertEquals(setOf(yLe5, uip), reduced.toSet())
    }

    @Test
    fun `recursive minimization should exclude each frame forced variable across nested inherited pins`() {
        val state = PropagationState(
            Problem(3, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), emptyArray()),
            Assumptions.None,
        )
        val b0 = Lit.make(0, false)
        val b1 = Lit.make(1, false)
        val uip = Lit.make(2, false)
        val xGe6 = state.atomVarGe(0, 6)
        val xGe4 = state.atomVarGe(0, 4)
        val yGe6 = state.atomVarGe(1, 6)
        val yGe4 = state.atomVarGe(1, 4)
        val xLe3 = Lit.make(xGe4, false)
        val yLe3 = Lit.make(yGe4, false)
        val outerClause = intArrayOf(b0, xLe3, Lit.make(yGe6, true))
        val innerClause = intArrayOf(b0, b1, Lit.make(xGe6, true))
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = state.numBoolVars + state.atoms.intVar.size
            override fun levelOf(v: Int): Int = if (v == 2) 2 else 1
            override fun antecedentsOf(v: Int): IntArray? = null

            override fun reasonSliceOf(v: Int, out: ReasonSlice): Boolean = when (v) {
                yGe4 -> out.cover(outerClause, excludedVar = yGe6)
                xGe4 -> out.cover(innerClause, excludedVar = xGe6)
                else -> false
            }
        }

        val reduced = ClauseMinimizer(state, graph).reduce(litsOf(b0, b1, yLe3, uip), 2)

        assertContentEquals(intArrayOf(b0, b1, uip), reduced)
    }
}

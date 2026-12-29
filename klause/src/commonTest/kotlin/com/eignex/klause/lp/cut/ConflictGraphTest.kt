package com.eignex.klause.lp.cut

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertFailsWith

class ConflictGraphTest {
    @Test
    fun `the graph cannot skip an overflowing row without funding its width check`() {
        val literals = IntArray(128) { Lit.make(it, true) }
        val weights = LongArray(literals.size) { 2L }.apply { this[lastIndex] = Long.MAX_VALUE }
        val problem = boolProblem(literals.size, PseudoBoolean(weights, literals, PbOp.LE, Long.MAX_VALUE))
        val session = PropagationSession(problem)
        val objective = LinearObjective(boolWeights = LongArray(literals.size) { -1L })
        val relaxation = CpToLpRelaxation(problem, objective).build(session)
        val point = DoubleArray(relaxation.model.n)
        val work = SeparationWork(CutContext(problem, relaxation, point, session, workLimit = 1L))

        assertFailsWith<SeparationStopped> { ConflictGraph(problem, work) }
    }

    @Test
    fun `a wide at most one row forms one clique`() {
        val members = IntArray(16_384) { Lit.make(it, true) }
        val problem = boolProblem(members.size, Cardinality(members, min = 0, max = 1))

        val groups = ConflictGraph(problem).cliquePartition(members)

        assertContentEquals(IntArray(members.size), groups)
    }

    @Test
    fun `overlapping at most one rows keep repeated and nonconflicting terms apart`() {
        val a = Lit.make(0, true)
        val b = Lit.make(1, true)
        val c = Lit.make(2, true)
        val problem = boolProblem(
            3,
            Cardinality(intArrayOf(a, b), min = 0, max = 1),
            Cardinality(intArrayOf(a, c), min = 0, max = 1),
        )

        val groups = ConflictGraph(problem).cliquePartition(intArrayOf(a, b, a, c))

        assertContentEquals(intArrayOf(0, 0, 1, 1), groups)
    }
}

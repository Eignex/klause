package com.eignex.klause.meta.coreguided

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class IncrementalTotalizerTest {
    @Test
    fun `incremental totalizer enforces exact cardinality bounds across lazy extensions`() {
        for (n in listOf(2, 3, 5)) {
            val inputs = IntArray(n) { Lit.make(it, true) }
            var nextBool = n
            val clauses = ArrayList<Factor>()
            val totalizer = IncrementalTotalizer(
                inputs,
                allocateBool = { nextBool++ },
                addClause = { clauses.add(Clause(it)) },
            )
            val outputs = HashMap<Int, Int>()
            for (bound in 2..n) {
                var out = Lit.NONE
                val iter = sequence { out = with(totalizer) { extendTo(bound) } }.iterator()
                while (iter.hasNext()) iter.next()
                outputs[bound] = out

                val problem = Problem(nextBool, 0, emptyArray(), clauses.toTypedArray()).bake()
                val session = PropagationSession(problem, nativeSat = true)
                for (mask in 0 until (1 shl n)) {
                    val count = mask.countOneBits()
                    val bools = HashMap<Int, Boolean>(n + 1)
                    for (i in 0 until n) bools[i] = ((mask ushr i) and 1) != 0
                    bools[Lit.variable(out)] = false
                    val result = session.seed(Assumptions(bools = bools))
                    if (count >= bound) {
                        assertIs<PropagationResult.Unsat>(result, "n=$n bound=$bound mask=$mask")
                    } else {
                        assertIs<PropagationResult.Implied>(result, "n=$n bound=$bound mask=$mask")
                    }
                }
                session.releaseRetainedState()
            }
            assertEquals(n - 1, outputs.size)
            assertTrue(clauses.all { it is Clause })
        }
    }
}

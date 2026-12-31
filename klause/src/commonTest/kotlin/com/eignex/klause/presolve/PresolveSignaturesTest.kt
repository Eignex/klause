package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.structural.StreamingKeySink
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals

class PresolveSignaturesTest {
    @Test
    fun `presolved model signature should detect bound factor objective and infeasibility changes`() {
        val base = Problem.of(
            0,
            2,
            arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 8)),
        )
        val tightened = Problem.of(
            0,
            2,
            arrayOf(IntDomain(0, 7), IntDomain(0, 10)),
            listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 8)),
        )
        val alteredFactor = Problem.of(
            0,
            2,
            arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            listOf(Linear(intArrayOf(1, 2), intArrayOf(0, 1), LinearOp.LE, 8)),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 0L))
        val altObjective = LinearObjective(intCoefficients = longArrayOf(0L, 1L))

        val baseSig = presolvedModelSignature(base, objective, infeasible = false)
        val repeatSig = presolvedModelSignature(base, objective, infeasible = false)

        assertEquals(baseSig, repeatSig)
        assertNotEquals(baseSig, presolvedModelSignature(tightened, objective, infeasible = false))
        assertNotEquals(baseSig, presolvedModelSignature(alteredFactor, objective, infeasible = false))
        assertNotEquals(baseSig, presolvedModelSignature(base, altObjective, infeasible = false))
        assertNotEquals(baseSig, presolvedModelSignature(base, null, infeasible = false))
        assertNotEquals(baseSig, presolvedModelSignature(base, objective, infeasible = true))
    }

    @Test
    fun `clause streaming structural key should match materialized key across clause shapes`() {
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(1, true), Lit.make(3, false), Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(1, false), Lit.make(2, true))),
            Clause(
                intArrayOf(
                    Lit.make(5, true), Lit.make(2, false), Lit.make(4, true), Lit.make(0, false), Lit.make(3, true),
                ),
            ),
        )
        for (clause in clauses) {
            val expected = ArrayList<Long>()
            clause.structuralKey().writeTo { expected.add(it) }
            val streamed = ArrayList<Long>()
            clause.writeStructuralKey(StreamingKeySink { streamed.add(it) })
            assertEquals(expected, streamed)
        }
    }
}

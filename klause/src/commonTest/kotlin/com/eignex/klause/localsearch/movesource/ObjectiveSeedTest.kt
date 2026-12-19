package com.eignex.klause.localsearch.movesource

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ObjectiveSeedTest {
    @Test
    fun `functional Boolean objective leaves should generate source moves under pins`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray())
        val sweep = assertNotNull(
            DefinitionalSweep.infer(
                problem,
                boolFolds = listOf(
                    BoolFoldDefinition(1, intArrayOf(Lit.make(0, false)), true),
                ),
            ),
        )
        val objective = assertNotNull(
            sweep.functionalObjective(
                intArrayOf(),
                longArrayOf(),
                0,
                true,
                intArrayOf(1),
                longArrayOf(3),
            ),
        )
        for (pinned in listOf(false, true)) {
            val assumptions = if (pinned) Assumptions(bools = mapOf(0 to false)) else Assumptions.None
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3), assumptions)
            state.invariants = sweep.network(0, 2)
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()
            state.shaping.objective = objective
            val proposals = MoveSink(assumptions).also { it.setInvariants(state.invariants) }

            ObjectiveSeed().generate(state, proposals)

            assertEquals(if (pinned) emptyList() else listOf(Move.BoolFlip(0)), proposals.list)
        }
    }

    @Test
    fun `functional integer objective leaves another factor owns should generate no moves`() {
        val problem = Problem(
            1,
            3,
            arrayOf(IntDomain(0, 2), IntDomain(3, 3), IntDomain(0, 6)),
            arrayOf<Factor>(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                Product(0, 1, 2),
            ),
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = sweep.network(3, 1)
        state.assignment.setInt(1, 3)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        state.shaping.objective = assertNotNull(sweep.functionalObjective(intArrayOf(2), longArrayOf(1), 0, true))
        val proposals = MoveSink().also {
            it.setInvariants(state.invariants)
            it.setOwners(intArrayOf(1, -1, -1))
        }

        ObjectiveSeed().generate(state, proposals)

        assertEquals(emptyList<Move>(), proposals.list)
    }

    @Test
    fun `satisfied all-different should skip occupied single-variable objective seeds and keep free values`() {
        val problem = Problem(
            0,
            3,
            arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 10)),
            arrayOf<Factor>(
                AllDifferent(intArrayOf(0, 1)),
                Element(0, 2, longArrayOf(1, 5, 9), arrIsVars = false, indexOffset = 0),
            ),
        )
        val hint = DefinitionHint.Element(2, 0, variables = null, values = longArrayOf(1, 5, 9), offset = 0)
        val sweep = assertNotNull(DefinitionalSweep.fromSource(problem, listOf(hint)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = sweep.network(3, 0)
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 1)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        state.shaping.objective = assertNotNull(
            sweep.functionalObjective(LinearObjective(intCoefficients = longArrayOf(0, 0, 1))),
        )
        val proposals = MoveSink().also { it.setInvariants(state.invariants) }

        ObjectiveSeed().generate(state, proposals)

        assertEquals(setOf<Move>(Move.IntSet(0, 2)), proposals.list.toSet())
    }

    @Test
    fun `satisfied cycle and inverse globals should skip single-variable objective seeds`() {
        val globals = listOf<Factor>(
            Circuit(intArrayOf(0, 1, 2)),
            Circuit(intArrayOf(0, 1, 2), subcircuit = true),
            Inverse(intArrayOf(0, 1, 2), intArrayOf(0, 1, 2)),
        )
        for (global in globals) {
            val problem = Problem(
                0,
                4,
                arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 10)),
                arrayOf(
                    global,
                    Element(0, 3, longArrayOf(1, 5, 9), arrIsVars = false, indexOffset = 0),
                ),
            )
            val hint = DefinitionHint.Element(3, 0, variables = null, values = longArrayOf(1, 5, 9), offset = 0)
            val sweep = assertNotNull(DefinitionalSweep.fromSource(problem, listOf(hint)))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.invariants = sweep.network(4, 0)
            if (global is Inverse) {
                state.assignment.setInt(0, 0)
                state.assignment.setInt(1, 2)
                state.assignment.setInt(2, 1)
            } else {
                state.assignment.setInt(0, 1)
                state.assignment.setInt(1, 2)
                state.assignment.setInt(2, 0)
            }
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()
            assertEquals(0L, state.cost)
            state.shaping.objective = assertNotNull(
                sweep.functionalObjective(LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 1))),
            )
            val proposals = MoveSink().also { it.setInvariants(state.invariants) }

            ObjectiveSeed().generate(state, proposals)

            assertEquals(emptyList<Move>(), proposals.list)
        }
    }

    @Test
    fun `linear equality channeling should keep objective seeds through all-different`() {
        val problem = Problem(
            0,
            3,
            arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 10)),
            arrayOf<Factor>(
                AllDifferent(intArrayOf(0, 1)),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 1),
                Element(0, 2, longArrayOf(5, 1), arrIsVars = false, indexOffset = 0),
            ),
        )
        val hint = DefinitionHint.Element(2, 0, variables = null, values = longArrayOf(5, 1), offset = 0)
        val sweep = assertNotNull(DefinitionalSweep.fromSource(problem, listOf(hint)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = sweep.network(3, 0)
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 1)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        assertEquals(0L, state.cost)
        state.shaping.objective = assertNotNull(
            sweep.functionalObjective(LinearObjective(intCoefficients = longArrayOf(0, 0, 1))),
        )
        val proposals = MoveSink().also { it.setInvariants(state.invariants) }

        ObjectiveSeed().generate(state, proposals)

        assertTrue(proposals.list.any { it is Move.Compound })
    }
}

package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.ConflictReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solver.Sample
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class DiffnPropagatorTest {

    @Test
    fun `opposing orders across variable factors should conflict without counting the origin range`() {
        val span = 10_000_000L
        val problem = Problem(0, 8, arrayOf(
            IntDomain(0, span), IntDomain(0, span), IntDomain(0, 2), IntDomain(3, 4),
            IntDomain(0, 2), IntDomain(3, 4), IntDomain(1, 2), IntDomain(span + 1, span + 2),
        ), arrayOf(
            Diffn(
                xs = intArrayOf(0, 1), ys = intArrayOf(2, 3), widths = longArrayOf(),
                heights = longArrayOf(5, 1), widthVars = intArrayOf(6, 7),
            ),
            Diffn(
                xs = intArrayOf(1, 0), ys = intArrayOf(4, 5), widths = longArrayOf(),
                heights = longArrayOf(5, 1), widthVars = intArrayOf(6, 7),
            ),
        ))
        var polls = 0
        val session = PropagationSession(problem, ExecutionControl { ++polls >= 128 }, propagationCancelFloor = 0)

        val result = session.seed(Assumptions.None)

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `a shared order conflict should report the levels that activated its different factors`() {
        val problem = Problem(0, 9, arrayOf(
            IntDomain(0, 5), IntDomain(0, 5), IntDomain(0, 5), IntDomain(0, 0), IntDomain(2, 2),
            IntDomain(1, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(6, 6),
        ), arrayOf(
            Diffn(
                xs = intArrayOf(0, 1), ys = intArrayOf(3, 4), widths = longArrayOf(),
                heights = longArrayOf(3, 1), widthVars = intArrayOf(5, 8), nonStrict = true,
            ),
            Diffn(
                xs = intArrayOf(1, 2), ys = intArrayOf(3, 4), widths = longArrayOf(),
                heights = longArrayOf(3, 1), widthVars = intArrayOf(6, 8), nonStrict = true,
            ),
            Diffn(
                xs = intArrayOf(2, 0), ys = intArrayOf(3, 4), widths = longArrayOf(),
                heights = longArrayOf(3, 1), widthVars = intArrayOf(7, 8), nonStrict = true,
            ),
        ))
        val session = PropagationSession(problem)
        check(session.pinIntAtLeast(6, 1) is PropagationResult.Implied)

        val result = assertIs<PropagationResult.Unsat>(session.pinIntAtLeast(7, 1))

        assertEquals(setOf(1, 2), result.conflictLevels.toSet())
    }

    @Test
    fun `strict constant zero width boxes should reject an interior position`() {
        val problem = Problem(0, 4,
            arrayOf(IntDomain(0, 0), IntDomain(1, 1), IntDomain(0, 0), IntDomain(0, 0)),
            arrayOf(Diffn(intArrayOf(0, 1), intArrayOf(2, 3), longArrayOf(2, 0), longArrayOf(1, 1))))

        val result = problem.propagate()

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `non strict constant zero width boxes should allow an interior position`() {
        val problem = Problem(0, 4,
            arrayOf(IntDomain(0, 0), IntDomain(1, 1), IntDomain(0, 0), IntDomain(0, 0)),
            arrayOf(Diffn(intArrayOf(0, 1), intArrayOf(2, 3), longArrayOf(2, 0), longArrayOf(1, 1),
                nonStrict = true)))

        val result = problem.propagate()

        assertIs<PropagationResult.Implied>(result)
    }

    @Test
    fun `sweep should clear a width-two box past a two-rectangle wall`() {
        // The box dodges each wall square alone by switching rows, so no single pair forces x >= 2.
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = arrayOf(
                IntDomain(0, 3),
                IntDomain(0, 1),
                IntDomain(1, 1),
                IntDomain(0, 0),
                IntDomain(1, 1),
                IntDomain(1, 1),
            ),
            factors = arrayOf<Factor>(
                Diffn(
                    xs = intArrayOf(0, 2, 4),
                    ys = intArrayOf(1, 3, 5),
                    widths = longArrayOf(2, 1, 1),
                    heights = longArrayOf(1, 1, 1),
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentFactor = 0
        assertTrue(problem.propagators[0].propagate(state, 0))
        assertEquals(2, state.intDomains[0].min)
    }

    @Test
    fun `pairwise conflict reason should be a sound nogood citing only the overlapping pair`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = Array(6) { IntDomain(0, 2) },
            factors = arrayOf<Factor>(
                Diffn(
                    xs = intArrayOf(0, 1, 2),
                    ys = intArrayOf(3, 4, 5),
                    widths = longArrayOf(2, 2, 2),
                    heights = longArrayOf(2, 2, 2),
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        for (v in intArrayOf(0, 3, 1, 4)) {
            check(state.tightenIntMax(v, 0))
            check(state.tightenIntMin(v, 0))
        }
        check(state.tightenIntMin(2, 2))
        check(state.tightenIntMin(5, 2))
        state.currentFactor = 0
        assertFalse(problem.propagators[0].propagate(state, 0))
        val reason = problem.propagators[0].conflictReason(state, 0)!!
        val citedVars = reason.map { state.atoms.intVar[Lit.variable(it) - problem.numBoolVars] }.toSet()
        assertTrue(citedVars.all { it in setOf(0, 3, 1, 4) }, "$citedVars")
        ConflictReasonOracle.assertEntailed(problem, state, 0, "diffn-pair")
    }

    @Test
    fun `an overlap reason should cover every overlapping position of the box placed last`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = Array(4) { IntDomain(0, 30) },
            factors = arrayOf<Factor>(
                Diffn(
                    xs = intArrayOf(0, 1),
                    ys = intArrayOf(2, 3),
                    widths = longArrayOf(10, 10),
                    heights = longArrayOf(10, 10),
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        for ((level, placement) in listOf(0 to 10L, 2 to 10L, 1 to 12L, 3 to 12L).withIndex()) {
            state.currentLevel = level + 1
            state.levelToDecisionVar.add(placement.first)
            check(state.setInt(placement.first, placement.second))
        }
        state.currentFactor = 0
        check(!state.factorAt(0).propagate(state, 0))

        val reason = state.factorAt(0).conflictReason(state, 0)!!

        val satisfied = (0L..30L).filter { y ->
            val point = Sample(BooleanArray(0), longArrayOf(10, 12, 10, y))
            reason.any { ConflictReasonOracle.litTrueUnder(problem, state, it, point) }
        }
        assertEquals((0L..30L).filter { it !in 1L..19L }, satisfied)
    }

    @Test
    fun `a blocked range should leave an obstacle the slack its neighbour can cover from the root`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = arrayOf(
                IntDomain(0, 20), IntDomain(0, 20), IntDomain(10, 20),
                IntDomain(0, 0), IntDomain(0, 0), IntDomain(0, 0),
            ),
            factors = arrayOf<Factor>(Diffn(
                xs = intArrayOf(0, 1, 2), ys = intArrayOf(3, 4, 5),
                widths = longArrayOf(5, 14, 8), heights = longArrayOf(1, 1, 1),
            )),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        state.levelToDecisionVar.add(1)
        check(state.setInt(1, 3))
        state.currentLevel = 2
        state.levelToDecisionVar.add(2)
        check(state.tightenIntMin(2, 14))
        state.currentFactor = 0
        check(!state.factorAt(0).propagate(state, 0))

        val reason = state.factorAt(0).conflictReason(state, 0)!!

        val refuted = (0L..20L).filter { x ->
            val point = Sample(BooleanArray(0), longArrayOf(0, x, 14, 0, 0, 0))
            reason.none { ConflictReasonOracle.litTrueUnder(problem, state, it, point) }
        }
        assertEquals(listOf(2L, 3L, 4L), refuted)
    }

    @Test
    fun `propagation should shave the separating axis when overlap is forced on the other`() {
        val factor = Diffn(
            xs = intArrayOf(0, 1),
            ys = intArrayOf(2, 3),
            widths = longArrayOf(3, 3),
            heights = longArrayOf(2, 2),
        )
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(
                IntDomain(0, 1),
                IntDomain(0, 1),
                IntDomain(0, 0),
                IntDomain(0, 5),
            ),
            factors = arrayOf<Factor>(factor),
        )
        val r = problem.propagate()
        val implied = assertIs<PropagationResult.Implied>(r)
        assertEquals(2, implied.intMinOrNullCompat(3))
    }

    @Test
    fun `variable sizes should move the origin past a compulsory part at root`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 8,
            intDomains = arrayOf(
                IntDomain(0, 0), IntDomain(0, 4), IntDomain(0, 0), IntDomain(0, 0),
                IntDomain(2, 4), IntDomain(2, 4), IntDomain(2, 4), IntDomain(2, 4),
            ),
            factors = arrayOf<Factor>(Diffn(
                xs = intArrayOf(0, 1), ys = intArrayOf(2, 3), widths = longArrayOf(), heights = longArrayOf(),
                widthVars = intArrayOf(4, 5), heightVars = intArrayOf(6, 7),
            )),
        )

        val implied = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(2L, implied.intMinOrNullCompat(1))
    }

    @Test
    fun `an affine end bound should move an origin until its decision is undone`() {
        val problem = Problem(0, 7, arrayOf(
            IntDomain(9, 13), IntDomain(0, 9), IntDomain(1, 8), IntDomain(1, 12),
            IntDomain(6, 13), IntDomain(0, 0), IntDomain(1, 1),
        ), arrayOf(
            Diffn(intArrayOf(1, 0), intArrayOf(5, 5), longArrayOf(), longArrayOf(1, 1),
                widthVars = intArrayOf(4, 6)),
            Linear(intArrayOf(1, 1, -1), intArrayOf(1, 2, 3), LinearOp.EQ, 0),
            Linear(intArrayOf(1, -1), intArrayOf(4, 2), LinearOp.EQ, 5),
        ))
        val session = PropagationSession(problem)
        check(session.seed(Assumptions.None) is PropagationResult.Implied)

        check(session.pinIntAtLeast(3, 5) is PropagationResult.Implied)

        assertEquals(10L, session.intDomain(0).min)
        session.popLast()
        assertEquals(9L, session.intDomain(0).min)
    }

    @Test
    fun `an affine end conflict should retain both defining equations`() {
        val wall = 10_000_000L
        val problem = Problem(0, 7, arrayOf(
            IntDomain(wall, wall), IntDomain(0, wall), IntDomain(1, wall), IntDomain(1, 2 * wall),
            IntDomain(6, wall + 5), IntDomain(0, 0), IntDomain(1, 1),
        ), arrayOf(
            Diffn(intArrayOf(1, 0), intArrayOf(5, 5), longArrayOf(), longArrayOf(1, 1),
                widthVars = intArrayOf(4, 6)),
            Linear(intArrayOf(1, 1, -1), intArrayOf(1, 2, 3), LinearOp.EQ, 0),
            Linear(intArrayOf(1, -1), intArrayOf(4, 2), LinearOp.EQ, 5),
        ))
        var polls = 0
        val session = PropagationSession(problem, ExecutionControl { ++polls >= 64 }, propagationCancelFloor = 0)
        check(session.seed(Assumptions.None) is PropagationResult.Implied)

        val conflict = assertIs<PropagationResult.Unsat>(session.pinIntAtLeast(3, wall - 4))

        assertEquals(setOf(0, 1, 2), conflict.conflictFactors.toSet())
    }

    @Test
    fun `an affine end explanation should cite the original end bound after it changes`() {
        val problem = Problem(0, 7, arrayOf(
            IntDomain(9, 13), IntDomain(0, 9), IntDomain(1, 8), IntDomain(1, 12),
            IntDomain(6, 13), IntDomain(0, 0), IntDomain(1, 1),
        ), arrayOf(
            Diffn(intArrayOf(1, 0), intArrayOf(5, 5), longArrayOf(), longArrayOf(1, 1),
                widthVars = intArrayOf(4, 6)),
            Linear(intArrayOf(1, 1, -1), intArrayOf(1, 2, 3), LinearOp.EQ, 0),
            Linear(intArrayOf(1, -1), intArrayOf(4, 2), LinearOp.EQ, 5),
        ))
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMin(3, 5))
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0) && state.intDomains[0].min == 10L)
        check(state.tightenIntMin(3, 6))

        val reason = state.reasonOf(state.intMinAntecedents[0])!!

        val bound = reason.map { Lit.variable(it) }.single { state.atoms.intVar[it] == 3 }
        assertEquals(5L, state.atoms.threshold[bound])
    }

    @Test
    fun `a direct end floor should extend an obstacle compulsory part`() {
        val problem = Problem(0, 5, arrayOf(
            IntDomain(9, 13), IntDomain(0, 9), IntDomain(6, 13), IntDomain(1, 1), IntDomain(0, 0),
        ), arrayOf(
            Diffn(intArrayOf(1, 0), intArrayOf(4, 4), longArrayOf(), longArrayOf(1, 1),
                widthVars = intArrayOf(2, 3)),
            Linear(intArrayOf(-1, -1), intArrayOf(1, 2), LinearOp.LE, -10),
        ))

        val result = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(10L, result.intMinOrNullCompat(0))
    }

    @Test
    fun `a floor explanation should survive a stronger linked end later on the trail`() {
        val problem = Problem(0, 6, arrayOf(
            IntDomain(9, 13), IntDomain(0, 9), IntDomain(6, 13),
            IntDomain(1, 1), IntDomain(0, 0), IntDomain(1, 15),
        ), arrayOf(
            Diffn(intArrayOf(1, 0), intArrayOf(4, 4), longArrayOf(), longArrayOf(1, 1),
                widthVars = intArrayOf(2, 3)),
            Linear(intArrayOf(1, 1, -1), intArrayOf(1, 2, 5), LinearOp.EQ, 0),
            Linear(intArrayOf(-1, -1), intArrayOf(1, 2), LinearOp.LE, -10),
        ))
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMin(5, 10))
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0) && state.intDomains[0].min == 10L)
        check(state.tightenIntMin(5, 11))

        val reason = state.reasonOf(state.intMinAntecedents[0])!!

        assertFalse(reason.any { state.atoms.intVar[Lit.variable(it)] == 5 })
    }

    @Test
    fun `a forwarded end floor conflict should retain both defining rows`() {
        val wall = 10_000_000L
        val problem = Problem(0, 6, arrayOf(
            IntDomain(wall, wall), IntDomain(0, wall), IntDomain(1, wall),
            IntDomain(6, wall + 5), IntDomain(1, 1), IntDomain(0, 0),
        ), arrayOf(
            Diffn(intArrayOf(1, 0), intArrayOf(5, 5), longArrayOf(), longArrayOf(1, 1),
                widthVars = intArrayOf(3, 4)),
            Linear(longArrayOf(-1, -1), intArrayOf(1, 2), LinearOp.LE, -(wall - 4)),
            Linear(intArrayOf(1, -1), intArrayOf(3, 2), LinearOp.EQ, 5),
        ))
        var polls = 0
        val session = PropagationSession(problem, ExecutionControl { ++polls >= 64 }, propagationCancelFloor = 0)

        val conflict = assertIs<PropagationResult.Unsat>(session.seed(Assumptions.None))

        assertEquals(setOf(0, 1, 2), conflict.conflictFactors.toSet())
    }

    @Test
    fun `a moving box whose end must cross an obstacle should start beyond it`() {
        val problem = Problem(0, 6, arrayOf(
            IntDomain(0, 13), IntDomain(9, 9), IntDomain(1, 5),
            IntDomain(1, 1), IntDomain(10, 18), IntDomain(0, 0),
        ), arrayOf(
            Diffn(intArrayOf(0, 1), intArrayOf(5, 5), longArrayOf(), longArrayOf(1, 1),
                widthVars = intArrayOf(2, 3)),
            Linear(intArrayOf(1, 1, -1), intArrayOf(0, 2, 4), LinearOp.EQ, 0),
        ))

        val result = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(10L, result.intMinOrNullCompat(0))
    }

    @Test
    fun `an origin move should retain the moving box end bound that ruled out separation`() {
        val problem = Problem(0, 6, arrayOf(
            IntDomain(0, 13), IntDomain(9, 9), IntDomain(1, 5),
            IntDomain(1, 1), IntDomain(1, 18), IntDomain(0, 0),
        ), arrayOf(
            Diffn(intArrayOf(0, 1), intArrayOf(5, 5), longArrayOf(), longArrayOf(1, 1),
                widthVars = intArrayOf(2, 3)),
            Linear(intArrayOf(1, 1, -1), intArrayOf(0, 2, 4), LinearOp.EQ, 0),
        ))
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMin(4, 10))
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0) && state.intDomains[0].min == 10L)
        check(state.tightenIntMin(4, 11))

        val reason = state.reasonOf(state.intMinAntecedents[0])!!

        val bound = reason.map { Lit.variable(it) }.single { state.atoms.intVar[it] == 4 }
        assertEquals(10L, state.atoms.threshold[bound])
    }

    @Test
    fun `affine ends should expose opposing orders before counting the shared origin range`() {
        val span = 10_000_000L
        val domains = arrayOf(IntDomain(0, span), IntDomain(0, span)) +
            Array(4) { IntDomain(0, 4) } + Array(4) { IntDomain(1, 5) } + Array(4) { IntDomain(5, 9) }
        val factors = arrayOf<Factor>(
            Diffn(intArrayOf(0, 1), intArrayOf(2, 3), longArrayOf(1, span + 1), longArrayOf(),
                heightVars = intArrayOf(6, 7)),
            Diffn(intArrayOf(1, 0), intArrayOf(4, 5), longArrayOf(1, span + 1), longArrayOf(),
                heightVars = intArrayOf(8, 9)),
        ) + Array<Factor>(4) { i ->
            Linear(intArrayOf(1, 1, -1), intArrayOf(2 + i, 6 + i, 10 + i), LinearOp.EQ, 0)
        }
        var polls = 0
        val session = PropagationSession(Problem(0, domains.size, domains, factors),
            ExecutionControl { ++polls >= 64 }, propagationCancelFloor = 0)

        val result = session.seed(Assumptions.None)

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `an affine order cycle should report the decision levels of the linked ends`() {
        val span = 10_000_000L
        val domains = arrayOf(IntDomain(0, span), IntDomain(0, span)) +
            Array(4) { IntDomain(0, 4) } + Array(4) { IntDomain(1, 5) } + Array(4) { IntDomain(1, 9) }
        val factors = arrayOf<Factor>(
            Diffn(intArrayOf(0, 1), intArrayOf(2, 3), longArrayOf(1, span + 1), longArrayOf(),
                heightVars = intArrayOf(6, 7)),
            Diffn(intArrayOf(1, 0), intArrayOf(4, 5), longArrayOf(1, span + 1), longArrayOf(),
                heightVars = intArrayOf(8, 9)),
        ) + Array<Factor>(4) { i ->
            Linear(intArrayOf(1, 1, -1), intArrayOf(2 + i, 6 + i, 10 + i), LinearOp.EQ, 0)
        }
        var polls = 0
        val session = PropagationSession(Problem(0, domains.size, domains, factors),
            ExecutionControl { ++polls >= 64 }, propagationCancelFloor = 0)
        for (end in 10..12) check(session.pinIntAtLeast(end, 5) is PropagationResult.Implied)

        val conflict = assertIs<PropagationResult.Unsat>(session.pinIntAtLeast(13, 5))

        assertEquals(setOf(1, 2, 3, 4), conflict.conflictLevels.toSet())
    }

    @Test
    fun `two variable obstacles without compulsory parts should block an origin together`() {
        val problem = Problem(0, 8, arrayOf(
            IntDomain(0, 4), IntDomain(0, 2), IntDomain(0, 2),
            IntDomain(0, 3), IntDomain(0, 0), IntDomain(2, 2), IntDomain(3, 4), IntDomain(1, 2),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1, 2), ys = intArrayOf(3, 4, 5), widths = longArrayOf(),
            heights = longArrayOf(1, 2, 2), widthVars = intArrayOf(6, 7, 7),
        )))

        val implied = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(1L, implied.intMinOrNullCompat(0))
    }

    @Test
    fun `a blocked origin reason should entail the deduction using both variable obstacles`() {
        val problem = Problem(0, 8, arrayOf(
            IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3),
            IntDomain(0, 3), IntDomain(0, 0), IntDomain(2, 2), IntDomain(2, 3), IntDomain(1, 1),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1, 2), ys = intArrayOf(3, 4, 5), widths = longArrayOf(),
            heights = longArrayOf(1, 2, 2), widthVars = intArrayOf(6, 7, 7),
        )))

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "diffn-overlap-ranges") { state ->
            state.tightenIntMax(1, 2) && state.tightenIntMax(2, 2) && state.tightenIntMin(6, 3)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `a variable sweep reason should cite the size minima in force at the move`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 8,
            intDomains = arrayOf(
                IntDomain(0, 1), IntDomain(0, 4), IntDomain(1, 2), IntDomain(0, 3),
                IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3),
            ),
            factors = arrayOf<Factor>(Diffn(
                xs = intArrayOf(0, 1), ys = intArrayOf(2, 3), widths = longArrayOf(), heights = longArrayOf(),
                widthVars = intArrayOf(4, 5), heightVars = intArrayOf(6, 7), nonStrict = true,
            )),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMax(0, 0) && state.tightenIntMax(2, 1) && state.tightenIntMax(3, 2))
        check((4..7).all { state.tightenIntMin(it, 2) })
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))
        check(state.intDomains[1].min == 2L)
        check((4..7).all { state.tightenIntMin(it, 3) })
        val reason = state.reasonOf(state.intMinAntecedents[1])!!

        val cited = reason.map { Lit.variable(it) }.associate { state.atoms.intVar[it] to state.atoms.threshold[it] }
        assertEquals(mapOf(2 to 1L, 3 to 2L, 4 to 2L, 5 to 2L, 6 to 2L, 7 to 2L), cited)
    }

    @Test
    fun `undo should restore an escape through a zero minimum on either non strict box`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = arrayOf(
                IntDomain(0, 0), IntDomain(0, 4), IntDomain(0, 0), IntDomain(0, 0),
                IntDomain(0, 2), IntDomain(0, 2),
            ),
            factors = arrayOf<Factor>(Diffn(
                xs = intArrayOf(0, 1), ys = intArrayOf(2, 3), widths = longArrayOf(), heights = longArrayOf(2, 2),
                widthVars = intArrayOf(4, 5), nonStrict = true,
            )),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        val root = state.mark()
        state.currentLevel = 1
        check(state.tightenIntMin(4, 2) && state.tightenIntMin(5, 2))
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0) && state.intDomains[1].min == 2L)

        for ((zeroWidth, positiveWidth) in listOf(4 to 5, 5 to 4)) {
            state.undoTo(root)
            state.currentLevel = 1
            check(state.tightenIntMax(zeroWidth, 0) && state.tightenIntMin(positiveWidth, 2))
            state.currentFactor = 0
            check(state.factorAt(0).propagate(state, 0))

            assertEquals(IntDomain(0, 4), state.intDomains[1])
        }
    }

    @Test
    fun `a non strict box should allow zero width above its minimum`() {
        val problem = Problem(0, 6, arrayOf(
            IntDomain(2, 2), IntDomain(0, 0), IntDomain(0, 0), IntDomain(0, 0),
            IntDomain(-1, 0), IntDomain(4, 4),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1), ys = intArrayOf(2, 3), widths = longArrayOf(), heights = longArrayOf(1, 2),
            widthVars = intArrayOf(4, 5), nonStrict = true,
        )))

        val result = problem.propagate()

        assertIs<PropagationResult.Implied>(result)
    }

    @Test
    fun `variable sizes should detect forced overlap without two dimensional compulsory parts`() {
        val problem = Problem(0, 6, arrayOf(
            IntDomain(0, 2), IntDomain(3, 4), IntDomain(3, 4), IntDomain(0, 2),
            IntDomain(5, 6), IntDomain(1, 2),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1), ys = intArrayOf(2, 3), widths = longArrayOf(), heights = longArrayOf(1, 5),
            widthVars = intArrayOf(4, 5),
        )))

        val result = problem.propagate()

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `a variable sweep should retain the last long coordinate before an obstacle`() {
        val end = Long.MAX_VALUE
        val problem = Problem(0, 5, arrayOf(
            IntDomain(end, end), IntDomain(end - 1, end), IntDomain(0, 0), IntDomain(1, 2), IntDomain(1, 1),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1), ys = intArrayOf(2, 2), widths = longArrayOf(), heights = longArrayOf(1, 1),
            widthVars = intArrayOf(3, 4),
        )))

        val result = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(end - 1, result.intValueOrNull(1))
    }

    @Test
    fun `diffn reasons should cover separation and overlap conflicts`() {
        val rng = Random(0xD1FF)
        repeat(2) { iter ->
            val rects = 3
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = 2 * rects,
                intDomains = Array(2 * rects) { IntDomain(0, 3) },
                factors = arrayOf<Factor>(
                    Diffn(
                        xs = IntArray(rects) { 2 * it },
                        ys = IntArray(rects) { 2 * it + 1 },
                        widths = LongArray(rects) { 1L + rng.nextInt(2) },
                        heights = LongArray(rects) { 1L + rng.nextInt(2) },
                    ),
                ),
            )
            val (first, second) = (0 until rects).shuffled(rng)
            val x = rng.nextInt(4).toLong()
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "diffn#$iter") { state ->
                state.setInt(2 * first, x) && state.setInt(2 * first + 1, 0) &&
                    state.setInt(2 * second, x) && (iter % 2 == 0 || state.setInt(2 * second + 1, 0))
            }

            assertEquals(if (iter % 2 == 0) Outcome.DEDUCTION else Outcome.CONFLICT, outcome)
        }
    }

    @Test
    fun `a sweep move should cite only the compulsory parts in its way`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = Array(6) { IntDomain(0, 9) },
            factors = arrayOf<Factor>(
                Diffn(
                    xs = intArrayOf(0, 2, 4),
                    ys = intArrayOf(1, 3, 5),
                    widths = longArrayOf(2, 2, 2),
                    heights = longArrayOf(2, 2, 2),
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMax(0, 0) && state.tightenIntMax(1, 0) && state.tightenIntMax(3, 1))
        check(state.tightenIntMin(4, 6) && state.tightenIntMin(5, 6))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        assertEquals(2, state.intDomains[2].min)
        val cited = state.reasonOf(state.intMinAntecedents[2])!!.map { state.atoms.intVar[Lit.variable(it)] }.toSet()
        assertEquals(setOf(0, 1, 3), cited)
    }
}

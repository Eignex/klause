package com.eignex.klause.factor.table

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.assertClears
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ElementInvariantTest {
    private fun LocalSearchState.assignWithSweep(factors: Array<Factor>, defined: Int, vararg ints: Long) {
        val sweep = assertNotNull(DefinitionalSweep.infer(factors, ints.size, intArrayOf(defined)))
        invariants = sweep.network(ints.size, problem.numBoolVars)
        assignAndRecompute(*ints)
    }

    private fun LocalSearchState.proposedRepairs(factorId: Int): List<Move> {
        factors[factorId].proposeRepairMoves(this, factorId, moveSink)
        return moveSink.list
    }

    private fun LocalSearchState.proposedIntValues(factorId: Int): List<Long> =
        proposedRepairs(factorId).filterIsInstance<Move.IntSet>().map { it.newValue }

    @Test
    fun `an index probe should read its new value when the selected cell aliases the index`() {
        val element = Element(0, 1, longArrayOf(2, 0), true, 0)
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 1) }, arrayOf<Factor>(element))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, 1, 0)

        val delta = state.factors[0].deltaIfIntSet(state, 0, 0, 1L)

        assertEquals(-1, delta)
        assertEquals(1, state.factors[0].violationDegree(state, 0))
    }

    @Test
    fun `grading probes should retain the next matching index scan window`() {
        val cells = LongArray(65) { if (it == 1 || it == 40 || it == 64) 1L else 0L }
        val problem = intProblem(
            arrayOf(IntDomain(0, 64), IntDomain(0, 64), IntDomain(1, 1)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Element(1, 2, cells, false, 0),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignWithSweep(problem.factors, 1, 0, 0, 1)
        val cost = state.cost

        val move = state.proposedRepairs(1).single()
        val firstDelta = state.netDelta(move)
        val secondDelta = state.netDelta(move)
        state.moveSink.clear()
        val nextWindow = state.proposedIntValues(1)

        assertEquals(-cost, firstDelta)
        assertEquals(firstDelta, secondDelta)
        assertEquals(cost, state.cost)
        assertEquals(listOf(1L, 40L), nextWindow)
    }

    @Test
    fun `alternative matching indexes should retain the first repair and grade every constraint`() {
        for (offset in listOf(Int.MAX_VALUE, Int.MIN_VALUE, -2)) {
            val start = offset.toLong()
            val problem = intProblem(
                arrayOf(IntDomain(start, start + 3).excludeValue(start + 2), IntDomain(1, 1)),
                Element(0, 1, longArrayOf(0, 1, 1, 1), false, offset),
                Linear(longArrayOf(1), intArrayOf(0), LinearOp.GE, start + 3),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignAndRecompute(start, 1)
            val before = state.cost

            val moves = state.proposedRepairs(0).filterIsInstance<Move.IntSet>()
            val move = moves.single { it.newValue == start + 3 }
            state.assertClears(move, before)

            assertEquals(start + 1, moves.first().newValue)
            assertTrue(moves.none { it.newValue == start + 2 })
            assertEquals(start + 3, state.assignment.intValue(0))
        }
    }

    @Test
    fun `matching index scan windows should advance independently in shared projections`() {
        val cells = LongArray(65) { if (it == 1 || it == 40 || it == 64) 1L else 0L }
        val problem = intProblem(Element(0, 1, cells, false, 0), IntDomain(0, 64), IntDomain(1, 1))
        val first = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        val second = LocalSearchState(first.model, Random(3), projection = first.projection)
        for (state in listOf(first, second)) {
            state.assignAndRecompute(0, 1)
        }

        val firstWindow = first.proposedIntValues(0)
        first.moveSink.clear()
        first.recompute()
        val nextWindow = first.proposedIntValues(0)
        val otherWindow = second.proposedIntValues(0)

        assertEquals(listOf(1L), firstWindow)
        assertEquals(listOf(1L, 40L), nextWindow)
        assertEquals(firstWindow, otherWindow)
        assertEquals(Random(3).nextLong(), first.rng.nextLong())
        assertEquals(Random(3).nextLong(), second.rng.nextLong())
    }

    @Test
    fun `alternative affine index repairs should retain protected root coordinates`() {
        for (protection in listOf("pin", "owner", "definition")) {
            val problem = intProblem(
                arrayOf(IntDomain(0, 1), IntDomain(0, 2), IntDomain(0, 5), IntDomain(9, 9), IntDomain(0, 0)),
                Linear(intArrayOf(3, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
                Element(2, 3, longArrayOf(1, 9, 9, 1, 9, 9), false, 0),
                Product(4, 4, 0),
            )
            val assumptions = if (protection == "pin") Assumptions.None.withInt(0, 0) else Assumptions.None
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3), assumptions)
            val factors = if (protection == "definition") problem.factors else problem.factors.copyOfRange(0, 2)
            if (protection == "owner") state.moveSink.setOwners(intArrayOf(7, -1, -1, -1, -1))
            state.assignWithSweep(factors, 2, 0, 0, 0, 9, 0)
            val before = state.cost

            val move = state.proposedRepairs(1).single { it is Move.IntSet && it.varId == 1 && it.newValue == 2L }
            state.assertClears(move, before)

            assertEquals(0L, state.assignment.intValue(0))
            assertEquals(2L, state.assignment.intValue(1))
            assertEquals(2L, state.assignment.intValue(2))
        }
    }

    @Test
    fun `joint index repairs should carry indicator channels into product outputs`() {
        for (bound in listOf(0, 1)) {
            val factors = arrayOf<Factor>(
                Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
                Element(2, 3, longArrayOf(1, 1, 1, 9), arrIsVars = false, indexOffset = 0),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(4), LinearOp.EQ, bound),
                Product(4, 6, 5),
            )
            val problem = Problem(
                1,
                7,
                arrayOf(
                    IntDomain(0, 1),
                    IntDomain(0, 1),
                    IntDomain(0, 3),
                    IntDomain(9, 9),
                    IntDomain(0, 1),
                    IntDomain(0, 3),
                    IntDomain(3, 3),
                ),
                factors,
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignment.setBool(0, false)
            state.assignWithSweep(factors, 2, 0, 0, 0, 9, 1L - bound, 3L * (1L - bound), 3)
            val before = state.cost

            val move = state.proposedRepairs(1).single()
            state.assertClears(move, before)

            assertEquals(3L, state.assignment.intValue(2))
            assertEquals(bound.toLong(), state.assignment.intValue(4))
            assertEquals(3L * bound, state.assignment.intValue(5))
        }
    }

    @Test
    fun `index repairs should preserve requested coordinates against binary channels`() {
        for ((target, bound) in listOf(2 to 1, 3 to 0)) {
            val cells = LongArray(4) { if (it == target) 9L else 1L }
            val factors = arrayOf<Factor>(
                Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
                Element(2, 3, cells, arrIsVars = false, indexOffset = 0),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, bound),
            )
            val problem = Problem(
                1,
                4,
                arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3), IntDomain(9, 9)),
                factors,
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignment.setBool(0, false)
            state.assignWithSweep(factors, 2, 0, 0, 0, 9)

            state.apply(state.proposedRepairs(1).single())

            assertEquals(target.toLong(), state.assignment.intValue(2))
            assertEquals((target % 2).toLong(), state.assignment.intValue(1))
            assertEquals(0, state.factorDegree[1])
            assertEquals(1L, state.cost)
        }
    }

    @Test
    fun `index repair should reject conflicting targets for a shared coordinate`() {
        val factors = arrayOf<Factor>(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(intArrayOf(1, -1), intArrayOf(0, 2), LinearOp.EQ, 0),
            Linear(intArrayOf(2, 1, -1), intArrayOf(1, 2, 3), LinearOp.EQ, 0),
            Element(3, 4, longArrayOf(1, 9, 1, 1), arrIsVars = false, indexOffset = 0),
        )
        val problem = Problem(
            0,
            5,
            arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3), IntDomain(9, 9)),
            factors,
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignment.setInt(4, 9)
        state.invariants = assertNotNull(DefinitionalSweep.infer(factors, 5, intArrayOf(1, 2, 3))).network(5, 0)
        state.recompute()

        val moves = state.proposedRepairs(3)

        assertTrue(moves.isEmpty())
    }

    @Test
    fun `affine index repairs should reach matching cells through coordinate moves`() {
        for ((rowOffset, colOffset) in listOf(0L to 0L, -3L to 5L, Int.MAX_VALUE.toLong() to 0L)) {
            val factors = arrayOf<Factor>(
                Linear(longArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 2 * rowOffset + colOffset),
                Element(2, 3, longArrayOf(1, 1, 1, 9), arrIsVars = false, indexOffset = 0),
                Linear.reified(Lit.make(0, true), longArrayOf(1), intArrayOf(0), LinearOp.EQ, rowOffset + 1),
            )
            val problem = Problem(
                1,
                4,
                arrayOf(
                    IntDomain(rowOffset, rowOffset + 1),
                    IntDomain(colOffset, colOffset + 1),
                    IntDomain(0, 3),
                    IntDomain(9, 9),
                ),
                factors,
            )
            val state = LocalSearchState(problem.bake(), Random(0))
            state.assignment.setBool(0, false)
            state.assignWithSweep(factors, 2, rowOffset, colOffset, 0, 9)

            state.apply(state.proposedRepairs(1).single())

            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `index repairs should skip matching cells that require a pinned or owned coordinate`() {
        for (pinned in listOf(true, false)) {
            val factors = arrayOf<Factor>(
                Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
                Element(2, 3, longArrayOf(9, 1, 1, 9), arrIsVars = false, indexOffset = 0),
            )
            val problem = Problem(
                0,
                4,
                arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3), IntDomain(9, 9)),
                factors,
            )
            val assumptions = if (pinned) Assumptions(ints = mapOf(0 to 1L)) else Assumptions.None
            val state = LocalSearchState(problem.bake(), Random(0), assumptions)
            if (!pinned) state.moveSink.setOwners(intArrayOf(7, -1, -1, -1))
            state.assignWithSweep(factors, 2, 1, 0, 2, 9)

            state.apply(state.proposedRepairs(1).single())

            assertEquals(1L, state.assignment.intValue(0))
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `an affine index repair without an exact input value should not produce a move`() {
        val fractional = Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.EQ, 0)
        val overflowing = Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, Long.MAX_VALUE)
        for ((definition, cells) in listOf(
            fractional to longArrayOf(1, 1, 1, 9),
            overflowing to longArrayOf(1, 9),
        )) {
            val factors = arrayOf<Factor>(definition, Element(1, 2, cells, arrIsVars = false, indexOffset = 0))
            val domains = arrayOf(IntDomain(0, 1), IntDomain(0, cells.lastIndex.toLong()), IntDomain(9, 9))
            val problem = Problem(0, 3, domains, factors)
            val state = LocalSearchState(problem.bake(), Random(0))
            state.assignWithSweep(factors, 1, 0, 0, 9)

            val moves = state.proposedRepairs(1)

            assertTrue(moves.isEmpty(), "${cells.size} cells")
        }
    }

    @Test
    fun `matching cell repair should preserve large and negative offsets`() {
        for (offset in listOf(Int.MAX_VALUE, Int.MIN_VALUE, -2)) {
            val start = offset.toLong()
            val problem = intProblem(
                Element(0, 1, longArrayOf(10, 20), false, offset),
                IntDomain(start, start + 1), IntDomain(10, 20),
            )
            val state = LocalSearchState(problem.bake(), Random(0))
            state.assignAndRecompute(start, 20)
            assertTrue(state.proposedRepairs(0).any { it is Move.IntSet && it.varId == 0 && it.newValue == start + 1 })
        }
    }

    @Test
    fun `out of range repair should snap to Long endpoints on both sides`() {
        for (offset in listOf(Int.MAX_VALUE, Int.MIN_VALUE, -2)) {
            val start = offset.toLong()
            for (index in listOf(start - 1, start + 2)) {
                val problem = intProblem(
                    Element(0, 1, longArrayOf(10, 20), false, offset),
                    IntDomain(start - 1, start + 2), IntDomain(0, 30),
                )
                val state = LocalSearchState(problem.bake(), Random(0))
                state.assignAndRecompute(index, 30)
                val repair = state.proposedRepairs(0).single() as Move.IntSet
                assertEquals(if (index < start) start else start + 1, repair.newValue)
            }
        }
    }

    @Test
    fun `matching cell repairs should respect domains and index pins`() {
        val start = Int.MAX_VALUE.toLong()
        for (pins in listOf(Assumptions.None, Assumptions(ints = mapOf(0 to start)))) {
            val domain = if (pins.isEmpty) {
                IntDomain(start, start + 2).excludeValue(start + 1)
            } else {
                IntDomain(start, start + 2)
            }
            val problem = intProblem(
                Element(0, 1, longArrayOf(10, 20, 10), false, Int.MAX_VALUE),
                domain, IntDomain(10, 20),
            )
            val state = LocalSearchState(problem.bake(), Random(0), pins)
            state.assignAndRecompute(start, 20)
            assertTrue(state.proposedRepairs(0).none { it is Move.IntSet && it.varId == 0 })
        }
    }

    @Test
    fun `index repairs should backsolve affine aliases over retained extrema`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(2, 2), IntDomain(0, 2), IntDomain(0, 4), IntDomain(9, 9)),
            ArrayMinMax(2, intArrayOf(0, 1), false),
            Linear(intArrayOf(2, -1), intArrayOf(2, 3), LinearOp.EQ, 0),
            Element(3, 4, longArrayOf(1, 1, 9, 1, 1), false, 0),
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem.factors, 5, intArrayOf(2, 3)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.invariants = sweep.network(5, 0)
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 2)
        state.assignment.setInt(4, 9)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        val before = state.cost

        val move = state.proposedRepairs(2).single()
        state.assertClears(move, before)

        assertEquals(1L, state.assignment.intValue(0))
        assertEquals(1L, state.assignment.intValue(2))
        assertEquals(2L, state.assignment.intValue(3))
    }

    @Test
    fun `index repairs should skip unreachable matching cells in a retained extremum cone`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 4), IntDomain(0, 4), IntDomain(4, 4), IntDomain(10, 20)),
            Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            ArrayMinMax(2, intArrayOf(1, 3), false),
            Element(2, 4, longArrayOf(10, 20, 20, 10, 10), false, 0),
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem.factors, 5, intArrayOf(1, 2)))
        val state = LocalSearchState(problem.bake(), Random(0), Assumptions(ints = mapOf(4 to 20L)))
        state.invariants = sweep.network(5, 0)
        state.assignment.setInt(0, 0L)
        state.assignment.setInt(3, 4L)
        state.assignment.setInt(4, 20L)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()

        state.apply(state.proposedRepairs(2).single())

        assertEquals(1L, state.assignment.intValue(0))
        assertEquals(2L, state.assignment.intValue(2))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `extreme out of range index should keep positive violation degree`() {
        for ((offset, badIndex) in listOf(1 to Long.MIN_VALUE, -1 to Long.MAX_VALUE)) {
            val problem = intProblem(
                Element(0, 1, longArrayOf(3, 5), arrIsVars = false, indexOffset = offset),
                IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
                IntDomain(3, 5),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
            state.assignAndRecompute(badIndex, 3L)
            val expected = compressViolation(Long.MAX_VALUE, state.violationSoftCap)

            assertTrue(state.factors[0].isViolated(state, 0))
            assertEquals(expected, state.factors[0].violationDegree(state, 0))
            assertEquals(expected.toLong(), state.cost)
            assertEquals(-expected, state.factors[0].deltaIfIntSet(state, 0, 0, offset.toLong()))
            assertTrue(
                state.proposedRepairs(0).any { it is Move.IntSet && it.varId == 0 && it.newValue == offset.toLong() },
            )
        }
    }
}

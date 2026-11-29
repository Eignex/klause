package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.ConflictReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.undoTo
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class DiffnPropagatorTest {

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
        assertEquals(mapOf(0 to 0L, 2 to 1L, 3 to 2L, 4 to 2L, 5 to 2L, 6 to 2L, 7 to 2L), cited)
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
    fun `the only surviving separation should tighten both origins without compulsory parts`() {
        val problem = Problem(0, 5, arrayOf(
            IntDomain(0, 4), IntDomain(1, 5), IntDomain(0, 0), IntDomain(2, 3), IntDomain(4, 5),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1), ys = intArrayOf(2, 2), widths = longArrayOf(), heights = longArrayOf(1, 1),
            widthVars = intArrayOf(3, 4),
        )))

        val result = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(3L, result.intMaxOrNullCompat(0))
        assertEquals(2L, result.intMinOrNullCompat(1))
    }

    @Test
    fun `a forced order reason should entail its bounds with variable widths`() {
        val problem = Problem(0, 5, arrayOf(
            IntDomain(0, 4), IntDomain(1, 5), IntDomain(0, 0), IntDomain(1, 2), IntDomain(2, 4),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1), ys = intArrayOf(2, 2), widths = longArrayOf(), heights = longArrayOf(1, 1),
            widthVars = intArrayOf(3, 4),
        )))

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "diffn-forced-order") { state ->
            state.tightenIntMin(3, 2) && state.tightenIntMin(4, 4)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `positive widths at a shared origin should rule out both horizontal orders`() {
        val problem = Problem(0, 4, arrayOf(
            IntDomain(0, 1000), IntDomain(0, 0), IntDomain(1, 2), IntDomain(1001, 1002),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 0), ys = intArrayOf(1, 1), widths = longArrayOf(), heights = longArrayOf(1, 1),
            widthVars = intArrayOf(2, 3),
        )))
        val state = PropagationState(problem, Assumptions.None)

        assertFalse(state.factorAt(0).propagate(state, 0))
    }

    @Test
    fun `a width shared with the destination should cancel in its ordering test`() {
        val problem = Problem(0, 4, arrayOf(
            IntDomain(1, 1), IntDomain(2, 1000), IntDomain(0, 0), IntDomain(1, 1),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1), ys = intArrayOf(2, 2), widths = longArrayOf(), heights = longArrayOf(1, 1),
            widthVars = intArrayOf(1, 3),
        )))
        val state = PropagationState(problem, Assumptions.None)

        assertFalse(state.factorAt(0).propagate(state, 0))
    }

    @Test
    fun `a width shared with its origin should double the left term in the order`() {
        val problem = Problem(0, 4, arrayOf(
            IntDomain(1, 5), IntDomain(6, 7), IntDomain(0, 0), IntDomain(5, 5),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1), ys = intArrayOf(2, 2), widths = longArrayOf(), heights = longArrayOf(1, 1),
            widthVars = intArrayOf(0, 3),
        )))

        val result = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(3L, result.intMaxOrNullCompat(0))
    }

    @Test
    fun `pair orders coupled through dimensions should not crawl the origin bounds`() {
        val problem = Problem(0, 9, arrayOf(
            IntDomain(1, 1), IntDomain(2, 1000), IntDomain(1, 1), IntDomain(2, 1000),
            IntDomain(3, 4), IntDomain(0, 2), IntDomain(13, 14), IntDomain(10, 12), IntDomain(1, 1),
        ), arrayOf(Diffn(
            xs = intArrayOf(0, 1, 2, 3), ys = intArrayOf(4, 5, 6, 7),
            widths = longArrayOf(), heights = longArrayOf(1, 5, 1, 5), widthVars = intArrayOf(3, 8, 1, 8),
        )))
        val state = PropagationState(problem, Assumptions.None)

        check(state.factorAt(0).propagate(state, 0))

        assertEquals(IntDomain(2, 1000), state.intDomains[1])
        assertEquals(IntDomain(2, 1000), state.intDomains[3])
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

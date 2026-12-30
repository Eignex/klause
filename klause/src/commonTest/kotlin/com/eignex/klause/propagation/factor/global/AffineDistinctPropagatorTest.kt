package com.eignex.klause.propagation.factor.global

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.translatedDistinct
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class AffineDistinctPropagatorTest {
    @Test
    fun `a translated upper endpoint should not wrap into a fixed minimum`() {
        val factor = translatedDistinct(1, 0, 0)
        val domains = arrayOf(
            IntDomain(Long.MAX_VALUE - 1, Long.MAX_VALUE),
            IntDomain(Long.MIN_VALUE, Long.MIN_VALUE),
            IntDomain(Long.MAX_VALUE, Long.MAX_VALUE),
        )

        val session = PropagationSession(Problem(0, 3, domains, arrayOf(factor)))

        assertFalse(session.isUnsatAtRoot)
        assertEquals(Long.MAX_VALUE, session.intDomain(0).min)
    }

    @Test
    fun `matching should rebuild the smaller graph on each side of an undo`() {
        val factor = translatedDistinct(0, 0, 0)
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) }, arrayOf(factor))
        val state = recordingState(problem)
        state.currentFactor = 0
        val projection = state.factorAt(0)
        check(projection.propagate(state, 0))
        val root = state.mark()
        state.currentLevel = 1
        check(state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) && state.tightenIntMax(2, 2))
        check(projection.propagate(state, 0))
        assertEquals(2L, state.intDomains[2].min)

        state.undoTo(root)
        state.currentLevel = 1
        state.currentFactor = 0
        check(state.tightenIntMin(0, 2) && state.tightenIntMin(1, 2) && state.tightenIntMin(2, 1))

        assertTrue(projection.propagate(state, 0))
        assertEquals(1L, state.intDomains[2].max)
    }

    @Test
    fun `matching should distinguish values beyond both signed word endpoints`() {
        for (offset in listOf("9223372036854775808", "-9223372036854775809")) {
            val factor = translatedDistinct(List(3) { BigFraction.ofInteger(parseBigInt(offset)) })
            val problem = Problem(0, 3, arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2)), arrayOf(factor))

            val session = PropagationSession(problem)

            assertEquals(2L, session.intDomain(2).min, offset)
        }
    }

    @Test
    fun `a wide value universe should preserve exact matching collisions`() {
        val factor = translatedDistinct(0, 0, 0)
        val domain = intDomainFromSurvivors(longArrayOf(Long.MIN_VALUE, Long.MAX_VALUE))

        val session = PropagationSession(Problem(0, 3, Array(3) { domain }, arrayOf(factor)))

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `bounds filtering should translate a Hall interval into source bounds`() {
        val factor = translatedDistinct(0, 1, 2)
        val problem = Problem(0, 3, arrayOf(IntDomain(1, 2), IntDomain(0, 1), IntDomain(-1, 1000000)), arrayOf(factor))

        val session = PropagationSession(problem)

        assertFalse(-1L in session.intDomain(2))
        assertFalse(0L in session.intDomain(2))
    }

    @Test
    fun `matching reasons should exclude later bounds and holes`() {
        val factor = translatedDistinct(0, 1, -1, 20)
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 4) }, arrayOf(factor))
        val state = recordingState(problem, level = 1)
        state.tightenIntMin(0, 1)
        state.tightenIntMax(0, 3)
        state.excludeIntValue(0, 2)
        state.tightenIntMax(1, 2)
        state.excludeIntValue(1, 1)
        state.currentFactor = 0
        assertTrue(state.factorAt(0).propagate(state, 0))
        val recorded = state.holeReasonFor(2, 2)
        state.currentFactor = -1
        state.currentLevel = 2
        state.tightenIntMax(0, 1)
        state.excludeIntValue(3, 2)

        val cited = state.citedAtoms(recorded).toSet()

        assertEquals(
            setOf(
                Triple(0, AtomKind.GE, 1L),
                Triple(0, AtomKind.LE, 3L),
                Triple(0, AtomKind.EQ, 2L),
                Triple(1, AtomKind.LE, 2L),
                Triple(1, AtomKind.EQ, 1L),
            ),
            cited
        )
    }

    @Test
    fun `affine Hall reasons should imply each removed source value`() {
        val factor = translatedDistinct(0, 1, -1)
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) }, arrayOf(factor))

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "source Hall holes") { state ->
            state.tightenIntMin(0, 1) && state.excludeIntValue(0, 2) &&
                state.tightenIntMax(1, 2) && state.excludeIntValue(1, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `Hall explanations should lift earlier bounds across other occupied values`() {
        val factor = translatedDistinct(0, 1, 0, 0)
        val domains = arrayOf(IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 4), IntDomain(-1, 4))
        val problem = Problem(0, 4, domains, arrayOf(factor))
        val state = recordingState(problem, level = 1)
        state.tightenIntMax(0, 1)
        state.tightenIntMax(1, 1)
        state.tightenIntMax(2, 2)
        state.currentLevel = 2
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        val cited = state.citedAtoms(state.holeReasonFor(3, 0)).toSet()

        assertEquals(setOf(Triple(0, AtomKind.LE, 2L), Triple(1, AtomKind.LE, 1L), Triple(2, AtomKind.LE, 2L)), cited)
    }

    @Test
    fun `a translated Hall reason should retain a bound whose next root value overflows`() {
        val factor = translatedDistinct(1, 0, 0, 0)
        val top = Long.MAX_VALUE
        val domains = arrayOf(
            IntDomain(top - 2, top),
            intDomainFromSurvivors(longArrayOf(Long.MIN_VALUE, top - 1)),
            intDomainFromSurvivors(longArrayOf(Long.MIN_VALUE, top)),
            IntDomain(top - 2, top - 1),
        )
        val state = recordingState(Problem(0, 4, domains, arrayOf(factor)), level = 1)
        check(state.tightenIntMax(0, top - 1))
        state.currentLevel = 2
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(top - 2, state.intDomains[3].max)
        val atom = Lit.variable(requireNotNull(state.reasonOf(state.intMaxAntecedents[3])).single())
        val cited = Triple(state.atoms.intVar[atom], state.atoms.kind[atom], state.atoms.threshold[atom])
        assertEquals(Triple(0, AtomKind.LE, top - 1), cited)
    }

    @Test
    fun `separate Hall sets should justify their own removals alongside free values`() {
        val factor = translatedDistinct(0, 0, 0, 0, 0)
        val domains = arrayOf(IntDomain(1, 3), IntDomain(1, 2), IntDomain(3, 5), IntDomain(4, 5), IntDomain(0, 6))
        val problem = Problem(0, 5, domains, arrayOf(factor))

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "disjoint Hall sets") { state ->
            state.tightenIntMax(0, 2) && state.tightenIntMin(2, 4)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `a Hall conflict should be implied by its source bounds and holes`() {
        val factor = translatedDistinct(0, 1, -1, 10)
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 3) }, arrayOf(factor))

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "source Hall conflict") { state ->
            state.tightenIntMax(0, 1) && state.tightenIntMax(1, 0) &&
                state.tightenIntMin(2, 1) && state.tightenIntMax(2, 2)
        }

        assertEquals(Outcome.CONFLICT, outcome)
    }

    @Test
    fun `aliased affine operands should explain exclusions from a fixed source`() {
        val factor = AllDifferent(
            listOf(
                AllDifferent.Operand(intArrayOf(Term.ofIntVar(0)), listOf(BigFraction.ONE)),
                AllDifferent.Operand(intArrayOf(Term.ofIntVar(0)), listOf(BigFraction.ONE), BigFraction.ONE),
                AllDifferent.Operand(intArrayOf(Term.ofIntVar(1)), listOf(BigFraction.ONE)),
            )
        )
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf(factor))

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "aliased source Hall") { state ->
            state.setInt(0, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `affine fixed owner exclusions should collapse across Hall sets with dense holes`() {
        val n = 12
        val offsets = LongArray(n) { it.toLong() }
        val factor = translatedDistinct(*offsets)
        val problem = Problem(0, n, Array(n) { IntDomain(0, n - 1L) }, arrayOf(factor))
        val state = recordingState(problem, level = 1)
        state.currentFactor = 0
        val propagator = state.factorAt(0)
        // Fix 6 variables at 10 so translated values 10..15 carve 6 shared interior holes in vars 6..8.
        for (i in 0 until 6) check(state.setInt(i, 10L))
        check(propagator.propagate(state, 0))
        // Confine variables 6 and 7 to translated values {9, 16} (source {3, 10} and {2, 9}) across those 6 holes.
        state.currentLevel = 2
        check(state.tightenIntMin(6, 3L) && state.tightenIntMax(6, 10L))
        check(state.tightenIntMin(7, 2L) && state.tightenIntMax(7, 9L))

        assertTrue(propagator.propagate(state, 0))
        assertFalse(1L in state.intDomains[8])
        assertFalse(8L in state.intDomains[8])
        val reason = requireNotNull(state.reasonOf(state.holeReasonFor(8, 8L)))
        // 6 shared fixed-owner literals + 4 bound literals on vars 6..7, never 12 separate hole atoms.
        assertTrue(reason.size <= 10, "expected collapsed affine Hall reason, got ${reason.size} literals")
    }

    @Test
    fun `collapsed affine fixed owner hall reasons should stay sound on dense holes`() {
        val problem = Problem(0, 5, Array(5) { IntDomain(0, 4L) }, arrayOf(translatedDistinct(0, 1, 2, 3, 4)))
        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "affine dense hole Hall") { s ->
            s.setInt(0, 4L) && s.setInt(1, 4L) &&
                s.factorAt(0).propagate(s, 0) &&
                s.tightenIntMin(2, 1L) && s.tightenIntMax(3, 3L)
        }
        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `free reachable diagonal affine fixing should skip row rebuild while preserving GAC`() {
        val n = 24
        val factor = translatedDistinct(*LongArray(n) { it.toLong() })
        val problem = Problem(0, n, Array(n) { IntDomain(0, n - 1L) }, arrayOf(factor))
        val incState = recordingState(problem, level = 1)
        incState.currentFactor = 0
        val propagator = incState.factorAt(0)
        check(propagator.propagate(incState, 0))

        // Fix one queen to a value that forces a broken match on the diagonal while leaving ample free diagonals.
        check(incState.setInt(0, 5L))
        val workBefore = incState.work
        assertTrue(propagator.propagate(incState, 0))
        val fastWork = incState.work - workBefore

        val rebuildState = recordingState(problem, level = 1)
        rebuildState.currentFactor = 0
        check(rebuildState.setInt(0, 5L))
        val rebuildBefore = rebuildState.work
        assertTrue(rebuildState.factorAt(0).propagate(rebuildState, 0))
        val rebuildWork = rebuildState.work - rebuildBefore

        assertTrue(
            fastWork < rebuildWork / 2L,
            "expected fast free-reachable delta ($fastWork) << rebuild ($rebuildWork)",
        )

        // Follow up with a genuine affine Hall set on the same state to confirm GAC still triggers.
        check(incState.tightenIntMin(10, 4L) && incState.tightenIntMax(10, 5L))
        check(incState.tightenIntMin(11, 3L) && incState.tightenIntMax(11, 4L))
        assertTrue(propagator.propagate(incState, 0))
        assertFalse(2L in incState.intDomains[12])
        assertFalse(3L in incState.intDomains[12])
    }
}

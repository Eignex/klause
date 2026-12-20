package com.eignex.klause.factor.global

import com.eignex.klause.factor.ConflictReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.atomAntecedentsDerived
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.setIntAsDecision
import com.eignex.klause.propagation.setIntMaxAsDecision
import com.eignex.klause.propagation.setIntMinAsDecision
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class GlobalCardinalityPropagatorTest {

    @Test
    fun `interrupted choice repair should filter the pending domains after resuming`() {
        val problem = Problem(
            0, 3, arrayOf(IntDomain(1, 3), IntDomain(2, 3), IntDomain(1, 3)),
            arrayOf<Factor>(
                GlobalCardinality(
                    intArrayOf(0, 1, 2), longArrayOf(1, 2, 3),
                    countLow = IntArray(3), countHigh = IntArray(3) { 1 }, closed = true,
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }
        while (state.rootFixpointPending) check(state.advanceRootFixpoint(ExecutionControl.Never) == null)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.setIntMinAsDecision(0, 2))
        state.beginSeedFixpoint().forEach { }
        var polls = 0

        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 2 }))
        assertTrue(state.rootFixpointPending)
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))

        assertEquals(IntDomain(1, 1), state.intDomains[2])
    }

    @Test
    fun `resumed batch repair should filter once the remaining assignments are restored`() {
        val n = 72
        val domains = Array(n + 5) { i ->
            when (i) {
                0, 1 -> IntDomain(1, 3)
                2 -> IntDomain(2, 4)
                n - 2, n - 1 -> intDomainFromSurvivors(longArrayOf(1, 5))
                n -> IntDomain(0, 2)
                in n + 1..n + 3 -> IntDomain(0, 1)
                n + 4 -> IntDomain(0, n.toLong())
                else -> IntDomain(5, 5)
            }
        }
        val factor = GlobalCardinality(
            IntArray(n) { it }, LongArray(5) { it + 1L }, countVars = IntArray(5) { n + it }, closed = true,
        )
        val state = PropagationState(Problem(0, n + 5, domains, arrayOf(factor)), Assumptions.None)
        state.beginRootFixpoint().forEach { }
        while (state.rootFixpointPending) check(state.advanceRootFixpoint(ExecutionControl.Never) == null)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.setIntMinAsDecision(0, 2) && state.setIntMinAsDecision(1, 2))
        state.beginSeedFixpoint().forEach { }
        var polls = 0

        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 2 }))
        assertTrue(state.rootFixpointPending)
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))

        assertEquals(IntDomain(4, 4), state.intDomains[2])
    }

    @Test
    fun `a projected choice repair should restore the opposite sibling support`() {
        val n = 18
        val domains = Array(n + 3) { i ->
            when (i) {
                0, 2 -> IntDomain(1, 3)
                1 -> IntDomain(2, 3)
                n -> IntDomain(0, n - 2L)
                n + 1, n + 2 -> IntDomain(0, 1)
                else -> IntDomain(1, 1)
            }
        }
        val factor = GlobalCardinality(
            IntArray(n) { it }, longArrayOf(1, 2, 3), countVars = IntArray(3) { n + it }, closed = true,
        )
        val session = PropagationSession(Problem(0, n + 3, domains, arrayOf(factor)))

        assertIs<PropagationResult.Implied>(session.pinIntAtLeast(0, 2))
        assertEquals(IntDomain(1, 1), session.intDomain(2))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(0, 1))

        assertEquals(IntDomain(2, 3), session.intDomain(2))
    }

    @Test
    fun `an open cover should count a pinned value for both entries`() {
        val factor = GlobalCardinality(
            intArrayOf(0),
            longArrayOf(1, 1),
            countLow = intArrayOf(1, 1),
            countHigh = intArrayOf(1, 1),
        )
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(1, 1)), arrayOf(factor)))

        assertIs<PropagationResult.Implied>(session.pinIntAtMost(0, 1))
    }

    @Test
    fun `repeated signed intervals should admit their nonnegative occurrence count`() {
        val factor = GlobalCardinality(
            intArrayOf(0),
            longArrayOf(1, 1),
            countLow = intArrayOf(-1, -1),
            countHigh = intArrayOf(Int.MAX_VALUE, Int.MAX_VALUE),
        )
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(1, 1)), arrayOf(factor)))

        assertIs<PropagationResult.Implied>(session.pinIntAtMost(0, 1))
    }

    @Test
    fun `disjoint intervals on a repeated value should conflict before presence is decided`() {
        val factor = GlobalCardinality(
            intArrayOf(0),
            longArrayOf(1, 1),
            countLow = intArrayOf(0, 1),
            countHigh = intArrayOf(0, 1),
            presents = intArrayOf(Lit.make(0, true)),
        )
        val session = PropagationSession(Problem(1, 1, arrayOf(IntDomain(1, 2)), arrayOf(factor)))

        assertIs<PropagationResult.Unsat>(session.pinIntAtMost(0, 2))
    }

    @Test
    fun `repeated count bounds should constrain flow again after undo`() {
        val xsDomain = IntDomain(1, 2)
        val countsDomain = IntDomain(0, 2)
        val factor = GlobalCardinality(
            intArrayOf(0, 1),
            longArrayOf(1, 2, 1),
            countVars = intArrayOf(2, 3, 4),
            closed = true,
        )
        val problem = Problem(
            0,
            5,
            arrayOf(xsDomain, xsDomain, countsDomain, countsDomain, countsDomain),
            arrayOf(factor),
        )
        val session = PropagationSession(problem)

        assertIs<PropagationResult.Implied>(session.pinIntAtLeast(4, 2))
        assertEquals(IntDomain(1, 1), session.intDomain(0))
        assertEquals(IntDomain(2, 2), session.intDomain(2))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(2, 0))
        assertEquals(IntDomain(2, 2), session.intDomain(0))
        assertEquals(IntDomain(0, 0), session.intDomain(4))
    }

    @Test
    fun `a raised count minimum and a sibling upper bound should explain opposite flow prunes`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(IntDomain(1, 2), IntDomain(1, 2), IntDomain(0, 2), IntDomain(0, 2)),
            factors = arrayOf<Factor>(
                GlobalCardinality(intArrayOf(0, 1), longArrayOf(1, 2), countVars = intArrayOf(2, 3), closed = true),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        check(state.runToFixpoint(allFactors = true) == null)
        state.undoLogging = true
        val root = state.mark()
        state.currentLevel = 1
        check(state.setIntMinAsDecision(3, 2))

        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(IntDomain(2, 2), state.intDomains[0])
        val raisedMinimum = Lit.make(state.atomVarGe(3, 2), false)
        assertTrue(raisedMinimum in assertNotNull(state.reasonOf(state.intMinAntecedents[0])))

        state.undoTo(root)
        state.currentLevel = 1
        check(state.setIntMaxAsDecision(3, 0))

        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(IntDomain(1, 1), state.intDomains[0])
        val loweredMaximum = Lit.make(state.atomVarLe(3, 0), false)
        assertTrue(loweredMaximum in assertNotNull(state.reasonOf(state.intMaxAntecedents[0])))
    }

    @Test
    fun `excess total demand should explain conflict using only count minima`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(IntDomain(1, 2), IntDomain(1, 2), IntDomain(0, 2), IntDomain(0, 2)),
            factors = arrayOf<Factor>(
                GlobalCardinality(intArrayOf(0, 1), longArrayOf(1, 2), countVars = intArrayOf(2, 3), closed = true),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        check(state.runToFixpoint(allFactors = true) == null)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.setIntMinAsDecision(2, 2) && state.setIntMinAsDecision(3, 1) && state.setIntMaxAsDecision(3, 1))

        assertNotNull(state.runToFixpoint(allFactors = false))

        assertEquals(
            setOf(Lit.make(state.atomVarGe(2, 2), false), Lit.make(state.atomVarGe(3, 1), false)),
            state.factorAt(0).conflictReason(state, 0)?.toSet(),
        )
    }

    @Test
    fun `a flow conflict after tightening capacity should leave the restored sibling feasible`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 8,
            intDomains = Array(8) { i ->
                when (i) {
                    in 0..2 -> IntDomain(1, 2)
                    3 -> IntDomain(3, 4)
                    else -> IntDomain(0, 3)
                }
            },
            factors = arrayOf<Factor>(
                GlobalCardinality(
                    intArrayOf(0, 1, 2, 3), longArrayOf(1, 2, 3, 4),
                    countVars = intArrayOf(4, 5, 6, 7), closed = true,
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        check(state.runToFixpoint(allFactors = true) == null)
        state.undoLogging = true
        val root = state.mark()
        state.currentLevel = 1
        check(state.setIntMaxAsDecision(4, 1) && state.setIntMaxAsDecision(5, 1))

        assertNotNull(state.runToFixpoint(allFactors = false))
        ConflictReasonOracle.assertEntailed(problem, state, 0)

        state.undoTo(root)
        state.currentLevel = 1
        check(state.setIntMaxAsDecision(4, 1) && state.setIntAsDecision(0, 1))

        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(IntDomain(2, 2), state.intDomains[1])
    }

    @Test
    fun `incompatible bounds shared through count aliases should conflict`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = Array(6) { if (it < 2) IntDomain(1, 3) else IntDomain(0, 2) },
            factors = arrayOf<Factor>(
                GlobalCardinality(
                    intArrayOf(0, 1), longArrayOf(1, 1, 2, 2, 3, 3),
                    countVars = intArrayOf(2, 3, 2, 4, 3, 5), closed = true,
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        check(state.runToFixpoint(allFactors = true) == null)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.setIntAsDecision(4, 0) && state.setIntAsDecision(5, 1))

        assertNotNull(state.runToFixpoint(allFactors = false))
        ConflictReasonOracle.assertEntailed(problem, state, 0)
    }

    @Test
    fun `a count sibling should restore supported residual choices`() {
        val problem = denseVariableCountProblem()
        val session = PropagationSession(problem)
        val lastCount = problem.numIntVars - 1

        assertIs<PropagationResult.Implied>(session.pinIntAtLeast(lastCount, 1))
        assertEquals(IntDomain(3, 3), session.intDomain(0))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(lastCount, 0L))
        assertEquals(IntDomain(1, 2), session.intDomain(0))
    }

    @Test
    fun `retracting an interrupted count repair should preserve sibling supports`() {
        val problem = denseVariableCountProblem()
        val lastCount = problem.numIntVars - 1
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }
        while (state.rootFixpointPending) check(state.advanceRootFixpoint(ExecutionControl.Never) == null)
        state.undoLogging = true
        val root = state.mark()
        state.currentLevel = 1
        check(state.setIntMinAsDecision(lastCount, 1))
        state.beginSeedFixpoint().forEach { }
        var polls = 0

        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 2 }))
        assertTrue(state.rootFixpointPending)
        state.undoTo(root)
        state.currentLevel = 1
        check(state.setIntMaxAsDecision(lastCount, 0))

        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(IntDomain(1, 2), state.intDomains[0])
    }

    private fun denseVariableCountProblem(): Problem {
        val n = 18
        val m = 3
        val factor = GlobalCardinality(
            IntArray(n) { it }, LongArray(m) { it + 1L }, countVars = IntArray(m) { n + it }, closed = true,
        )
        val domains = Array(n + m) {
            when {
                it == 0 -> IntDomain(1, m.toLong())
                it < n -> IntDomain(1, 1)
                else -> IntDomain(0, n.toLong())
            }
        }
        return Problem(0, n + m, domains, arrayOf(factor))
    }

    @Test
    fun `wide cover exclusions should cite presence before and after atom creation`() {
        val session = PropagationSession(optionalClosedCover(longArrayOf(10, 9000)))
        val state = session.explanationState
        val early = listOf(session.equalityLit(0, 0L), session.equalityLit(0, 11L))
        val notPresent = Lit.make(0, false)

        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        val late = listOf(session.equalityLit(0, 12L), session.equalityLit(0, 10000L))

        for (equality in early + late) {
            assertEquals(false, session.litTruth(equality))
            val id = Lit.variable(equality) - 1
            assertEquals(listOf(notPresent), state.atomAntecedentsDerived(id)?.toList())
        }
    }

    @Test
    fun `wide cover bounds should cite presence and the missing cover values on their side`() {
        val session = PropagationSession(optionalClosedCover(longArrayOf(10, 20, 9000, 9010)))
        val state = session.explanationState
        val missingLow = session.equalityLit(0, 10L)
        val missingHigh = session.equalityLit(0, 9010L)
        val lower = state.atomVarGe(0, 20L) - 1

        assertIs<PropagationResult.Implied>(
            session.seed(Assumptions.None.withIntHole(0, 10L).withIntHole(0, 9010L)),
        )
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        val upper = state.atomVarLe(0, 9000L) - 1

        val notPresent = Lit.make(0, false)
        assertEquals(setOf(notPresent, missingLow), state.atomAntecedentsDerived(lower)?.toSet())
        assertEquals(setOf(notPresent, missingHigh), state.atomAntecedentsDerived(upper)?.toSet())
    }

    @Test
    fun `undo should restore wide cover exclusions for an absent sibling`() {
        val session = PropagationSession(optionalClosedCover(longArrayOf(9000, 10)))
        val early = session.equalityLit(0, 11L)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertEquals(10L, session.intDomain(0).min)
        assertEquals(9000L, session.intDomain(0).max)
        assertEquals(false, session.litTruth(early))
        val late = session.equalityLit(0, 12L)

        session.popLast()
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))

        assertNull(session.litTruth(early))
        assertNull(session.litTruth(late))
        assertIs<PropagationResult.Implied>(session.pinInt(0, 12L))
        assertEquals(true, session.litTruth(late))
    }

    @Test
    fun `an empty closed cover intersection should cite presence and only missing cover values`() {
        for (max in listOf(40L, 10000L)) {
            val problem = optionalClosedCover(longArrayOf(10, 20), max)
            val state = PropagationState(problem, Assumptions.None)
            state.undoLogging = true
            state.currentLevel = 1
            check(state.excludeIntValue(0, 10L) && state.excludeIntValue(0, 20L))
            state.currentLevel = 2
            check(state.pinBool(0, true))
            state.currentFactor = 0
            val propagator = state.factorAt(0)

            assertFalse(propagator.propagate(state, 0))

            assertEquals(
                setOf(Lit.make(0, false), Lit.make(state.atomVarEq(0, 10L), true),
                    Lit.make(state.atomVarEq(0, 20L), true)),
                propagator.conflictReason(state, 0)?.toSet(),
            )
        }
    }

    private fun optionalClosedCover(cover: LongArray, max: Long = 10000L): Problem = Problem(
        numBoolVars = 1,
        numIntVars = 1,
        intDomains = arrayOf(IntDomain(0, max)),
        factors = arrayOf<Factor>(
            GlobalCardinality(xs = intArrayOf(0), cover = cover, countLow = IntArray(cover.size),
                countHigh = IntArray(cover.size) { 1 }, closed = true, presents = intArrayOf(Lit.make(0, true))),
        ),
    )

    @Test
    fun `global cardinality reasons should cover saturated and overfull counts`() {
        val rng = Random(0x6CC0)
        repeat(2) { iter ->
            val n = 5
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = n,
                intDomains = Array(n) { IntDomain(0, 3) },
                factors = arrayOf<Factor>(
                    GlobalCardinality(
                        xs = IntArray(n) { it },
                        cover = longArrayOf(0, 1, 2, 3),
                        countLow = intArrayOf(0, 1, 0, 1),
                        countHigh = intArrayOf(2, 2, 2, 2),
                        closed = rng.nextBoolean(),
                    ),
                ),
            )
            val value = rng.nextInt(4).toLong()
            val members = (0 until n).shuffled(rng).take(if (iter % 2 == 0) 2 else 3)
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "gcc#$iter") { state ->
                members.all { state.setInt(it, value) }
            }

            assertEquals(if (iter % 2 == 0) Outcome.DEDUCTION else Outcome.CONFLICT, outcome)
        }
    }

    // The count bounds are not residual-reachable from the flow cut, yet the conflict depends on them.
    @Test
    fun `flow deficiency conflict should cite the count var demand bounds`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2)),
            factors = arrayOf<Factor>(
                GlobalCardinality(xs = intArrayOf(0, 1), cover = longArrayOf(1, 2), countVars = intArrayOf(2, 3)),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMin(2, 1)) { "count-1 demand failed" }
        state.currentLevel = 2
        check(state.tightenIntMin(3, 1)) { "count-2 demand failed" }
        state.currentLevel = 3
        check(state.tightenIntMax(1, 0)) { "x1 restriction failed" }

        assertFalse(problem.propagators[0].propagate(state, 0))
        val reason = problem.propagators[0].conflictReason(state, 0)
        assertNotNull(reason)
        val citedInts = buildSet {
            for (lit in reason) {
                val v = Lit.variable(lit)
                if (v >= problem.numBoolVars) add(state.atoms.intVar[v - problem.numBoolVars])
            }
        }
        assertTrue(2 in citedInts && 3 in citedInts, "$citedInts")
    }

    @Test
    fun `a flow prune should cite only the variables of the hall set it leaves`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 4) },
            factors = arrayOf<Factor>(
                GlobalCardinality(
                    xs = IntArray(5) { it },
                    cover = longArrayOf(0, 1, 2, 3, 4),
                    countLow = IntArray(5) { 0 },
                    countHigh = IntArray(5) { 1 },
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) && state.excludeIntValue(4, 3))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.reasonOf(state.intMinAntecedents[2])!!.map { lit ->
            val atom = Lit.variable(lit) - problem.numBoolVars
            Triple(state.atoms.intVar[atom], state.atoms.kind[atom], state.atoms.threshold[atom])
        }
        assertEquals(
            setOf(Triple(0, AtomKind.LE, 1L), Triple(1, AtomKind.LE, 1L), Triple(2, AtomKind.GE, 1L)),
            cited.toSet(),
        )
    }

    @Test
    fun `global cardinality deductions with count vars should be implied by their reasons under carved holes`() {
        val n = 4
        val openProblem = Problem(
            numBoolVars = 0,
            numIntVars = n + 2,
            intDomains = Array(n + 2) { if (it < n) IntDomain(0, 2) else IntDomain(0, n.toLong()) },
            factors = arrayOf<Factor>(
                GlobalCardinality(
                    xs = IntArray(n) { it },
                    cover = longArrayOf(0, 1),
                    countVars = intArrayOf(n, n + 1),
                    closed = false,
                ),
            ),
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(openProblem, "gcc-counts-open-deduction") { state ->
                state.setInt(0, 0) && state.setInt(1, 0) && state.tightenIntMax(n, 2)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(openProblem, "gcc-counts-open-conflict") { state ->
                state.setInt(0, 0) && state.setInt(1, 0) && state.setInt(2, 0) && state.tightenIntMax(n, 2)
            },
        )

        val closedProblem = Problem(
            numBoolVars = 0,
            numIntVars = n + 2,
            intDomains = Array(n + 2) { if (it < n) IntDomain(0, 2) else IntDomain(0, n.toLong()) },
            factors = arrayOf<Factor>(
                GlobalCardinality(
                    xs = IntArray(n) { it },
                    cover = longArrayOf(0, 1),
                    countVars = intArrayOf(n, n + 1),
                    closed = true,
                ),
            ),
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(closedProblem, "gcc-counts-closed-deduction") { state ->
                state.setInt(0, 0) && state.tightenIntMax(n, 1)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(closedProblem, "gcc-counts-closed-conflict") { state ->
                state.setInt(0, 0) && state.tightenIntMax(n, 1) && state.excludeIntValue(1, 1)
            },
        )
    }

    @Test
    fun `an open cover should accept narrowing a wide domain by its upper bound`() {
        val session = PropagationSession(
            Problem(
                numBoolVars = 0,
                numIntVars = 1,
                intDomains = arrayOf(IntDomain(1, 1_000_000_000_000L)),
                factors = arrayOf<Factor>(
                    GlobalCardinality(
                        xs = intArrayOf(0), cover = longArrayOf(1),
                        countLow = intArrayOf(0), countHigh = intArrayOf(1),
                    ),
                ),
            ),
        )

        assertIs<PropagationResult.Implied>(session.pinIntAtMost(0, 2))
        assertEquals(IntDomain(1, 2), session.intDomain(0))
    }

    @Test
    fun `counts after narrowing a wide domain should follow the sibling bounds after undo`() {
        val wide = IntDomain(1, 1_000_000_000_000L)
        val optional = IntDomain(0, 1)
        val session = PropagationSession(
            Problem(
                numBoolVars = 0,
                numIntVars = 3,
                intDomains = arrayOf(wide, optional, optional),
                factors = arrayOf<Factor>(
                    GlobalCardinality(xs = intArrayOf(0), cover = longArrayOf(1, 3), countVars = intArrayOf(1, 2)),
                ),
            ),
        )

        assertIs<PropagationResult.Implied>(session.pinIntAtMost(0, 2))
        assertEquals(optional, session.intDomain(1))
        assertEquals(IntDomain(0, 0), session.intDomain(2))
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(0, 1))
        assertEquals(IntDomain(1, 1), session.intDomain(1))

        session.popToLevel(0)
        assertEquals(wide, session.intDomain(0))
        assertEquals(optional, session.intDomain(1))
        assertEquals(optional, session.intDomain(2))

        assertIs<PropagationResult.Implied>(session.pinIntAtLeast(0, 3))
        assertEquals(IntDomain(0, 0), session.intDomain(1))
        assertEquals(optional, session.intDomain(2))
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(0, 3))
        assertEquals(IntDomain(1, 1), session.intDomain(2))
    }

    @Test
    fun `a dirty variable should update every counted occurrence in each sibling`() {
        val session = PropagationSession(
            Problem(
                numBoolVars = 0,
                numIntVars = 4,
                intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 2), IntDomain(0, 3), IntDomain(0, 3)),
                factors = arrayOf<Factor>(
                    GlobalCardinality(
                        xs = intArrayOf(0, 1, 1),
                        cover = longArrayOf(1, 2),
                        countVars = intArrayOf(2, 3),
                    ),
                ),
            ),
        )

        assertIs<PropagationResult.Implied>(session.pinInt(1, 0))
        assertEquals(IntDomain(0, 1), session.intDomain(2))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinInt(1, 1))
        assertEquals(IntDomain(2, 3), session.intDomain(2))
    }

    @Test
    fun `a root fire should initialize counts after undoing the first branch fire`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2)),
            factors = arrayOf<Factor>(
                GlobalCardinality(xs = intArrayOf(0), cover = longArrayOf(1, 2), countVars = intArrayOf(1, 2)),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        val root = state.mark()
        state.currentLevel = 1
        check(state.setIntAsDecision(0, 1))
        check(state.runToFixpoint(allFactors = true) == null)
        state.undoTo(root)

        assertNull(state.runToFixpoint(allFactors = true))

        assertEquals(IntDomain(0, 1), state.intDomains[1])
    }

    @Test
    fun `an open flow conflict should explain the restrictions that a sibling can undo`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(1, 3) },
            factors = arrayOf<Factor>(
                GlobalCardinality(
                    xs = intArrayOf(0, 1, 2),
                    cover = longArrayOf(1, 2),
                    countLow = intArrayOf(0, 0),
                    countHigh = intArrayOf(1, 1),
                    closed = false,
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        check(state.runToFixpoint(allFactors = true) == null)
        state.undoLogging = true
        val root = state.mark()
        check((0..2).all { state.setIntMaxAsDecision(it, 2) })

        assertNotNull(state.runToFixpoint(allFactors = false))
        ConflictReasonOracle.assertEntailed(problem, state, 0, "open flow cut")

        state.undoTo(root)
        check((0..2).all { state.setIntAsDecision(it, it + 1L) })

        assertNull(state.runToFixpoint(allFactors = false))
    }

    @Test
    fun `an open flow prune should explain the last outside hole in a mixed scope`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(
                IntDomain(1, 3),
                IntDomain(1, 3).excludeValue(2),
                IntDomain(1, 4).excludeValue(2),
            ),
            factors = arrayOf<Factor>(
                GlobalCardinality(
                    xs = intArrayOf(0, 1, 2),
                    cover = longArrayOf(1, 3, 4),
                    countLow = intArrayOf(0, 0, 0),
                    countHigh = intArrayOf(1, 1, 1),
                    closed = false,
                ),
            ),
        )

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "open flow prune") { state ->
            state.excludeIntValue(0, 2)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `an open flow prune should reuse a wide survivor premise and cite an earlier hole`() {
        val low = -2500L
        val high = 2500L
        val openPresence = Lit.make(0, true)
        val closedPresence = Lit.make(1, true)
        val cover = longArrayOf(low, high, high + 1)
        val session = PropagationSession(
            Problem(
                numBoolVars = 2,
                numIntVars = 3,
                intDomains = arrayOf(
                    IntDomain(low, high),
                    intDomainFromSurvivors(longArrayOf(low, high)),
                    intDomainFromSurvivors(cover),
                ),
                factors = arrayOf<Factor>(
                    GlobalCardinality(
                        xs = intArrayOf(0, 1, 2), cover = cover,
                        countLow = IntArray(3), countHigh = IntArray(3) { 1 },
                        presents = IntArray(3) { openPresence },
                    ),
                    GlobalCardinality(
                        xs = intArrayOf(0), cover = longArrayOf(low, 0, high),
                        countLow = IntArray(3), countHigh = IntArray(3) { 1 },
                        closed = true, presents = intArrayOf(closedPresence),
                    ),
                ),
            ),
        )
        val state = session.explanationState
        val missingOutside = session.equalityLit(0, 0)
        check(session.seed(Assumptions.None.withBool(0, true).withIntHole(0, 0)) is PropagationResult.Implied)

        assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        assertEquals(high + 1, session.intDomain(2).min)
        val reason = assertNotNull(state.reasonOf(state.intMinAntecedents[2]))
        assertEquals(
            setOf(Lit.negate(openPresence), Lit.negate(closedPresence), missingOutside,
                Lit.make(state.atomVarGe(2, high), false)),
            reason.toSet(),
        )

        session.popLast()
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertIs<PropagationResult.Implied>(session.pinInt(0, 1))
        assertIs<PropagationResult.Implied>(session.pinInt(2, low))
    }

    @Test
    fun `an open flow cut should keep a conservative edge for a wide scoped set without a membership premise`() {
        val low = -2500L
        val high = 2500L
        val survivors = longArrayOf(low, high)
        val cover = longArrayOf(low, high, high + 1)
        val session = PropagationSession(
            Problem(
                numBoolVars = 1,
                numIntVars = 3,
                intDomains = arrayOf(
                    IntDomain(low, high), intDomainFromSurvivors(survivors), intDomainFromSurvivors(cover),
                ),
                factors = arrayOf<Factor>(
                    GlobalCardinality(
                        xs = intArrayOf(0, 1, 2), cover = cover, countLow = IntArray(3),
                        countHigh = IntArray(3) { 1 }, presents = IntArray(3) { Lit.make(0, true) },
                    ),
                ),
            ),
        )
        val seed = PropagationResult.Implied(
            boolKeys = intArrayOf(0), boolValues = booleanArrayOf(true), intKeys = intArrayOf(),
            intValues = longArrayOf(), intSetKeys = intArrayOf(0), intSetOffsets = intArrayOf(0, 2),
            intSetValues = survivors,
        ).toAssumptions()

        assertIs<PropagationResult.Implied>(session.seed(seed))

        assertEquals(low, session.intDomain(2).min)
        assertIs<PropagationResult.Unsat>(session.pinInt(2, low))
        assertIs<PropagationResult.Implied>(session.pinInt(2, high + 1))
    }
}

package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.CpBranching
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class PhaseSavingTest {

    @Test
    fun `a propagated phase should survive backtracking`() {
        for (nativeSat in listOf(false, true)) {
            val problem = boolProblem(2, Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))))
            val native = PropagationSession(problem, nativeSat = nativeSat)
            val cp = CpSearchComponent(native, branching = CpBranching.None)
            val session = SearchSession(listOf(cp), atoms = SearchAtomRegistry(2))
            val selector = object : VariableSelector by InputOrder {
                override fun fresh(): VariableSelector = this
                override fun pick(session: PropagationSession, rng: Random): VarRef = VarRef.Bool(1)
            }
            val brancher = BacktrackBrancher(
                native,
                BacktrackParams(
                    randomSeed = 0L,
                    variableSelector = selector, valueSelector = IndomainMin, phaseSaving = true,
                ),
                null,
            )
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            session.popTo(0)

            val alternatives = brancher.nextBranch(session)

            assertEquals(SearchDecision.Bool(Lit.make(1, true)), alternatives?.first())
        }
    }

    private fun boolSession(numBools: Int): PropagationSession =
        PropagationSession(Problem(numBools, 0, emptyArray(), emptyList()))

    @Test
    fun `a captured int phase should be tried first`() {
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, 5)), emptyList()))
        session.pinInt(0, 3)
        val phase = PhaseSaving(0, 1, BacktrackParams(randomSeed = 0L, phaseSaving = true))
        phase.capture(VarRef.IntVar(0), session)
        assertEquals(listOf(3L, 1L, 5L), phase.applyPhase(VarRef.IntVar(0), sequenceOf(1, 3, 5)).toList())
    }

    @Test
    fun `captureTargetIfDeeper should snapshot only at a new maximum depth`() {
        val session = boolSession(1)
        session.pinBool(0, true)
        val phase = PhaseSaving(1, 0, BacktrackParams(randomSeed = 0L, targetPhasing = true))
        phase.captureTargetIfDeeper(session, trailSize = 3)
        session.pinBool(0, false)
        phase.captureTargetIfDeeper(session, trailSize = 1)
        assertEquals(listOf(1L, 0L), phase.applyPhase(VarRef.Bool(0), sequenceOf(0, 1)).toList())
    }

    @Test
    fun `rephase rotation into SOLUTION mode should prefer the incumbent phase`() {
        val params = BacktrackParams(randomSeed = 0L, targetPhasing = true, solutionPhasing = true, rephaseInterval = 1)
        val phase = PhaseSaving(1, 0, params)
        phase.onSolution(Sample(booleanArrayOf(true), longArrayOf()))
        phase.onConflictTick()
        assertEquals(listOf(1L, 0L), phase.applyPhase(VarRef.Bool(0), sequenceOf(0, 1)).toList())
    }

    @Test
    fun `onConflictTick should rotate the polarity source off TARGET after the rephase interval`() {
        val session = boolSession(1)
        session.pinBool(0, true)
        val phase = PhaseSaving(1, 0, BacktrackParams(randomSeed = 0L, targetPhasing = true, rephaseInterval = 2))
        phase.captureTargetIfDeeper(session, trailSize = 1)
        assertEquals(listOf(1L, 0L), phase.applyPhase(VarRef.Bool(0), sequenceOf(0, 1)).toList())
        phase.onConflictTick()
        phase.onConflictTick()
        assertEquals(listOf(0L, 1L), phase.applyPhase(VarRef.Bool(0), sequenceOf(0, 1)).toList())
    }

    @Test
    fun `rephase rotation should reset the target depth threshold`() {
        val session = boolSession(1)
        session.pinBool(0, true)
        val phase = PhaseSaving(1, 0, BacktrackParams(randomSeed = 0L, targetPhasing = true, rephaseInterval = 1))
        phase.captureTargetIfDeeper(session, trailSize = 10)

        repeat(RephaseMode.entries.size) { phase.onConflictTick() }
        session.popLast()
        session.pinBool(0, false)
        phase.captureTargetIfDeeper(session, trailSize = 2)

        assertEquals(listOf(0L, 1L), phase.applyPhase(VarRef.Bool(0), sequenceOf(1, 0)).toList())
    }

    @Test
    fun `target phasing should compare assigned trail size rather than decision level`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, false))),
        )
        val native = PropagationSession(problem, nativeSat = true)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val session = SearchSession(listOf(cp), atoms = SearchAtomRegistry(4))
        val selector = object : VariableSelector by InputOrder {
            override fun fresh(): VariableSelector = this
            override fun pick(session: PropagationSession, rng: Random): VarRef = VarRef.Bool(1)
        }
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = selector,
                valueSelector = IndomainMin,
                phaseSaving = true,
                targetPhasing = true,
            ),
            null,
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
        brancher.onConflict(null)
        session.popTo(0)

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        brancher.onConflict(null)
        session.popTo(0)

        assertEquals(SearchDecision.Bool(Lit.make(1, false)), brancher.nextBranch(session)?.first())
    }

    @Test
    fun `phase saving should keep saved values across a backtrack`() {
        val problem = boolProblem(3)
        val params = BacktrackParams(
            randomSeed = 0L,
            phaseSaving = true,
            variableSelector = InputOrder,
            valueSelector = IndomainMin,
        )
        val samples = BacktrackSolver(problem.bake()).enumerate(params).take(2).toList()
        assertEquals(2, samples.size)
        assertEquals(listOf(false, false, false), samples[0].bools.toList())
        assertEquals(listOf(false, false, true), samples[1].bools.toList())
    }

    @Test
    fun `native pure boolean backtrack should save phases and keep assigned count exact`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
        )
        val native = PropagationSession(problem, nativeSat = true)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val session = SearchSession(listOf(cp), atoms = SearchAtomRegistry(4))
        val selector = object : VariableSelector by InputOrder {
            override fun fresh(): VariableSelector = this
            override fun pick(session: PropagationSession, rng: Random): VarRef = VarRef.Bool(2)
        }
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = selector,
                valueSelector = IndomainMin,
                phaseSaving = true,
            ),
            null,
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertEquals(0, native.explanationState.assignments.assignedCount)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertEquals(3, native.explanationState.assignments.assignedCount)

        session.popTo(0)

        assertEquals(0, native.explanationState.assignments.assignedCount)
        assertEquals(SearchDecision.Bool(Lit.make(2, true)), brancher.nextBranch(session)?.first())
    }

    @Test
    fun `solution guided value should take precedence over a stale saved phase`() {
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, 5)), emptyList()))
        val brancher = BacktrackBrancher(
            session,
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = InputOrder,
                valueSelector = SolutionGuided(IndomainMin),
                phaseSaving = true,
            ),
            null,
        )
        val context = SearchSession(emptyList())

        session.pinInt(0, 4)
        session.popLast()
        assertEquals(SearchDecision.IntAtMost(0, 4), brancher.nextBranch(context)?.first())

        brancher.onSolution(Sample(BooleanArray(0), longArrayOf(2)))
        assertEquals(SearchDecision.IntAtMost(0, 2), brancher.nextBranch(context)?.first())

        session.pinIntAtLeast(0, 3)
        assertEquals(SearchDecision.IntAtMost(0, 4), brancher.nextBranch(context)?.first())
    }
}

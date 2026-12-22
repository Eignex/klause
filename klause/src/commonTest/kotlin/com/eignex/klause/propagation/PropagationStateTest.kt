package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.values
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PropagationStateTest {
    private fun state(domains: Array<IntDomain>): PropagationState {
        val p = Problem(
            numBoolVars = 0,
            numIntVars = domains.size,
            intDomains = domains,
            factors = emptyArray(),
        )
        return PropagationState(p, Assumptions.None)
    }

    @Test
    fun `public Boolean metadata should remain live through pinning and undo`() {
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause))
        for (native in listOf(false, true)) {
            val state = PropagationState(problem, Assumptions.None, nativeSat = native)
            state.undoLogging = true
            assertTrue(state.pinBoolAsDecision(0, false))
            val mark = state.mark()
            val levels = state.boolLevel
            val factors = state.boolReason
            val premises = state.boolAntecedents

            assertNull(state.runToFixpoint(allFactors = false))

            assertEquals(1, levels[1])
            assertEquals(0, factors[1])
            val antecedents = intArrayOf(Lit.make(0, true))
            premises[1] = antecedents
            assertContentEquals(antecedents, state.booleanReasons.antecedentsAt(1))
            levels[1] = 2
            assertEquals(2, state.booleanReasons.levelAt(1))
            factors[1] = -1
            assertEquals(-1, state.booleanReasons.factorAt(1))
            state.undoTo(mark)
            assertEquals(-1, levels[1])
            assertNull(premises[1])
            assertEquals(1, levels[0])
        }
    }

    @Test
    fun `undo listeners should observe a forced pin before and after its reason is cleared`() {
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause))
        for (native in listOf(false, true)) {
            val state = PropagationState(problem, Assumptions.None, nativeSat = native)
            state.undoLogging = true
            assertTrue(state.pinBoolAsDecision(0, false))
            val mark = state.mark()
            assertNull(state.runToFixpoint(allFactors = false))
            val seen = mutableListOf<Pair<Boolean?, Int>>()
            state.retractingListener = { v -> seen.add(state.boolValues[v] to state.booleanReasons.factorAt(v)) }
            state.unassignListener = { v -> seen.add(state.boolValues[v] to state.booleanReasons.factorAt(v)) }

            state.undoTo(mark)

            assertEquals(listOf(true to 0, null to -1), seen)
            assertEquals(false, state.boolValues[0])
        }
    }

    @Test
    fun `unseeded root levels should distinguish forced and open variables`() {
        val clause = Clause(intArrayOf(Lit.make(0, false)))
        val projection = PropagationProblem(Problem(2, 0, emptyArray(), listOf(clause)))
        val state = PropagationState.root(projection, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))

        assertEquals(0, state.booleanReasons.levelAt(0))
        assertEquals(0, state.booleanReasons.factorAt(0))
        assertEquals(-1, state.booleanReasons.levelAt(1))
    }

    @Test
    fun `direct Boolean writes should replace and clear both literal polarities`() {
        val state = PropagationState(Problem(1, 0, emptyArray(), emptyArray()), Assumptions.None)
        val positive = Lit.make(0, true)
        val negative = Lit.make(0, false)

        for (value in listOf(true, false, null)) {
            state.boolValues[0] = value

            assertEquals(value, state.boolValues[0])
            assertEquals(value != null, state.boolAssignedAt(0))
            if (value != null) assertEquals(value, state.boolValueAt(0))
            assertEquals(value, state.litTruth(positive))
            assertEquals(value?.not(), state.litTruth(negative))
            assertEquals(value == true, state.litTrue(positive))
            assertEquals(value == false, state.litFalse(positive))
        }
    }

    @Test
    fun `a conflicting Boolean pin should preserve the first value until undo`() {
        val state = PropagationState(Problem(2, 0, emptyArray(), emptyArray()), Assumptions.None)
        state.undoLogging = true
        assertTrue(state.pinBool(0, false))
        val mark = state.mark()
        assertTrue(state.pinLit(Lit.make(1, true)))

        assertFalse(state.pinBool(1, false))
        assertEquals(true, state.boolValues[1])
        state.undoTo(mark)

        assertEquals(false, state.boolValues[0])
        assertNull(state.boolValues[1])
        assertTrue(state.pinBool(1, false))
        assertEquals(false, state.boolValues[1])
    }

    @Test
    fun `clause propagation should see cleared direct writes and retracted implications`() {
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause))
        val mixed = MixedClausePreparation()
        val projection = PropagationProblem.preparation(problem, mixedClauses = mixed)
            .asSequence().filterNotNull().first()
        val states = listOf(
            PropagationState(problem, Assumptions.None),
            PropagationState(problem, Assumptions.None, nativeSat = true),
            PropagationState.preparation(projection, false, mixed).asSequence().filterNotNull().first(),
        )
        for (state in states) {
            state.boolValues[1] = false
            state.boolValues[1] = null
            state.undoLogging = true
            val mark = state.mark()

            for (v in 0..1) {
                assertTrue(state.pinBool(v, false))
                assertNull(state.runToFixpoint(allFactors = false))
                assertEquals(true, state.boolValues[1 - v])
                state.undoTo(mark)
            }
        }
    }

    @Test
    fun `excludeIntValue of an interior value should create a sparse domain`() {
        val s = state(arrayOf(IntDomain(1, 5)))
        assertTrue(s.excludeIntValue(0, 3))
        val d = s.intDomains[0]
        assertEquals(1, d.min)
        assertEquals(5, d.max)
        assertEquals(4, d.values.size)
        assertFalse(3 in d)
        assertTrue(2 in d)
        assertTrue(4 in d)
    }

    @Test
    fun `excludeIntValue emptying a singleton domain should conflict`() {
        val s = state(arrayOf(IntDomain(5, 5)))
        assertFalse(s.excludeIntValue(0, 5))
    }

    @Test
    fun `tightenIntMin past holes should preserve the sparse representation`() {
        val s = state(arrayOf(IntDomain(1, 5)))
        assertTrue(s.excludeIntValue(0, 3)) // domain = {1, 2, 4, 5}
        assertTrue(s.tightenIntMin(0, 2))
        val d = s.intDomains[0]
        assertEquals(2, d.min)
        assertEquals(5, d.max)
        assertEquals(3, d.values.size)
        assertFalse(3 in d)
        assertTrue(2 in d)
        assertTrue(4 in d)
    }

    @Test
    fun `tightenIntMax through holes should land past them`() {
        val s = state(arrayOf(IntDomain(1, 5)))
        assertTrue(s.excludeIntValue(0, 3))
        assertTrue(s.tightenIntMax(0, 3)) // 3 itself is a hole; lands at 2.
        val d = s.intDomains[0]
        assertEquals(1, d.min)
        assertEquals(2, d.max)
        assertEquals(2, d.values.size)
    }

    private fun freshState(numVars: Int, hi: Int): PropagationState {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = numVars,
            intDomains = Array(numVars) { IntDomain(0, hi.toLong()) },
            factors = arrayOf<Factor>(),
        )
        return PropagationState(problem, Assumptions.None).also { it.undoLogging = true }
    }

    private fun materializeAllAtoms(s: PropagationState, numVars: Int, hi: Int) {
        for (v in 0 until numVars) {
            for (k in 0..hi) {
                s.atomVarGe(v, k.toLong())
                s.atomVarLe(v, k.toLong())
                s.atomVarEq(v, k.toLong())
            }
        }
    }

    private fun enterLevel(s: PropagationState, v: Int) {
        s.levelToDecisionVar.add(s.problem.numBoolVars + v)
        s.currentLevel = s.levelToDecisionVar.size
        s.currentFactor = 0
    }

    private fun assertStatesEquivalent(seq: PropagationState, batch: PropagationState, where: String) {
        assertEquals(seq.intDomains[0], batch.intDomains[0], "domain mismatch at $where")
        assertEquals(seq.atoms.intVar.size, batch.atoms.intVar.size)
        for (id in 0 until seq.atoms.intVar.size) {
            assertEquals(
                seq.atomCurrentTruth(id),
                batch.atomCurrentTruth(id),
                "atom truth mismatch at $where: id=$id kind=${seq.atoms.kind[id]} k=${seq.atoms.threshold[id]} " +
                    "seqDom=${seq.intDomains[0]} batchDom=${batch.intDomains[0]}",
            )
            assertEquals(
                seq.atoms.lvl[id],
                batch.atoms.lvl[id],
                "atom level mismatch at $where: id=$id kind=${seq.atoms.kind[id]} k=${seq.atoms.threshold[id]}",
            )
        }
    }

    @Test
    fun `interior batch exclusions should keep per-value reasons for early and late atoms`() {
        val s = freshState(2, 9)
        enterLevel(s, 1)
        check(s.tightenIntMax(1, 4))
        val firstReason = intArrayOf(Lit.make(s.atomVarLe(1, 4), false))
        val secondReason = intArrayOf(Lit.make(s.atomVarLe(1, 5), false))
        val first = s.atomVarEq(0, 1)
        val second = s.atomVarEq(0, 3)
        val mark = s.mark()
        val before = s.undo.size

        assertTrue(
            s.excludeInteriorIntValues(0, longArrayOf(1, 3, 5)) { value ->
                if (value == 3L) secondReason else firstReason
            },
        )

        val late = s.atomVarEq(0, 5)
        assertEquals(firstReason.toList(), assertNotNull(s.atomAntecedentsDerived(first)).toList())
        assertEquals(secondReason.toList(), assertNotNull(s.atomAntecedentsDerived(second)).toList())
        assertEquals(firstReason.toList(), assertNotNull(s.atomAntecedentsDerived(late)).toList())
        assertTrue(s.inDomainAt(0, 3, before))
        s.undoTo(mark)
        for (value in longArrayOf(1, 3, 5)) {
            assertTrue(value in s.intDomains[0])
            assertFalse(s.holeHistHas(0, value))
        }
    }

    @Test
    fun `batch exclude should reach the same state as sequential excludes`() {
        val hi = 14
        for (values in listOf(
            longArrayOf(),
            longArrayOf(3, 7, 8),
            longArrayOf(0, 1, 2, 5),
            longArrayOf(12, 13, 14),
            longArrayOf(0, 6, 14),
            LongArray(hi) { it.toLong() },
        )) {
            val seq = freshState(1, hi)
            materializeAllAtoms(seq, 1, hi)
            enterLevel(seq, 0)
            for (v in values) seq.excludeIntValue(0, v)

            val batch = freshState(1, hi)
            materializeAllAtoms(batch, 1, hi)
            enterLevel(batch, 0)
            batch.excludeIntValues(0, values, null)

            assertStatesEquivalent(seq, batch, "values=${values.toList()}")
        }
    }

    @Test
    fun `batch exclude of every remaining value should report a conflict`() {
        val s = freshState(1, 4)
        materializeAllAtoms(s, 1, 4)
        enterLevel(s, 0)
        assertEquals(false, s.excludeIntValues(0, longArrayOf(0, 1, 2, 3, 4), null))
    }

    @Test
    fun `batch exclude should keep atom truth consistent across push and pop`() {
        val numVars = 3
        val hi = 9
        val rng = Random(0x5eed5)
        val s = freshState(numVars, hi)
        materializeAllAtoms(s, numVars, hi)
        val marks = ArrayDeque<PropagationState.LevelMark>()
        marks.addLast(s.mark())
        repeat(30) { step ->
            val pop = marks.size > 1 && rng.nextInt(3) == 0
            if (pop) {
                val target = rng.nextInt(0, marks.size - 1)
                while (marks.size > target + 1) marks.removeLast()
                s.undoTo(marks.last())
            } else {
                val v = rng.nextInt(numVars)
                val d = s.intDomains[v]
                if (d.min != d.max) {
                    enterLevel(s, v)
                    val picked = mutableSetOf<Long>()
                    val live = ArrayList<Long>()
                    d.values.forEach { live.add(it) }
                    val take = rng.nextInt(1, live.size)
                    repeat(take) { picked.add(live[rng.nextInt(live.size)]) }
                    if (picked.size >= live.size) picked.remove(picked.first())
                    val values = picked.toLongArray().also { it.sort() }
                    if (s.excludeIntValues(v, values, null)) marks.addLast(s.mark())
                }
            }
            for (id in 0 until s.atoms.intVar.size) {
                val v = s.atoms.intVar[id]
                assertEquals(
                    s.atomTruthOf(v, s.atoms.kind[id], s.atoms.threshold[id]),
                    s.atomCurrentTruth(id),
                    "step=$step atom=$id",
                )
            }
        }
    }

    // One static factor so learned-clause ids start above 0.
    private fun emptyState(numBool: Int): PropagationState {
        val p = Problem(
            numBoolVars = numBool,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(Clause(intArrayOf(Lit.make(0, true)))),
        )
        return PropagationState(p, Assumptions.None)
    }

    @Test
    fun `noteLearnedUse should mark the clause used until cleared`() {
        val s = emptyState(3)
        val fid = s.addLearnedClause(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))), lbd = 4)
        val idx = fid - s.problem.numFactors
        s.noteLearnedUse(fid)
        assertTrue(s.learnedClauseUsedSinceReduction(idx))
        s.clearLearnedClauseUsed(idx)
        assertFalse(s.learnedClauseUsedSinceReduction(idx))
        s.noteLearnedUse(0)
        assertFalse(s.learnedClauseUsedSinceReduction(idx))
    }

    @Test
    fun `forget should compact tier and used flags in lockstep with surviving clauses`() {
        val s = emptyState(4)
        val f0 = s.addLearnedClause(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))), lbd = 2)
        val f1 = s.addLearnedClause(Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))), lbd = 5)
        val f2 = s.addLearnedClause(Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))), lbd = 9)
        val base = s.problem.numFactors
        s.setLearnedClauseTier(f0 - base, ClauseTier.CORE)
        s.setLearnedClauseTier(f1 - base, ClauseTier.MID)
        s.setLearnedClauseTier(f2 - base, ClauseTier.LOCAL)
        s.noteLearnedUse(f2)

        s.forgetLearnedClauses { idx, _ -> idx != 1 }

        assertEquals(2, s.learnedClauses.size)
        assertEquals(ClauseTier.CORE, s.learnedClauseTier(0))
        assertFalse(s.learnedClauseUsedSinceReduction(0))
        assertEquals(ClauseTier.LOCAL, s.learnedClauseTier(1))
        assertTrue(s.learnedClauseUsedSinceReduction(1))
    }

    private fun state(): PropagationState {
        val p = Problem(
            numBoolVars = 4,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 4)),
            // Two static factors so learned-clause ids start at numFactors = 2.
            factors = arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(1, true))),
            ),
        )
        return PropagationState(p, Assumptions.None)
    }

    @Test
    fun `forget should retain referenced reasons and remap their factor ids`() {
        val s = state()
        val base = s.problem.numFactors // 2
        val fids = IntArray(4) { i ->
            s.addLearnedClause(Clause(intArrayOf(Lit.make(0, true), Lit.make((i % 4), false))), lbd = 2)
        }
        s.boolReason[0] = fids[3]
        s.boolReason[1] = fids[2]
        s.intMinReason[0] = fids[3]
        s.intMaxReason[0] = fids[2]
        s.boolReason[2] = 0

        s.forgetLearnedClauses { idx, _ -> idx == 0 || idx == 3 }

        assertEquals(base + 2, s.boolReason[0])
        assertEquals(base + 1, s.boolReason[1])
        assertEquals(base + 2, s.intMinReason[0])
        assertEquals(base + 1, s.intMaxReason[0])
        assertEquals(0, s.boolReason[2])

        s.factorAt(s.boolReason[0])
        s.factorAt(s.intMinReason[0])
    }

    private fun scan(s: PropagationSession, weights: LongArray): Long {
        var total = 0L
        for (b in weights.indices) {
            val v = s.boolValue(b)
            total += when {
                v == true -> weights[b]
                v == false -> 0L
                weights[b] < 0L -> weights[b]
                else -> 0L
            }
        }
        return total
    }

    @Test
    fun `the incremental bound should match the full scan across pins and backtracks`() {
        val weights = longArrayOf(5, -3, 2, -7, 4)
        val p = Problem(
            numBoolVars = 5,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true)))),
        )
        val s = PropagationSession(p)
        s.seed(Assumptions.None)
        assertTrue(s.installObjectiveBoolBound(weights))

        s.pinBool(0, true)
        assertEquals(scan(s, weights), s.objectiveBoolLowerBound(), "after a propagating pin")
        s.pinBool(3, true)
        s.popToLevel(1)
        assertEquals(scan(s, weights), s.objectiveBoolLowerBound(), "after backtrack")
        s.pinBool(3, false)
        assertEquals(scan(s, weights), s.objectiveBoolLowerBound(), "after redescend to a new value")
        s.popToLevel(0)
        assertEquals(weights.filter { it < 0L }.sum(), s.objectiveBoolLowerBound(), "back at root")
    }

    private class AtomPinCase(
        val label: String,
        val atom: (PropagationState) -> Int,
        val positive: Boolean,
        val target: (PropagationState, Int) -> List<Int>,
    )

    @Test
    fun `pinning an integer atom without antecedents should cite it on the moved bounds`() {
        val cases = listOf(
            AtomPinCase("eq true", { it.atomVarEq(0, 3) }, true, { s, _ ->
                listOf(s.atomVarGe(0, 3), s.atomVarLe(0, 3))
            }),
            AtomPinCase("eq false at min", { it.atomVarEq(0, 0) }, false, { s, _ -> listOf(s.atomVarGe(0, 1)) }),
            AtomPinCase("eq false at max", { it.atomVarEq(0, 5) }, false, { s, _ -> listOf(s.atomVarLe(0, 4)) }),
            AtomPinCase("ge false", { it.atomVarGe(0, 3) }, false, { s, _ -> listOf(s.atomVarLe(0, 2)) }),
            AtomPinCase("le false", { it.atomVarLe(0, 2) }, false, { s, _ -> listOf(s.atomVarGe(0, 3)) }),
            AtomPinCase("ge true", { it.atomVarGe(0, 3) }, true, { s, _ -> listOf(s.atomVarLe(0, 2)) }),
            AtomPinCase("le true", { it.atomVarLe(0, 2) }, true, { s, _ -> listOf(s.atomVarGe(0, 3)) }),
        )
        for (case in cases) {
            val s = state(arrayOf(IntDomain(0, 5)))
            s.undoLogging = true
            s.levelToDecisionVar.add(0)
            s.currentLevel = 1
            val atom = case.atom(s)
            val moved = case.target(s, atom)
            assertTrue(s.pinLit(Lit.make(atom, case.positive), antecedents = null), case.label)

            assertNull(s.atomAntecedentsDerived(s.atomIdOf(atom)), case.label)
            for (bound in moved) {
                assertContentEquals(
                    intArrayOf(Lit.make(atom, !case.positive)),
                    s.atomAntecedentsDerived(s.atomIdOf(bound)),
                    case.label,
                )
            }
        }
    }

    @Test
    fun `a conflict across an atom pinned without antecedents should learn an asserting clause`() {
        val cases = listOf(
            AtomPinCase("eq true", { it.atomVarEq(0, 3) }, true, { s, _ ->
                listOf(Lit.make(s.atomVarGe(0, 3), false), Lit.make(s.atomVarLe(0, 3), false))
            }),
            AtomPinCase("eq false at min", { it.atomVarEq(0, 0) }, false, { s, atom ->
                listOf(Lit.make(atom, true), Lit.make(s.atomVarGe(0, 1), false))
            }),
            AtomPinCase("eq false at max", { it.atomVarEq(0, 5) }, false, { s, atom ->
                listOf(Lit.make(atom, true), Lit.make(s.atomVarLe(0, 4), false))
            }),
            AtomPinCase("ge false", { it.atomVarGe(0, 3) }, false, { s, atom ->
                listOf(Lit.make(atom, true), Lit.make(s.atomVarLe(0, 2), false))
            }),
            AtomPinCase("le false", { it.atomVarLe(0, 2) }, false, { s, atom ->
                listOf(Lit.make(atom, true), Lit.make(s.atomVarGe(0, 3), false))
            }),
        )
        for (case in cases) {
            val s = state(arrayOf(IntDomain(0, 5)))
            s.undoLogging = true
            s.levelToDecisionVar.add(0)
            s.currentLevel = 1
            val atom = case.atom(s)
            assertTrue(s.pinLit(Lit.make(atom, case.positive), antecedents = null), case.label)

            val result = s.conflictAnalyzer.analyzeConflictClause(case.target(s, atom).toIntArray())

            val learned = result as ConflictAnalyzer.AnalysisResult.Learned
            assertTrue(learned.asserting, case.label)
            assertEquals(0, learned.backjumpLevel, case.label)
            assertContentEquals(intArrayOf(Lit.make(atom, !case.positive)), learned.literals, case.label)
        }
    }

    @Test
    fun `excluding an interior integer atom without antecedents should leave the hole unexplained`() {
        val s = state(arrayOf(IntDomain(0, 5)))
        s.undoLogging = true
        s.levelToDecisionVar.add(0)
        s.currentLevel = 1
        val atom = s.atomVarEq(0, 3)

        assertTrue(s.pinLit(Lit.make(atom, false), antecedents = null))

        assertNull(s.atomAntecedentsDerived(s.atomIdOf(atom)))
        assertNull(s.holeReasonFor(0, 3))
    }
}

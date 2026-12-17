package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.json.ProblemJson
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.Mutex
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNotSame
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PropagationPreparationTest {
    @Test
    fun `a ready source watch seed should reduce staged preparation work`() {
        val source = seedBorrowingSource()
        val shared = assertNotNull(PropagationProblem.forNativeWorkers(source))
        val cold = prepareWithNativeWatchProjection(source, shared)
        assertNull(shared.readyNativeWatchSeed(source))
        shared.nativeWatchSeed()

        val borrowed = prepareWithNativeWatchProjection(source, shared)

        assertTrue(borrowed.work < cold.work)
        assertEquals(1L, borrowed.preparationStatistics()["propagationBorrowedWatchSeeds"])
        borrowed.pinBool(0, false)
        assertEquals(true, borrowed.boolValue(1))
        assertNull(cold.boolValue(1))
    }

    @Test
    fun `a staged query should reject a seed owned by a different source`() {
        val original = seedBorrowingSource()
        val shared = assertNotNull(PropagationProblem.forNativeWorkers(original))
        shared.nativeWatchSeed()

        val prepared = prepareWithNativeWatchProjection(seedBorrowingSource(), shared)

        assertNull(prepared.preparationStatistics()["propagationBorrowedWatchSeeds"])
    }

    private fun seedBorrowingSource(): BakedProblem =
        Problem(2, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))).bake()

    private fun prepareWithNativeWatchProjection(problem: Problem, shared: PropagationProblem): PropagationSession {
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, true,
            allowMixedClauseWatches = true, nativeWatchProjection = shared)
        return assertNotNull((1..1000).firstNotNullOfOrNull { preparation.advance() })
    }

    @Test
    fun `a false lower bound should wake for a true signed term only`() {
        val session = lowerBoundMixedSession(selector = false)
        val before = session.learnedLifecycle()["factorOtherFires"]

        session.pinBool(0, false)

        assertEquals(before, session.learnedLifecycle()["factorOtherFires"])
        val implied = assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(false, implied.boolValueOrNull(2))
        assertEquals(2, session.explanationState.boolLevelAt(2))
        assertContentEquals(
            intArrayOf(Lit.make(3, true), Lit.make(1, true)),
            session.explanationState.boolAntecedentsAt(2),
        )

        session.popLast()
        assertNull(session.boolValue(2))
    }

    @Test
    fun `false inputs should still force an open lower bound selector`() {
        val session = lowerBoundMixedSession(selector = null)
        session.pinBool(0, false)

        val implied = assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        assertEquals(false, implied.boolValueOrNull(3))
    }

    @Test
    fun `a true lower bound selector should still wake for a false input`() {
        val session = lowerBoundMixedSession(selector = true)

        val implied = assertIs<PropagationResult.Implied>(session.pinBool(0, false))

        assertEquals(false, implied.boolValueOrNull(1))
        assertEquals(true, implied.boolValueOrNull(2))
    }

    private fun lowerBoundMixedSession(selector: Boolean?): PropagationSession {
        val factors = buildList<Factor> {
            add(ReifiedCardinality(3, intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, true)), 2, 3))
            add(Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true))))
            if (selector != null) add(Clause(intArrayOf(Lit.make(3, selector))))
        }
        val preparation = PropagationPreparation(Problem(6, 0, emptyArray(), factors), ExecutionControl.Never, 0, true,
            attribution = true, allowMixedClauseWatches = true)
        return assertNotNull((1..1000).firstNotNullOfOrNull { preparation.advance() })
    }

    @Test
    fun `workers sharing occurrence indexes should keep independent domains`() {
        val problem = Problem(
            2,
            1,
            arrayOf(IntDomain(0, 10)),
            arrayOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
            ),
        )
        val shared = SharedPropagationIndexes(problem, Mutex(false))
        val first = PropagationPreparation(problem, ExecutionControl.Never, 0, false, sharedIndexes = shared)
        val second = PropagationPreparation(problem, ExecutionControl.Never, 0, false, sharedIndexes = shared)

        assertNull(first.advance())
        val one = assertNotNull((1..1000).firstNotNullOfOrNull { first.advance() })
        val two = assertNotNull((1..1000).firstNotNullOfOrNull { second.advance() })
        one.pinInt(0, 2)

        assertSame(one.projection.boolOccurrences[0], two.projection.boolOccurrences[0])
        assertNotSame(one.projection.propagators[0], two.projection.propagators[0])
        assertEquals(IntDomain(2, 2), one.intDomain(0))
        assertEquals(IntDomain(0, 3), two.intDomain(0))
    }

    @Test
    fun `mixed watch preparation should report work before the state is ready`() {
        val preparation = PropagationPreparation(
            mixedBooleanProblem(), ExecutionControl.Never, 0, true, allowMixedClauseWatches = true,
        )

        assertNull(preparation.advance())
        val visits = preparation.work
        val session = assertNotNull((1..1000).firstNotNullOfOrNull { preparation.advance() })

        assertTrue(visits > 0L)
        assertTrue(session.work > visits)
    }

    @Test
    fun `mixed clauses and cardinality should propagate in both directions after rollback`() {
        val preparation = PropagationPreparation(
            mixedBooleanProblem(), ExecutionControl.Never, 0, true, allowMixedClauseWatches = true,
        )
        val session = assertNotNull((1..1000).firstNotNullOfOrNull { preparation.advance() })

        val forward = assertIs<PropagationResult.Implied>(session.pinBool(0, true))

        assertEquals(1L, session.preparationStatistics()["propagationMixedClauseSessions"])
        assertEquals(true, forward.boolValueOrNull(1))
        assertEquals(false, forward.boolValueOrNull(2))
        assertEquals(true, forward.boolValueOrNull(3))
        assertEquals(listOf(0, 1, 2), (1..3).map(session.explanationState::boolReasonAt))

        session.popLast()
        val reverse = assertIs<PropagationResult.Implied>(session.pinBool(3, false))

        assertEquals(true, reverse.boolValueOrNull(2))
        assertEquals(false, reverse.boolValueOrNull(1))
        assertEquals(false, reverse.boolValueOrNull(0))
        assertEquals(listOf(0, 1, 2), (0..2).map(session.explanationState::boolReasonAt))
    }

    @Test
    fun `a paused mixed seed should finish downstream deductions when resumed`() {
        val chainLength = 320
        val factors = Array<Factor>(chainLength + 2) { fid ->
            when (fid) {
                chainLength -> ReifiedCardinality(
                    chainLength + 2,
                    intArrayOf(Lit.make(chainLength, true), Lit.make(chainLength + 1, true)),
                    min = 1,
                    max = 1,
                )
                chainLength + 1 -> Clause(intArrayOf(Lit.make(chainLength + 2, true)))
                else -> Clause(intArrayOf(Lit.make(fid, false), Lit.make(fid + 1, true)))
            }
        }
        val problem = Problem(chainLength + 3, 0, emptyArray(), factors)
        var stop: () -> Boolean = { false }
        val preparation = PropagationPreparation(
            problem, ExecutionControl { stop() }, 0, true, allowMixedClauseWatches = true,
        )
        val session = assertNotNull((1..1000).firstNotNullOfOrNull { preparation.advance() })
        val seed = session.prepareSeed(Assumptions(bools = mapOf(0 to true)))
        stop = { session.boolValue(10) == true }

        assertNull(seed.next())
        assertEquals(true, session.boolValue(10))
        assertNull(session.boolValue(chainLength))
        stop = { false }

        assertIs<PropagationResult.Implied>(seed.asSequence().filterNotNull().last())
        assertEquals(false, session.boolValue(chainLength + 1))
        assertFalse(session.fixpointCancelled)
    }

    @Test
    fun `mixed sessions should preserve the origins of learned clauses and pseudo Boolean rows`() {
        val problem = Problem(8, 0, emptyArray(), mixedBooleanProblem().factors)
        val preparation = PropagationPreparation(
            problem, ExecutionControl.Never, 0, true, allowMixedClauseWatches = true,
        )
        val session = assertNotNull((1..1000).firstNotNullOfOrNull { preparation.advance() })
        session.addLearnedPb(longArrayOf(2L, 1L, 1L), intArrayOf(Lit.make(0, false), Lit.make(5, true),
            Lit.make(6, true)), degree = 2L, lbd = 2)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(6, false), Lit.make(7, true))), lbd = 2)

        val deductions = assertIs<PropagationResult.Implied>(session.pinBool(0, true))

        assertEquals(true, deductions.boolValueOrNull(7))
        assertEquals(listOf(problem.numFactors, problem.numFactors, problem.numFactors + 1),
            (5..7).map(session.explanationState::boolReasonAt))
    }

    @Test
    fun `a conflicting native clause should seed mixed learning from its source factor`() {
        val source = mixedBooleanProblem()
        val opposing = Clause(intArrayOf(Lit.make(2, true), Lit.make(3, false)))
        val problem = Problem(source.numBoolVars, 0, emptyArray(), source.factors + opposing)
        val preparation = PropagationPreparation(
            problem, ExecutionControl.Never, 0, true, allowMixedClauseWatches = true,
        )
        val session = assertNotNull((1..1000).firstNotNullOfOrNull { preparation.advance() })

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        assertTrue(conflict.conflictFactors.contains(problem.numFactors - 1))
        assertIs<ConflictAnalyzer.AnalysisResult.LearnedConstraint>(conflict.learnedClause)
        assertEquals(1L, session.learnedLifecycle()["learningAnalysisFactorSeeds"])
    }

    private fun mixedBooleanProblem(): Problem = Problem(5, 0, emptyArray(), arrayOf(
        Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
        ReifiedCardinality(4, intArrayOf(Lit.make(1, true), Lit.make(2, true)), min = 1, max = 1),
        Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        Clause(intArrayOf(Lit.make(4, true))),
    ))

    @Test
    fun `a staged root should refute bounds that leave only a hole in the stated set`() {
        val problem = ProblemJson.default.decodeFromString(
            """{"ints":[{"lower":1,"upper":1,"values":[[0,0],[2,2]]}]}""",
        )
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false)

        val session = (1..1000).firstNotNullOfOrNull { preparation.advance() }

        assertTrue(assertNotNull(session).isUnsatAtRoot)
    }

    @Test
    fun `a paused cost aware root should retain pending work until preparation completes`() {
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), arrayOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 3),
        ))
        var cancelled = false
        val preparation = PropagationPreparation(problem, ExecutionControl { cancelled }, 0, false, costAware = true)
        while (!preparation.rootStarted) preparation.advance()
        cancelled = true

        assertNull(preparation.advance())

        cancelled = false
        var session: PropagationSession? = null
        while (session == null) session = preparation.advance()
        assertNotNull(session.explanationState.propagationSchedule)
        assertFalse(session.fixpointCancelled)
        assertEquals(IntDomain(0, 3), session.intDomain(0))
        assertEquals(IntDomain(0, 3), session.intDomain(1))
    }

    @Test
    fun `prepared root attribution survives publication without adding propagation work`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3)))
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false, attribution = true)
        var session: PropagationSession? = null
        while (session == null) session = preparation.advance()

        assertEquals(PropagationSession(problem).work, preparation.work)
        assertEquals(preparation.learning(), session.learnedLifecycle())
        assertTrue(session.learnedLifecycle().getValue("factorLinearFires") > 0)
        assertEquals(IntDomain(0, 3), session.intDomain(0))
    }

    @Test
    fun `a learned Boolean clause grows only the additional queue stamps`() {
        val problem = Problem(4, 0, emptyArray(), Array(64) { Clause(intArrayOf(4, 6)) })
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false)
        val session = assertNotNull((1..1000).firstNotNullOfOrNull { preparation.advance() })
        val capacityKey = "sessionQueueStampCapacityBytes"
        val before = assertNotNull(session.sharingMemory().completeValues).getValue(capacityKey)

        assertIs<PropagationResult.Implied>(session.addLearnedClause(Clause(intArrayOf(0, 2)), lbd = 2))
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))

        val after = assertNotNull(session.sharingMemory().completeValues).getValue(capacityKey)
        assertTrue(after > before && after < before * 2)
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `a prepared seed conflict should retain its certified named prefix`() {
        val problem = Problem(3, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        ))
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false)
        var session: PropagationSession? = null
        while (session == null) session = preparation.advance()
        val assumptions = Assumptions(bools = mapOf(0 to false, 1 to false, 2 to false))

        val result = session.prepareSeed(assumptions).asSequence().filterNotNull().last()

        assertEquals(listOf(1, 2, 3), assertIs<PropagationResult.Unsat>(result).conflictLevels.toList())
    }

    @Test
    fun `paused root propagation should preserve deductions and pending wakes`() {
        val variables = 260
        val problem = Problem(
            0,
            variables,
            Array(variables) { IntDomain(0, 10) },
            Array(variables) { v ->
                if (v == variables - 1) {
                    Linear(intArrayOf(1), intArrayOf(v), LinearOp.LE, 3)
                } else {
                    Linear(intArrayOf(1, -1), intArrayOf(v, v + 1), LinearOp.LE, 0)
                }
            },
        )
        val expected = PropagationSession(problem)
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false)
        var session: PropagationSession? = null

        assertNull(preparation.advance())
        while (session == null) session = preparation.advance()

        assertTrue(preparation.work > 0L)
        assertEquals(expected.work, preparation.work)
        for (v in 0 until variables) assertEquals(expected.intDomain(v), session.intDomain(v))
        assertFalse(session.fixpointCancelled)
    }

    @Test
    fun `a root conflict should be published only after it is derived`() {
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 10)),
            Array(260) { v ->
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, if (v == 259) -1 else 10)
            },
        )
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false)
        var session: PropagationSession? = null

        assertNull(preparation.advance())
        while (session == null) session = preparation.advance()

        assertTrue(session.isUnsatAtRoot)
        assertEquals(PropagationSession(problem).work, session.work)
    }

    @Test
    fun `cancellation between preparation batches should preserve resumable progress`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyArray())
        var cancelled = false
        val preparation = PropagationPreparation(problem, ExecutionControl { cancelled }, 0, false)
        preparation.advance()
        cancelled = true

        assertNull(preparation.advance())

        cancelled = false
        var session: PropagationSession? = null
        while (session == null) session = preparation.advance()
        assertEquals(IntDomain(0, 10), assertNotNull(session).intDomain(0))
    }

    @Test
    fun `cancellation before a root fire should preserve the pending queue`() {
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 10)),
            Array(260) { Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3) },
        )
        var polls = 0
        var cancelOnPoll = Int.MAX_VALUE
        val preparation = PropagationPreparation(problem, ExecutionControl { ++polls >= cancelOnPoll }, 0, false)
        while (!preparation.rootStarted) assertNull(preparation.advance())
        cancelOnPoll = polls + 2

        assertNull(preparation.advance())
        assertEquals(0L, preparation.work)

        cancelOnPoll = Int.MAX_VALUE
        var session: PropagationSession? = null
        while (session == null) session = preparation.advance()
        assertEquals(PropagationSession(problem).work, session.work)
        assertEquals(IntDomain(0, 3), session.intDomain(0))
        assertFalse(session.fixpointCancelled)
    }

    @Test
    fun `a wide factor occurrence index should match eager wakeups`() {
        val variables = 513
        val problem = Problem(
            1,
            variables,
            Array(variables) { IntDomain(0, 1) },
            arrayOf(
                Linear(IntArray(variables) { 1 }, IntArray(variables) { it }, LinearOp.GE, 1),
                Clause(intArrayOf(Lit.make(0, true))),
            ),
        )
        val expected = PropagationSession(problem)
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false)
        var session: PropagationSession? = null

        while (session == null) session = preparation.advance()
        session.pinInt(0, 0)
        expected.pinInt(0, 0)

        assertEquals(expected.work, session.work)
        assertEquals(expected.boolValue(0), session.boolValue(0))
        for (v in 0 until variables) assertEquals(expected.intDomain(v), session.intDomain(v))
    }

    @Test
    fun `an assumption fixpoint should pause and resume without restarting its decision`() {
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 1)),
            Array(260) { Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1) },
        )
        var cancelled = false
        val preparation = PropagationPreparation(problem, ExecutionControl { cancelled }, 0, false)
        var ready: PropagationSession? = null
        while (ready == null) ready = preparation.advance()
        val session = assertNotNull(ready)
        val assumptions = Assumptions.None.withInt(0, 1)
        val seed = session.prepareSeed(assumptions)
        val expected = PropagationSession(problem)
        expected.seed(assumptions)

        assertNull(seed.next())
        cancelled = true
        assertNull(seed.next())
        cancelled = false
        do {
            val step = seed.next()
        } while (step == null)

        assertEquals(1, session.decisionLevel)
        assertEquals(expected.work, session.work)
        assertEquals(expected.intDomain(0), session.intDomain(0))
        session.popLast()
        assertEquals(IntDomain(0, 1), session.intDomain(0))
    }

    @Test
    fun `assumptions without wakes should remain pausable between pins`() {
        val problem = Problem(0, 260, Array(260) { IntDomain(0, 1) }, emptyArray())
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false)
        var ready: PropagationSession? = null
        while (ready == null) ready = preparation.advance()
        val session = assertNotNull(ready)
        val ints = Assumptions(intArrayOf(), booleanArrayOf(), IntArray(260) { it }, LongArray(260))
        val seed = session.prepareSeed(ints)

        assertNull(seed.next())
        assertEquals(1, session.decisionLevel)
        do {
            val step = seed.next()
        } while (step == null)

        assertEquals(260, session.decisionLevel)
        assertTrue((0 until 260).all { session.intDomain(it) == IntDomain(0, 0) })
    }

    @Test
    fun `a boolean assumption should preserve watched wakes across a pause`() {
        val problem = Problem(
            261,
            0,
            emptyArray(),
            Array(260) { Clause(intArrayOf(Lit.make(0, false), Lit.make(it + 1, true))) },
        )
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false)
        var ready: PropagationSession? = null
        while (ready == null) ready = preparation.advance()
        val session = assertNotNull(ready)
        val assumptions = Assumptions.None.withBool(0, true)
        val seed = session.prepareSeed(assumptions)
        val expected = PropagationSession(problem, nativeSat = false)
        expected.seed(assumptions)

        assertNull(seed.next())
        do {
            val step = seed.next()
        } while (step == null)

        assertEquals(1, session.decisionLevel)
        assertEquals(expected.work, session.work)
        for (v in 0 until 261) assertEquals(expected.boolValue(v), session.boolValue(v))
        session.popLast()
        assertNull(session.boolValue(0))
        assertNull(session.boolValue(260))
    }
}

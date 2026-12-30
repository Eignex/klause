package com.eignex.klause.engine
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.count.ApproxCountConfig
import com.eignex.klause.count.Count
import com.eignex.klause.count.CountConfig
import com.eignex.klause.count.SampleQuality
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.portfolio.exactlyOneOver
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SampleResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SessionTest {

    @Test
    fun `parameter scopes should retain bounds and holes without exact pins`() {
        val scopes = listOf(
            Assumptions.None.withTightenedMin(0, 1L),
            Assumptions.None.withTightenedMax(0, 1L),
            Assumptions.None.withIntHole(0, 1L),
        )
        val params = listOf<SolverParams>(BacktrackParams(randomSeed = 0L), LocalSearchParams(randomSeed = 0L))

        for (scope in scopes) {
            for (parameter in params) {
                assertEquals(scope, parameter.withAssumptions(scope).assumptions)
            }
        }
    }

    @Test
    fun `pushed bounds without exact pins should constrain enumeration`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        BacktrackSolver(problem.bake()).session().use { session ->
            session.push(Assumptions.None.withTightenedMin(0, 1L))

            val values = session.enumerate(BacktrackParams(randomSeed = 0L)).map { it.ints.single() }.toSet()

            assertEquals(setOf(1L, 2L), values)
        }
    }

    @Test
    fun `nested pushes should merge with last-write semantics`() {
        val problem = exactlyOneOver(3)
        val session = BacktrackSolver(problem.bake()).session()

        session.push(Assumptions(bools = mapOf(0 to true, 1 to false, 2 to false)))
        session.push(Assumptions(bools = mapOf(1 to true)))
        val r = session.solve(BacktrackParams(randomSeed = 0L))
        assertIs<SolveResult.Unsat>(r)

        session.pop()
        val r2 = session.solve(BacktrackParams(randomSeed = 0L))
        assertTrue(r2 is SolveResult.Sat)
        assertTrue(r2.assignment.bools[0])
    }

    @Test
    fun `local search session should honor pushed assumptions`() {
        val problem = exactlyOneOver(4)
        val session = LocalSearchSolver(problem.bake()).session()

        session.push(Assumptions(bools = mapOf(2 to true)))
        val samples = session.samples(LocalSearchParams(maxFlips = 5_000, randomSeed = 0L))
            .take(10).toList()
        assertTrue(samples.isNotEmpty())
        for (s in samples) {
            assertTrue(s.bools[2])
        }
    }

    @Test
    fun `counting should follow nested scopes without changing the source`() {
        val counters = listOf<(Session<BacktrackParams>) -> Count>(
            { it.approximateCount(ApproxCountConfig(seed = 1L)) },
            { it.exactCount().last() },
            { it.count(CountConfig(exactBudget = 1L, seed = 1L)) },
        )
        for (count in counters) {
            val solver = BacktrackSolver(exactlyOneOver(3).bake())
            solver.session().use { session ->
                session.push(Assumptions(bools = mapOf(0 to true)))
                assertEquals(1L, count(session).estimate)
                session.push(Assumptions(bools = mapOf(0 to false)))
                assertEquals(2L, count(session).estimate)
                session.pop()
                assertEquals(1L, count(session).estimate)
                session.pop()
                assertEquals(3L, count(session).estimate)
                assertEquals(1, solver.problem.numFactors)
            }
        }
    }

    @Test
    fun `integer pins and holes should constrain counting`() {
        val session = BacktrackSolver(Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray()).bake()).session()
        session.push(Assumptions.None.withIntHole(0, 1L))
        assertEquals(2L, session.exactCount().last().estimate)
        session.push(Assumptions(ints = mapOf(0 to 2L)))
        assertEquals(1L, session.count().estimate)
        session.pop()
        assertEquals(2L, session.count().estimate)
    }

    @Test
    fun `infeasible scope should count zero`() {
        val session = BacktrackSolver(exactlyOneOver(2).bake()).session()
        session.push(Assumptions(bools = mapOf(0 to true, 1 to true)))
        assertEquals(0L, session.exactCount().last().estimate)
        assertEquals(0L, session.approximateCount().estimate)
        assertEquals(0L, session.count().estimate)
    }

    @Test
    fun `accurate sampling should honor call pins and captured session scopes`() {
        val session = BacktrackSolver(exactlyOneOver(3).bake()).session()
        val config = SamplingConfig(quality = SampleQuality.ACCURATE, seed = 1L)
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(1 to false)))
        session.push(Assumptions(bools = mapOf(0 to true)))
        val captured = session.samples(config, params)
        session.push(Assumptions(bools = mapOf(0 to false)))
        val capturedDraws = captured.take(3).toList()
        val currentDraws = session.samples(config, params).take(3).toList()
        assertEquals(3, capturedDraws.size)
        assertEquals(3, currentDraws.size)
        assertTrue(capturedDraws.all { it.bools[0] && !it.bools[1] })
        assertTrue(currentDraws.all { !it.bools[0] && !it.bools[1] && it.bools[2] })
    }

    @Test
    fun `search operations should prefer session pins over call pins`() {
        val session = BacktrackSolver(exactlyOneOver(2).bake()).session()
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(0 to false)))
        val objective = LinearObjective(boolWeights = longArrayOf(1, 2))
        session.push(Assumptions(bools = mapOf(0 to true)))
        val draws = listOf(
            assertIs<SolveResult.Sat>(session.solve(params)).assignment,
            assertIs<SampleResult.Found>(session.sample(params)).sample,
            session.enumerate(params).single(),
            assertIs<MinimizeResult.Optimal>(session.minimize(objective, params)).sample,
            assertIs<MinimizeResult.Optimal>(session.improvements(objective, params).last()).sample,
        )
        assertTrue(draws.all { it.bools[0] })
        session.pop()
        assertFalse(assertIs<SolveResult.Sat>(session.solve(params)).assignment.bools[0])
    }

    @Test
    fun `backend without assumptions should reject scoped searches`() {
        val session = BruteForceSolver(exactlyOneOver(2).bake()).session()
        val params = BruteForceParams()
        val operations = listOf<() -> Any>(
            { session.solve(params) },
            { session.sample(params) },
            { session.enumerate(params) },
            { session.minimize(LinearObjective(), params) },
        )
        session.push(Assumptions(bools = mapOf(0 to true)))
        for (operation in operations) assertFailsWith<UnsupportedOperationException> { operation() }
        session.pop()
        assertIs<SolveResult.Sat>(session.solve(params))
        session.push(Assumptions.None.withTightenedMin(0, 1L))
        assertFailsWith<UnsupportedOperationException> { session.solve(params) }
    }

    @Test
    fun `closing an enumeration should release the session for fresh calls`() {
        val session = BacktrackSolver(exactlyOneOver(3).bake()).session()
        val params = BacktrackParams(randomSeed = 1L)
        val stream = session.openEnumerate(params)
        val first = stream.next()
        assertFailsWith<IllegalStateException> { session.push(Assumptions.None) }
        assertFailsWith<IllegalStateException> { session.solve(params) }
        stream.close()
        stream.close()
        assertFalse(stream.hasNext())
        session.openEnumerate(params).use { fresh ->
            val models = fresh.toList()
            assertEquals(3, models.size)
            assertTrue(models.first().bools.contentEquals(first.bools))
        }
        session.push(Assumptions.None)
        session.pop()
    }

    @Test
    fun `closing a count stream should release its captured scope`() {
        val session = BacktrackSolver(exactlyOneOver(3).bake()).session()
        session.push(Assumptions(bools = mapOf(0 to true)))
        val stream = session.openExactCount()
        assertFailsWith<IllegalStateException> { session.pop() }
        val count = stream.last()
        assertTrue(count.exact)
        assertEquals(1L, count.estimate)
        session.pop()
        val other = session.openExactCount()
        stream.close()
        assertFailsWith<IllegalStateException> { session.push(Assumptions.None) }
        other.close()
        assertEquals(3L, session.exactCount().last().estimate)
    }

    @Test
    fun `failed enumeration should release its session`() {
        val session = BacktrackSolver(exactlyOneOver(2).bake()).session()
        val stream = session.openEnumerate(BacktrackParams(
            randomSeed = 0L,
            componentFactory = { error("component initialization") },
        ))
        assertFailsWith<IllegalStateException> { stream.hasNext() }
        assertTrue(stream.isDone)
        session.push(Assumptions(bools = mapOf(0 to true)))
        assertTrue(assertIs<SolveResult.Sat>(session.solve(BacktrackParams(randomSeed = 0L))).assignment.bools[0])
    }

    @Test
    fun `every optimization entry should minimize a caller score under the pushed scope`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, emptyArray()).bake()
        // Lowest at the origin; the scope leaves (2, 2) at score 2.
        val objective = Objective { sample ->
            val gap = sample.intValue(0) - sample.intValue(1)
            (gap * gap + sample.intValue(0)).toDouble()
        }
        val params = BacktrackParams(randomSeed = 0L)
        val entries = listOf<(Session<BacktrackParams>) -> MinimizeResult>(
            { it.minimize(objective, params) },
            { it.improvements(objective, params).last() },
            { session -> session.openImprovements(objective, params).use { it.last() } },
            { session ->
                val handle = assertNotNull(session.resumable(objective, params))
                handle.use { assertNotNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}) }
            },
        )

        for (minimize in entries) {
            val session = BacktrackSolver(problem).session()
            session.push(Assumptions.None.withInt(0, 2L))

            assertEquals(2.0, assertIs<MinimizeResult.Optimal>(minimize(session)).objective)
        }
    }

    @Test
    fun `terminal resumable verdict should stay idempotent after scope restoration`() {
        val session = BacktrackSolver(exactlyOneOver(2).bake()).session()
        session.push(Assumptions(bools = mapOf(0 to true)))
        val handle = assertNotNull(session.resumableSolve(BacktrackParams(randomSeed = 0L)))
        assertFailsWith<IllegalStateException> { session.pop() }
        val result = assertIs<SolveResult.Sat>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
        session.pop()
        val other = assertNotNull(session.resumableSolve(BacktrackParams(randomSeed = 0L)))
        handle.close()
        assertFailsWith<IllegalStateException> { session.push(Assumptions.None) }
        assertSame(result, handle.runSlice(ExecutionControl.Never, 0L, 0L))
        other.close()
        session.push(Assumptions.None)
    }

    @Test
    fun `deep assumption stack should merge all pushed pins and reflect scope changes`() {
        val count = 10_000
        val received = mutableListOf<Assumptions>()
        val backing = Problem(count, 0, emptyArray(), emptyArray()).bake()
        val probe = object : Solver<BacktrackParams> {
            override val problem: BakedProblem = backing
            override fun solve(params: BacktrackParams): SolveResult {
                received.add(params.assumptions)
                return SolveResult.Unknown(TerminationReason.Cancelled)
            }
            override fun samples(params: BacktrackParams): Sequence<Sample> = emptySequence()
            override fun enumerate(params: BacktrackParams): Sequence<Sample> = emptySequence()
        }
        val session = StatelessSession(probe)
        for (i in 0 until count) {
            session.push(Assumptions.None.withBool(i, i % 2 == 0))
        }

        val params = BacktrackParams(randomSeed = 0L)
        session.solve(params)
        session.solve(params)

        assertEquals(2, received.size)
        assertEquals(received[0], received[1])
        assertEquals(count, received[0].numBools)
        assertEquals(true, received[0].boolValueOrNull(0))
        assertEquals(false, received[0].boolValueOrNull(count - 1))

        session.push(Assumptions.None.withBool(0, false))
        session.solve(params)
        assertEquals(false, received[2].boolValueOrNull(0))

        session.pop()
        session.solve(params)
        assertEquals(true, received[3].boolValueOrNull(0))
    }

    @Test
    fun `merging multiple scopes should preserve deduced restrictions and exact pin subsumption`() {
        val scopes = listOf(
            Assumptions.None.withTightenedMin(0, 1L).withTightenedMax(0, 8L).withIntHole(0, 3L),
            Assumptions.None.withTightenedMin(0, 2L).withTightenedMax(0, 6L).withIntHole(0, 4L),
            Assumptions.None.withTightenedMin(1, 5L),
            Assumptions.None.withInt(1, 7L),
        )
        val expected = scopes.fold(Assumptions.None) { acc, next -> acc.mergedWith(next) }

        assertEquals(expected, Assumptions.mergeAll(scopes))
    }

    @Test
    fun `later scope bounds and holes should refute an earlier conflicting integer pin`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 9)), emptyArray()).bake()
        val params = BacktrackParams(randomSeed = 0L)
        BacktrackSolver(problem).session().use { session ->
            session.push(Assumptions(ints = mapOf(0 to 3L)))

            val conflicting = listOf(
                Assumptions.None.withTightenedMin(0, 5L),
                Assumptions.None.withTightenedMax(0, 2L),
                Assumptions.None.withIntHole(0, 3L),
            )
            for (scope in conflicting) {
                session.push(scope)
                assertIs<SolveResult.Unsat>(session.solve(params))
                session.pop()
            }
        }
    }

    @Test
    fun `later scope bounds and holes compatible with an earlier pin should remain satisfiable`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 9)), emptyArray()).bake()
        val params = BacktrackParams(randomSeed = 0L)
        BacktrackSolver(problem).session().use { session ->
            session.push(Assumptions(ints = mapOf(0 to 3L)))
            session.push(Assumptions.None.withTightenedMin(0, 2L).withIntHole(0, 4L))

            val sat = assertIs<SolveResult.Sat>(session.solve(params))
            assertEquals(3L, sat.assignment.ints[0])
        }
    }

    @Test
    fun `close should release the active handle and reject further operations`() {
        val session = BacktrackSolver(exactlyOneOver(2).bake()).session()
        val handle = assertNotNull(session.resumableSolve(BacktrackParams(randomSeed = 0L)))
        session.close()
        session.close()
        handle.close()
        assertFailsWith<IllegalStateException> { handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) }
        assertFailsWith<IllegalStateException> { session.solve(BacktrackParams(randomSeed = 0L)) }
        assertFailsWith<IllegalStateException> { session.exactCount() }
        assertFailsWith<IllegalStateException> { session.push(Assumptions.None) }
    }
}

package com.eignex.klause.solver.search

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BooleanProofTasksTest {
    private val scope = SourceScope(SourceRevision("source-a", "exact-cnf"))
    private val context = BooleanProofContext(scope, "identity:0")

    @Test
    fun `actual scoped finite refutations should close every leased cube without independent proof authority`() {
        val problem = Problem(2, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 3)),
            Clause(intArrayOf(1, 2)), Clause(intArrayOf(1, 3)),
        )).bake()
        val tasks = BooleanProofTasks(context, listOf(0))

        repeat(tasks.size) { worker ->
            val lease = assertNotNull(tasks.acquire(worker))
            val assumptions = Assumptions(bools = lease.cube.literals.associate {
                Lit.variable(it) to Lit.isPositive(it)
            })
            val result = BacktrackSolver(problem).solve(BacktrackParams(
                assumptions = assumptions, nativeSat = false, randomSeed = 17,
            ))
            assertTrue(tasks.complete(lease) {
                if (result is SolveResult.Unsat) BooleanTaskCheck.NativeRefutation else BooleanTaskCheck.Unresolved
            })
        }

        assertTrue(tasks.nativeCoverageComplete)
    }

    @Test
    fun `caller assumptions should remain conjoined with actual scoped task queries`() {
        val problem = Problem(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2)))).bake()
        val conditioned = context.copy(scope = scope.copy(condition = SourceCondition(bools = mapOf(1 to false))))
        val tasks = BooleanProofTasks(conditioned, listOf(0))

        repeat(tasks.size) { worker ->
            val lease = assertNotNull(tasks.acquire(worker))
            val pins = lease.context.scope.condition.bools + lease.cube.literals.associate {
                Lit.variable(it) to Lit.isPositive(it)
            }
            val result = BacktrackSolver(problem).solve(BacktrackParams(
                assumptions = Assumptions(bools = pins), nativeSat = false, randomSeed = 17,
            ))
            tasks.complete(lease) {
                if (result is SolveResult.Unsat) BooleanTaskCheck.NativeRefutation else BooleanTaskCheck.Unresolved
            }
        }

        assertEquals(1, tasks.closed)
        assertFalse(tasks.nativeCoverageComplete)
    }

    @Test
    fun `partition should cover each Boolean assignment exactly once`() {
        val tasks = BooleanProofTasks(context, listOf(0, 2))
        val cubes = List(tasks.size) { assertNotNull(tasks.acquire(it)).cube.literals }

        for (assignment in 0 until 8) {
            val matches = cubes.count { cube ->
                cube.all {
                    Lit.isPositive(it) == (assignment and (1 shl Lit.variable(it)) != 0)
                }
            }
            assertEquals(1, matches)
        }
        assertNull(tasks.acquire(4))
        assertFalse(tasks.nativeCoverageComplete)
    }

    @Test
    fun `lost cancelled and released attempts should return unclosed coverage`() {
        for (stop in listOf("lost", "cancelled", "released")) {
            val tasks = BooleanProofTasks(context, listOf(0))
            val lease = assertNotNull(tasks.acquire(0))
            val sibling = assertNotNull(tasks.acquire(1))
            when (stop) {
                "lost" -> tasks.loseWorker(0)
                "cancelled" -> tasks.cancel()
                else -> assertTrue(tasks.release(lease))
            }

            val retry = assertNotNull(tasks.acquire(2))

            assertEquals(lease.cube, retry.cube)
            assertFalse(tasks.complete(lease) { error("stale completion must not reach the checker") })
            assertTrue(tasks.complete(retry) { BooleanTaskCheck.NativeRefutation })
            if (stop != "cancelled") assertTrue(tasks.complete(sibling) { BooleanTaskCheck.NativeRefutation })
            assertEquals(if (stop == "cancelled") 1 else 2, tasks.closed)
        }
    }

    @Test
    fun `duplicate and foreign completions should not close another task`() {
        val tasks = BooleanProofTasks(context, listOf(0))
        val lease = assertNotNull(tasks.acquire(0))
        val foreign = assertNotNull(BooleanProofTasks(context, listOf(0)).acquire(0))
        assertTrue(tasks.complete(lease) { BooleanTaskCheck.NativeRefutation })

        assertFalse(tasks.complete(lease) { error("duplicate check") })
        assertFalse(tasks.complete(foreign) { error("foreign check") })
        assertEquals(1, tasks.closed)
        assertFalse(tasks.nativeCoverageComplete)
    }

    @Test
    fun `invalidation during checking should keep coverage open`() {
        val tasks = BooleanProofTasks(context, emptyList())
        val lease = assertNotNull(tasks.acquire(0))

        val accepted = tasks.complete(lease) {
            tasks.cancel()
            BooleanTaskCheck.NativeRefutation
        }

        assertFalse(accepted)
        assertEquals(1, tasks.pending)
    }

    @Test
    fun `unresolved checks should leave their region open for a retry`() {
        val tasks = BooleanProofTasks(context, emptyList())
        val first = assertNotNull(tasks.acquire(0))
        assertFalse(tasks.complete(first) { BooleanTaskCheck.Unresolved })
        val retry = assertNotNull(tasks.acquire(0))

        assertTrue(tasks.complete(retry) { BooleanTaskCheck.NativeRefutation })

        assertTrue(tasks.nativeCoverageComplete)
    }

    @Test
    fun `cancellation should preserve accepted closures when the queue resumes`() {
        val tasks = BooleanProofTasks(context, listOf(0))
        val first = assertNotNull(tasks.acquire(0))
        assertTrue(tasks.complete(first) { BooleanTaskCheck.NativeRefutation })
        tasks.acquire(1)
        tasks.cancel()

        val pending = assertNotNull(tasks.acquire(2))
        assertTrue(tasks.complete(pending) { BooleanTaskCheck.NativeRefutation })

        assertTrue(tasks.nativeCoverageComplete)
    }
}

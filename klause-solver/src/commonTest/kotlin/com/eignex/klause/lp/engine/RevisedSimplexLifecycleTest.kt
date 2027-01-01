package com.eignex.klause.lp.engine

import com.eignex.klause.util.work.WorkStep
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class RevisedSimplexLifecycleTest {
    @Test
    fun `closing a paused solve should retire its basis once`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 2L) { addVar(0L, 3L, cost = 1L) }
        var closes = 0
        val solver = RevisedSimplex(model, basisSolverFactory = hookedBasisSolvers(onClose = { close ->
            closes++
            close()
        }))
        val cursor = solver.openSolve()
        assertIs<WorkStep.Paused>(cursor.advance(1L))

        solver.close()
        solver.close()

        assertEquals(1, closes)
        assertFailsWith<IllegalStateException> { cursor.advance() }
    }

    @Test
    fun `a failed basis close should retire the owner once`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 2L) { addVar(0L, 3L, cost = 1L) }
        val cleanup = IllegalStateException("cleanup")
        var closes = 0
        val solver = RevisedSimplex(model, basisSolverFactory = hookedBasisSolvers(onClose = { close ->
            closes++
            close()
            throw cleanup
        }))
        assertNotNull(solver.solve())

        val failure = assertFailsWith<IllegalStateException> { solver.close() }
        solver.close()

        assertSame(cleanup, failure)
        assertEquals(1, closes)
    }
}

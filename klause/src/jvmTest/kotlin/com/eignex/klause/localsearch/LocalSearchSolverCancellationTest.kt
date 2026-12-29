package com.eignex.klause.localsearch

import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LocalSearchSolverCancellationTest {

    @Test
    fun `local search samples should stop before exhausting their allowance after cancellation`() {
        val problem = unconstrainedBools(numVars = 20)
        var cancelled = false
        val params = LocalSearchParams(
            maxFlips = 10_000L,
            randomSeed = 1L,
            cancellation = ExecutionControl { cancelled },
        )
        val solver = LocalSearchSolver(problem.bake())

        val samples = solver.samples(params).onEach {
            cancelled = true
        }.toList()

        assertTrue(samples.size.toLong() in 1 until params.maxFlips)
        samples.forEach { assertEquals(problem.numBoolVars, it.bools.size) }
    }

    @Test
    fun `element repair generation should poll during first matching index scan`() {
        val arraySize = 4095
        val arr = LongArray(arraySize + 1) { if (it < arraySize) 0L else 1L }
        
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(
                IntDomain.of(1L..(arraySize + 1)),
                IntDomain.of(1L..1L)
            ),
            factors = arrayOf(Element(idx = 0, result = 1, arr = arr, arrIsVars = false))
        )
        
        var pollCount = 0
        val cancellation = ExecutionControl {
            pollCount++
            pollCount >= 2
        }
        
        val params = LocalSearchParams(
            maxFlips = 10_000L,
            randomSeed = 0L,
            cancellation = cancellation
        )
        
        val solver = LocalSearchSolver(problem.bake())
        val samples = solver.samples(params).toList()
        
        assertTrue(pollCount >= 2, "Expected at least 2 polls during first-match scan, got $pollCount")
    }

    private fun unconstrainedBools(numVars: Int): Problem =
        Problem(numBoolVars = numVars, numIntVars = 0, intDomains = emptyArray(), factors = emptyArray())
}

package com.eignex.klause.solver

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.count.SampleQuality
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Sample
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame

class ResultSemanticsTest {
    @Test
    fun `a qualified result should reject a foreign interpretation`() {
        val semantics = SourceSemantics(SourceFormat.DIMACS).resolve()
        val result = SolveResult.Unsat().withSourceSemantics(semantics)

        assertFailsWith<IllegalArgumentException> {
            result.withSourceSemantics(SourceSemantics(SourceFormat.WCNF).resolve())
        }

        assertSame(semantics, result.semantics)
    }

    @Test
    fun `replacing point coordinates should discard ordinary result qualification`() {
        val point = Sample(booleanArrayOf(true), longArrayOf())
            .withSourceSemantics(SourceSemantics(SourceFormat.DIMACS).resolve())

        val replaced = point.copy(bools = booleanArrayOf(false))

        assertNull(replaced.semantics)
    }

    @Test
    fun `finite root refutations should retain source qualification`() {
        val semantics = SourceSemantics(SourceFormat.DIMACS).resolve()
        val model = Problem(1, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true))), Clause(intArrayOf(Lit.make(0, false))),
        ), semantics = semantics).bake()

        val results = listOf(
            BacktrackSolver(model).solve(BacktrackParams(randomSeed = 0L)),
            LocalSearchSolver(model).solve(LocalSearchParams(randomSeed = 0L, maxFlips = 1)),
            BruteForceSolver(model).solve(BruteForceParams()),
        )

        for (result in results) assertSame(semantics, assertIs<SolveResult.Unsat>(result).semantics)
    }

    @Test
    fun `accurate sampling should retain policy through integer channel decoding`() {
        val semantics = SourceSemantics(SourceFormat.XCSP3).resolve()
        val model = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray(), semantics = semantics).bake()
        val solver = BacktrackSolver(model)

        val point = solver.samples(
            SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0), BacktrackParams(randomSeed = 0L),
        ).first()

        assertSame(semantics, point.semantics)
        assertEquals(0, point.numBoolVars)
        assertEquals(1, point.numIntVars)
    }
}

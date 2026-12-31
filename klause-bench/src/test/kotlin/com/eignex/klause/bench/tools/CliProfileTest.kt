package com.eignex.klause.bench.tools

import kotlin.test.Test
import kotlin.test.assertEquals

class CliProfileTest {
    @Test
    fun `context markers should recognize concrete entry frames`() {
        for ((frame, expected) in listOf(
            "solver.pipeline.linear.ResumableOpenTheory.runSlice" to "open-theory entry",
            "solver.pipeline.linear.OpenTheoryEngine\$OpenTheoryRun.advance" to "open-theory entry",
            "solver.pipeline.linear.RetainedLinearQueries.check" to "retained-query entry",
            "solver.pipeline.linear.RetainedLinearQueries.decide" to "retained-query entry",
            "solver.pipeline.linear.RetainedLinearQueries.prepared" to "retained-query entry",
            "solver.pipeline.linear.RetainedLinearQueries.prepareBooleanCenter" to "retained-query entry",
            "meta.alns.NeighborhoodAlns.advance" to "neighborhood entry",
            "solver.pipeline.linear.OpenExactNeighborhood.check" to "neighborhood entry",
            "lp.LpProbeSolver.probe" to "presolve probe entry",
            CliProfile.EXACT_LIRA_SOURCE_PREPARATION.removePrefix("com.eignex.klause.") to "source preparation entry",
            "solver.pipeline.linear.PreparedSearchComponents.prepareSource" to "source preparation entry",
        )) {
            val markers = CliProfile.cliContextMarkers(listOf("com.eignex.klause.$frame"))

            assertEquals("observed: $expected", markers, frame)
        }
    }

    @Test
    fun `repeated context frames should contribute one marker`() {
        val markers = CliProfile.cliContextMarkers(listOf(
            "com.eignex.klause.solver.pipeline.linear.RetainedLinearQueries.check",
            "com.eignex.klause.solver.pipeline.linear.RetainedLinearQueries.decide",
            "com.eignex.klause.solver.pipeline.linear.RetainedLinearQueries.check",
        ))

        assertEquals("observed: retained-query entry", markers)
    }

    @Test
    fun `common engine ancestors should preserve multiple captured contexts`() {
        val stack = listOf(
            "com.eignex.klause.meta.alns.NeighborhoodAlns.advance",
            "com.eignex.klause.solver.pipeline.linear.RetainedLinearQueries.decide",
            "com.eignex.klause.solver.pipeline.linear.ResumableOpenTheory.runSlice",
        )

        for (frames in listOf(stack, stack.reversed())) {
            val markers = CliProfile.cliContextMarkers(frames)

            assertEquals("multiple observed: open-theory entry + retained-query entry + neighborhood entry", markers)
        }
    }

    @Test
    fun `context matching should reject similar package class and method prefixes`() {
        for (frame in listOf(
            "other.com.eignex.klause.meta.alns.NeighborhoodAlns.advance",
            "com.eignex.klause.meta.alns.NeighborhoodAlnsExtra.advance",
            "com.eignex.klause.meta.alns.NeighborhoodAlns.advanceExtra",
            "com.eignex.klause.meta.alns.OtherNeighborhoodAlns.advance",
            "com.eignex.klause.solver.pipeline.linear.OpenTheoryEngine\$OpenTheoryRun.advanceExtra",
            "com.eignex.klause.lp.LpProbeSolver.probeExtra",
        )) {
            val markers = CliProfile.cliContextMarkers(listOf(frame))

            assertEquals("unknown: no captured context marker", markers, frame)
        }
    }

    @Test
    fun `model caller paths should retain source ancestors beyond mechanism packages`() {
        val callers = CliProfile.cliModelCallers(listOf(
            "java.util.HashMap.getNode",
            "com.eignex.klause.util.OrCancellation.isCancelled",
            "com.eignex.klause.bench.tools.CliProfile.summarizeCli",
            "com.eignex.klause.lp.engine.LpExactState.<init>",
            "com.eignex.klause.lp.lattice.IntegerEchelon.reduce",
            "com.eignex.util.numbers.BigFraction.plus",
            "com.eignex.klause.arithmetic.difference.DifferenceGraph.shortestPaths",
            "com.eignex.klause.theory.qflra.LiveQfLraSystem.assertComparison",
            "com.eignex.klause.solver.search.SearchSession.propagate",
        ))

        assertEquals(
            "com.eignex.klause.theory.qflra.LiveQfLraSystem.assertComparison <- " +
                "com.eignex.klause.solver.search.SearchSession.propagate",
            callers,
        )
    }

    @Test
    fun `package filters should preserve model-facing arithmetic and LP owners`() {
        for (frame in listOf(
            "com.eignex.klause.factor.arithmetic.Linear.computeViolation",
            "com.eignex.klause.lp.relaxation.CpToLpRelaxation.prepare",
            "com.eignex.klause.bound.LagrangianBound.compute",
        )) {
            val callers = CliProfile.cliModelCallers(listOf(
                "com.eignex.util.numbers.BigFraction.plus",
                frame,
            ))

            assertEquals(frame, callers)
        }
    }
}

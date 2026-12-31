package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IndependentWeightedComponentsTest {
    @Test
    fun `two independent weighted blocks decompose to exact optimum with fixed engine`() =
        assertTwoIndependentWeightedBlocks(FiniteEngine.FIXED)

    @Test
    fun `two independent weighted blocks decompose to exact optimum with backtrack engine`() =
        assertTwoIndependentWeightedBlocks(FiniteEngine.BACKTRACK)

    @Test
    fun `two independent weighted blocks decompose to exact optimum with mixed engine`() =
        assertTwoIndependentWeightedBlocks(FiniteEngine.MIXED)

    private fun assertTwoIndependentWeightedBlocks(engine: FiniteEngine) {
        val wcnf = """
            h -1 -2 0
            2 1 2 0
            3 1 0
            h -3 -4 0
            5 3 4 0
            7 3 0
        """.trimIndent() + "\n"

        val run = solveWcnf(wcnf, engine, presolve = PresolveConfig.NONE)

        val optimal = assertIs<SourceAnswer.Optimal>(run.answer)
        assertEquals(BigFraction.ZERO, rationalValue(optimal.value))
        assertTrue(run.decomposed)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimal.point).sample
        assertHardClausesHold(run.source, sample)
        assertEquals(BigFraction.ZERO, run.source.evaluateCost(sample))
    }

    @Test
    fun `many independent weighted blocks prove exact optimum under a linear node budget`() {
        val blockCount = 16
        val lines = StringBuilder()
        var expectedOptimum = 0L
        for (i in 0 until blockCount) {
            val a = 3 * i + 1
            val b = 3 * i + 2
            val c = 3 * i + 3
            lines.appendLine("h -$a -$b 0")
            lines.appendLine("h -$b -$c 0")
            lines.appendLine("h -$a -$c 0")
            lines.appendLine("${i + 2} $a $b 0")
            lines.appendLine("${i + 3} $b $c 0")
            lines.appendLine("${i + 5} $a $c 0")
            expectedOptimum += (i + 2).toLong()
        }
        val budget = NodeBudget(250L)

        val run = solveWcnf(lines.toString(), FiniteEngine.FIXED, presolve = PresolveConfig.NONE, nodeBudget = budget)

        val optimal = assertIs<SourceAnswer.Optimal>(run.answer)
        assertTrue(budget.spent <= budget.limit)
        assertEquals(BigFraction.ofLong(expectedOptimum), rationalValue(optimal.value))
        assertEquals(BigFraction.ofLong(expectedOptimum), run.componentBound)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimal.point).sample
        assertHardClausesHold(run.source, sample)
        assertEquals(BigFraction.ofLong(expectedOptimum), run.source.evaluateCost(sample))
    }

    @Test
    fun `soft only variables and soft only blocks decompose to exact optimum with fixed engine`() =
        assertSoftOnlyVariablesAndBlocks(FiniteEngine.FIXED)

    @Test
    fun `soft only variables and soft only blocks decompose to exact optimum with mixed engine`() =
        assertSoftOnlyVariablesAndBlocks(FiniteEngine.MIXED)

    private fun assertSoftOnlyVariablesAndBlocks(engine: FiniteEngine) {
        // Block 0: hard -1 -2, soft-only var 5 coupled by (1 2 5) -> optimum 2 (1=F, 2=T, 5=F).
        // Block 1: pure soft-only (no hard clauses) on vars 3, 4 -> optimum 3 (3=T, 4=F).
        // Block 2: single-variable soft-only opposing pair on var 6 -> optimum 2 (6=T).
        // Var 7 is declared but unused (via gap to var 8).
        // Block 3: optimistic zero-cost pure soft clause on var 8 -> optimum 0 (8=T).
        val wcnf = """
            h -1 -2 0
            5 1 2 5 0
            4 -5 0
            3 -1 0
            2 -2 0
            7 3 4 0
            3 -3 0
            5 -4 0
            8 6 0
            2 -6 0
            9 8 0
        """.trimIndent() + "\n"

        val run = solveWcnf(wcnf, engine, presolve = PresolveConfig.NONE)

        val optimal = assertIs<SourceAnswer.Optimal>(run.answer)
        assertTrue(run.decomposed)
        assertEquals(BigFraction.ofLong(7L), rationalValue(optimal.value))
        assertEquals(BigFraction.ofLong(7L), run.componentBound)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimal.point).sample
        assertEquals(8, sample.numBoolVars)
        assertHardClausesHold(run.source, sample)
        assertEquals(BigFraction.ofLong(7L), run.source.evaluateCost(sample))
    }

    @Test
    fun `soft only block whose clauses can all hold adds no cost to the optimum`() {
        val wcnf = """
            h -1 -2 0
            5 1 2 0
            2 -1 0
            4 -2 0
            3 3 4 0
            6 4 5 0
        """.trimIndent() + "\n"

        val run = solveWcnf(wcnf, FiniteEngine.FIXED, presolve = PresolveConfig.NONE)

        val optimal = assertIs<SourceAnswer.Optimal>(run.answer)
        assertTrue(run.decomposed)
        assertEquals(BigFraction.ofLong(2L), rationalValue(optimal.value))
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimal.point).sample
        assertEquals(BigFraction.ofLong(2L), run.source.evaluateCost(sample))
    }

    @Test
    fun `fixed cost offset is charged once across independent weighted blocks`() {
        val wcnf = """
            100 0
            h -1 -2 0
            5 1 2 0
            2 -1 0
            4 -2 0
            h -3 -4 0
            6 3 4 0
            3 -3 0
            5 -4 0
            h -5 -6 0
            9 5 6 0
            5 -5 0
            7 -6 0
        """.trimIndent() + "\n"

        val run = solveWcnf(wcnf, FiniteEngine.FIXED, presolve = PresolveConfig.NONE)

        val optimal = assertIs<SourceAnswer.Optimal>(run.answer)
        assertEquals(BigFraction.ofLong(110L), rationalValue(optimal.value))
        assertEquals(BigFraction.ofLong(110L), run.componentBound)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimal.point).sample
        assertHardClausesHold(run.source, sample)
        assertEquals(BigFraction.ofLong(110L), run.source.evaluateCost(sample))
    }

    @Test
    fun `unsatisfiable hard block refutes weighted problem and suppresses partial witnesses`() {
        val wcnf = """
            h -1 -2 0
            5 1 2 0
            2 -1 0
            h 3 4 0
            h -3 4 0
            h 3 -4 0
            h -3 -4 0
            7 3 4 0
        """.trimIndent() + "\n"
        var published = 0

        val run = solveWcnf(
            wcnf,
            FiniteEngine.BACKTRACK,
            presolve = PresolveConfig.NONE,
            onWitness = { published++ },
        )

        assertIs<SourceAnswer.Infeasible>(run.answer)
        assertEquals(0, published)
    }

    @Test
    fun `coupled soft clause spanning two hard blocks prevents split and finds joint optimum`() {
        val wcnf = """
            h -1 -2 0
            h -3 -4 0
            10 1 3 0
            4 -1 0
            6 -3 0
            2 2 4 0
        """.trimIndent() + "\n"

        val run = solveWcnf(wcnf, FiniteEngine.FIXED, presolve = PresolveConfig.NONE)

        val optimal = assertIs<SourceAnswer.Optimal>(run.answer)
        assertFalse(run.decomposed)
        assertEquals(BigFraction.ofLong(4L), rationalValue(optimal.value))
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimal.point).sample
        assertHardClausesHold(run.source, sample)
        assertEquals(BigFraction.ofLong(4L), run.source.evaluateCost(sample))
    }

    @Test
    fun `large weights past signed sixty four bit sum compose exact optimum and bound without overflow`() {
        val wcnf = """
            5000000000000000000 0
            h -1 -2 0
            4000000000000000000 1 2 0
            3000000000000000000 -1 0
            5000000000000000000 -2 0
            h -3 -4 0
            6000000000000000000 3 4 0
            4000000000000000000 -3 0
            7000000000000000000 -4 0
        """.trimIndent() + "\n"
        val expected = BigFraction.ofInteger(parseBigInt("12000000000000000000"))

        val run = solveWcnf(wcnf, FiniteEngine.FIXED, presolve = PresolveConfig.NONE)

        val optimal = assertIs<SourceAnswer.Optimal>(run.answer)
        assertEquals(expected, rationalValue(optimal.value))
        assertEquals(expected, run.componentBound)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimal.point).sample
        assertHardClausesHold(run.source, sample)
        assertEquals(expected, run.source.evaluateCost(sample))
    }

    @Test
    fun `root pinned soft block and hard feasibility block compose with active weighted block`() {
        val wcnf = """
            h -1 0
            h -2 0
            9 1 2 0
            h 3 4 0
            h -3 -4 0
            h -5 -6 0
            4 5 6 0
            2 -5 0
            5 -6 0
        """.trimIndent() + "\n"

        val run = solveWcnf(wcnf, FiniteEngine.FIXED, presolve = PresolveConfig.AUTO)

        val optimal = assertIs<SourceAnswer.Optimal>(run.answer)
        assertEquals(BigFraction.ofLong(11L), rationalValue(optimal.value))
        assertEquals(BigFraction.ofLong(11L), run.componentBound)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimal.point).sample
        assertHardClausesHold(run.source, sample)
        assertEquals(BigFraction.ofLong(11L), run.source.evaluateCost(sample))
    }

    @Test
    fun `core guided arm composes lower bound and fixed cost across weighted blocks`() {
        val wcnf = """
            10 0
            h -1 -2 0
            5 1 2 0
            2 -1 0
            4 -2 0
            h -3 -4 0
            6 3 4 0
            3 -3 0
            5 -4 0
        """.trimIndent() + "\n"

        val run = solveWcnf(
            wcnf,
            FiniteEngine.BACKTRACK,
            presolve = PresolveConfig.NONE,
            options = ExecutionOptions.parse(listOf("bt-arm=core-guided")),
        )

        val optimal = assertIs<SourceAnswer.Optimal>(run.answer)
        assertEquals(BigFraction.ofLong(15L), rationalValue(optimal.value))
        assertEquals("15", run.coreGuidedLowerBound)
    }

    @Test
    fun `budget interrupted weighted blocks emit certified dual bound from finished blocks and fixed cost`() {
        val lines = StringBuilder()
        lines.appendLine("10 0")
        // Block 0: tiny block with unique optimum 5.
        lines.appendLine("h -1 -2 0")
        lines.appendLine("8 1 2 0")
        lines.appendLine("5 -1 0")
        lines.appendLine("7 -2 0")
        // Block 1: larger 21-variable cyclic weighted block (first point quickly, optimality proof far larger).
        val base = 3
        val n = 21
        for (i in 0 until n) {
            val u = base + i
            val v = base + (i + 1) % n
            val w = base + (i + 2) % n
            lines.appendLine("h $u $v $w 0")
            lines.appendLine("3 -$u -$v 0")
            lines.appendLine("2 -$u 0")
        }
        val budget = NodeBudget(150L)

        val run = solveWcnf(lines.toString(), FiniteEngine.FIXED, presolve = PresolveConfig.NONE, nodeBudget = budget)

        assertTrue(budget.spent <= budget.limit)
        val incumbent = assertIs<SourceAnswer.Incumbent>(run.answer)
        val bound = assertNotNull(incumbent.bound)
        val boundValue = rationalValue(bound.value)
        val incumbentValue = rationalValue(incumbent.value)
        assertTrue(boundValue >= BigFraction.ofLong(15L), "expected bound >= 15, got $boundValue")
        assertTrue(boundValue <= incumbentValue, "bound $boundValue exceeded incumbent $incumbentValue")
        val sample = assertIs<OpenTheoryAssignment.Sampled>(incumbent.point).sample
        assertHardClausesHold(run.source, sample)
        assertEquals(incumbentValue, run.source.evaluateCost(sample))
    }

    private class WcnfRun(
        val source: WeightedClauseSource,
        val answer: SourceAnswer,
        val decomposed: Boolean,
        val componentBound: BigFraction?,
        val coreGuidedLowerBound: String?,
    )

    private fun solveWcnf(
        text: String,
        engine: FiniteEngine,
        presolve: PresolveConfig,
        nodeBudget: NodeBudget? = null,
        options: ExecutionOptions = ExecutionOptions(),
        onWitness: (Sample) -> Unit = {},
    ): WcnfRun {
        val ready = assertIs<DeferredSourceOutcome.Ready>(
            Dimacs.parseWcnf(text).prepare(KlauseConfig.current.problemSettings()),
        )
        val source = assertNotNull(ready.attachment.weightedClauses)
        val invocation = prepareSource(ready.attachment, ExecutionOperation.OPTIMIZE, engine)
        val policy = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1, explicitPresolve = true)
        val request = SourceExecutionRequest(
            invocation = invocation,
            policy = policy,
            executionOptions = options,
            randomSeed = 17L,
            nodeBudget = nodeBudget,
            presolveConfig = presolve,
        )
        val result = SourceSetup.execute(
            request,
            callbacks = SourceExecutionCallbacks(
                FiniteSolveCallbacks(onSample = onWitness, onImprovement = { onWitness(it.sample) }),
            ),
        )
        val finite = assertIs<NativeEvidence.Finite>(result.evidence).result
        val completed = assertIs<FiniteSolveOutcome.Completed>(finite.outcome)
        return WcnfRun(
            source = source,
            answer = result.answer,
            decomposed = (finite.preparation.presolve?.components?.blocks ?: 0) > 1,
            componentBound = finite.evidence.componentBound,
            coreGuidedLowerBound = completed.stats.coreGuided.lowerBound?.toString(),
        )
    }

    private fun rationalValue(value: SourceValue): BigFraction = assertIs<SourceValue.Rational>(value).value

    private fun assertHardClausesHold(source: WeightedClauseSource, sample: Sample) {
        val layout = source.problem.sourceLayout
        val valueOf: (Int) -> Boolean = if (layout != null && sample.numBoolVars == layout.declared) {
            { sample.boolValue(layout.sourceId(it)) }
        } else {
            sample::boolValue
        }
        for (factor in source.problem.factors) {
            val clause = assertIs<Clause>(factor)
            assertTrue(
                clause.literals.any { Lit.evaluate(it, valueOf(Lit.variable(it))) },
                "hard clause violated by sample",
            )
        }
    }
}

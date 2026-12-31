package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.smtlib.SmtLibProblem
import com.eignex.klause.formats.smtlib.SmtValue
import com.eignex.klause.formats.smtlib.admitAssertions
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.DerivedSourceArm
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.execution.placesOf
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.plan.selectedFactorProjections
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.ExecutionSetting
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FiniteSourceArmsTest {
    @Test
    fun `a session refutation should refute the finite problem`() {
        val script = admitAssertions(
            "(or p q)", "(or p (not q))", "(or (not p) q)", "(or (not p) (not q))", bools = "p q",
        )

        assertIs<SolveResult.Unsat>(script.decideByArms().first)
    }

    @Test
    fun `columns the lowering introduced should be completed around a session model`() {
        val script = admitAssertions(
            "(<= 0 x 40)", "(not p)", "(= (mod x 7) 3)", "(= (ite p x (div x 2)) 12)", bools = "p", ints = "x",
        )
        assertTrue(script.model.numIntVars > script.intVarNames.size)

        assertEquals(24L, script.witnessByArms().intValue(script.intVarNames.getValue("x")))
    }

    @Test
    fun `a session model of bit vectors should be completed to a witness`() {
        val script = admitSmt(
            "(declare-const x (_ BitVec 4)) (declare-const y (_ BitVec 4)) (assert (= (bvmul x y) #b1111)) " +
                "(assert (bvult #b0001 x)) (assert (bvult x y)) (assert (bvult y #b0111))",
        )

        val model = script.reconstructModel(script.witnessByArms())

        assertEquals(listOf("0011", "0101").map { SmtValue.BitVector(it) }, model.values.map { it.second })
    }

    @Test
    fun `the reads of an array should be completed around the bit vectors of a session model`() {
        val script = admitSmt(
            "(declare-const a (Array (_ BitVec 2) (_ BitVec 4))) (declare-const i (_ BitVec 2)) " +
                "(assert (= (select a i) #b0110)) (assert (bvult #b10 i))",
        )

        val model = script.reconstructModel(script.witnessByArms())

        assertEquals(SmtValue.BitVector("11"), model.values.single { it.first.name == "i" }.second)
    }

    @Test
    fun `a completed point should lift through presolve to a source witness`() {
        val script = admitAssertions(
            "(<= 0 x 5)", "(<= 0 y 9)", "(<= 0 z 9)", "(= y (+ x 3))", "(= (+ (* 2 y) (* 3 z)) 23)", ints = "x y z",
        )

        val witness = script.witnessByArms(PresolveConfig.parse("off,+affine"))

        val (x, y, z) = listOf("x", "y", "z").map { witness.intValue(script.intVarNames.getValue(it)) }
        assertEquals(x + 3L, y)
        assertEquals(23L, 2L * y + 3L * z)
    }

    @Test
    fun `a request for more than one plain solution should leave the arms out`() {
        val source = admitAssertions("(<= 0 x 9)", "(<= 0 y 9)", "(< x y)", ints = "x y").source
        val cost = LinearObjective(intCoefficients = longArrayOf(1, 0))

        for (invocation in listOf(
            prepareSource(source, ExecutionOperation.ENUMERATE, FiniteEngine.MIXED),
            prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, cost),
        )) {
            val request = SourceExecutionRequest(invocation, ExecutionOptions()).finite()
            val preparation = invocation.prepareFinite()

            assertNull(request.sourceArms(TheoryParams(), preparation), "${invocation.operation}")
        }
    }

    @Test
    fun `a finite solve should run the session beside its engines`() {
        val script = admitAssertions("(<= 0 x 9)", "(<= 0 y 9)", "(< x y)", ints = "x y")

        assertEquals(script.solve(sourceArm = false).armCount() + 1, script.solve(sourceArm = true).armCount())
    }

    @Test
    fun `a finite minimization should run the session beside its engines`() {
        val script = admitSmt("(declare-const x Int) (assert (<= 0 x 9)) (assert (or (= x 3) (>= x 5))) (minimize x)")
        val invocation = prepareSource(
            script.source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, script.objective?.toLinearObjective(),
        )

        val (plain, withArm) = listOf(false, true).map { sourceArm ->
            val request = SourceExecutionRequest(
                invocation,
                executionOptions = ExecutionOptions(ExecutionOption.sourceArm(sourceArm)),
                presolveConfig = PresolveConfig.NONE,
            )
            assertIs<FiniteSolveOutcome.Completed>(assertFinite(SourceSetup.execute(request)).outcome)
        }

        assertEquals(FiniteSolveVerdict.OPTIMAL, withArm.verdict)
        assertEquals(plain.armCount() + 1, withArm.armCount())
    }

    @Test
    fun `a session should prove the optimum of an objective that presolve rewrites`() {
        val script = admitSmt(
            "(declare-const x Int) (declare-const y Int) (assert (<= 0 x 5)) (assert (<= 0 y 20)) " +
                "(assert (= y (+ (* 2 x) 3))) (assert (>= y 6)) (minimize y)",
        )
        val invocation = prepareSource(
            script.source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, script.objective?.toLinearObjective(),
        )
        val preparation = invocation.prepareFinite(PresolveConfig.parse("off,+affine"))
        val arms = assertNotNull(
            SourceExecutionRequest(invocation, ExecutionOptions()).finite().sourceArms(TheoryParams(), preparation),
        )
        val problem = preparation.executableProblem()
        val plan = problem.prepareExecutionPlan(preferFinite = true)
        val binding = EngineInvocation(
            plan, ModelIdentity.of(problem, preparation.objective), preparation.objective,
        )
        val factory = arms.factories(0, binding, { BacktrackSolver(problem) }, toleranceCheck = null).single()

        val result = factory.materialize(plan, PortfolioWorkerSlot(0, 0L, ExecutionControl.Never, null, 1, setOf(0)))
            .use { worker ->
                assertNotNull(worker.newResumableSearch { Double.POSITIVE_INFINITY })
                    .use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { } }
            }

        val optimum = preparation.reconstruct(assertIs<MinimizeResult.Optimal>(result).sample)
        assertEquals(7L, optimum.intValue(script.intVarNames.getValue("y")))
    }

    @Test
    fun `each independent block of a finite solve should run a session of its own`() {
        val script = admitAssertions(
            "(<= 0 x 9)", "(<= 0 y 9)", "(< x y)", "(<= 0 u 9)", "(<= 0 v 9)", "(< u v)", ints = "u v x y",
        )

        assertEquals(script.solve(sourceArm = false).armCount() + 2, script.solve(sourceArm = true).armCount())
    }

    @Test
    fun `a block should keep the conjuncts over columns presolve took from it`() {
        val divided = DividedScript()

        assertIs<SolveResult.Unsat>(divided.decideBlockOf("p"))
    }

    @Test
    fun `a block should be completed in its own columns beside a refuted one`() {
        val divided = DividedScript()

        val sample = assertIs<SolveResult.Sat>(divided.decideBlockOf("r")).assignment

        assertTrue(sample.bools.any { it })
    }

    // The first five clauses contradict each other through columns the finite problem has lost.
    private class DividedScript {
        private val script = admitAssertions(
            "(or p a)", "(or (not a) b)", "(or (not a) (not b))", "(or (not p) c)", "(or (not p) (not c))",
            "(or r s)", bools = "p a b c r s",
        )
        private val lost = listOf("a", "b", "c").map { script.boolVarNames.getValue(it) }
        private val problem = script.model.numBoolVars.let { width ->
            Problem.of(width, 0, emptyArray(), arrayOf(clause("p", "c"), clause("r", "s"))).bake()
        }
        private val blocks = problem.selectedFactorProjections().independentLayout(ExecutionControl.Never).let {
            assertNotNull(it.selection.projectBlocks(it.groups, ExecutionControl.Never, includeUnused = false))
        }

        fun decideBlockOf(name: String): SolveResult? {
            val columns = VarRemap(IntArray(problem.numBoolVars) { if (it in lost) -1 else it }, IntArray(0))
            val arms = script.source.solveArms.take(1).map { arm ->
                DerivedSourceArm(arm, script.model) { columns.placesOf(script.model) }
            }
            val index = blocks.indexOfFirst { script.boolVarNames.getValue(name) in it.bools }
            val split = FiniteSourceArms(arms, TheoryParams()).split(blocks)
            return split[index].decide(blocks[index].selection.problem.bake())
        }

        private fun clause(vararg names: String) =
            Clause(IntArray(names.size) { Lit.make(script.boolVarNames.getValue(names[it]), true) })
    }

    private fun SmtLibProblem.solve(sourceArm: Boolean) = solve(ExecutionOption.sourceArm(sourceArm))

    private fun SmtLibProblem.solve(vararg settings: ExecutionSetting<*>): FiniteSolveOutcome.Completed {
        val request = SourceExecutionRequest(
            prepareSource(source, engine = FiniteEngine.MIXED),
            executionOptions = ExecutionOptions(*settings),
            presolveConfig = PresolveConfig.NONE,
        )
        val outcome = assertIs<FiniteSolveOutcome.Completed>(assertFinite(SourceSetup.execute(request)).outcome)
        assertEquals(FiniteSolveVerdict.SAT, outcome.verdict)
        return outcome
    }

    private fun FiniteSolveOutcome.Completed.armCount(): Int = stats.portfolio.arms.size

    // The verdict of the arms alone over the prepared problem, with the lift of its samples to the source.
    private fun SmtLibProblem.decideByArms(presolve: PresolveConfig? = null): Pair<SolveResult?, (Sample) -> Sample> {
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED)
        val preparation = invocation.prepareFinite(presolve)
        val request = SourceExecutionRequest(invocation, ExecutionOptions()).finite()
        val arms = assertNotNull(request.sourceArms(TheoryParams(), preparation))
        return arms.decide(preparation.executableProblem()) to preparation.reconstruct
    }

    private fun SmtLibProblem.witnessByArms(presolve: PresolveConfig? = null): Sample {
        val (result, lift) = decideByArms(presolve)
        return lift(assertIs<SolveResult.Sat>(result).assignment)
    }
}

// Runs the one arm of a script to its verdict over a finite problem.
private fun FiniteSourceArms.decide(problem: BakedProblem): SolveResult? {
    val plan = problem.prepareExecutionPlan(preferFinite = true)
    val binding = EngineInvocation(plan, ModelIdentity.of(problem))
    val factory = factories(0, binding, { BacktrackSolver(problem) }, toleranceCheck = null).single()
    val slot = PortfolioWorkerSlot(0, 0L, ExecutionControl.Never, null, 1, setOf(0))
    return factory.materialize(plan, slot).use { worker ->
        assertNotNull(worker.newResumableSolve()).use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) }
    }
}

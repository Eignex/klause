package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.formats.flatzinc.FlatZincProgram
import com.eignex.klause.formats.flatzinc.SolveDirective
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.prepareSourceExecution
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.validation.verifyCapturedRealTolerance
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IndependentFiniteComponentsRealTest {
    private val refusedBlockSource = """
        var -4.0..4.0: x :: output_var;
        var -4.0..4.0: y :: output_var;
        var 0..2: i :: output_var;
        var 0.0..2.0: fi;
        var bool: b1 :: output_var;
        var bool: b0 :: output_var;
        constraint int2float(i,fi);
        constraint float_lin_le([3.0,-0.5],[x,y],-2.5);
        constraint float_lin_lt([-3.0,3.0],[y,fi],-4.5);
        constraint float_lin_lt_reif([-3.0,-1.5],[x,y],-0.5,b1);
        constraint bool_clause([b1],[b0]);
    """.trimIndent()

    @Test
    fun `satisfiable float model with an independent clause should solve when a joined point is refused`() {
        val source = "$refusedBlockSource\nsolve satisfy;"
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.MIXED)) {
            val samples = ArrayList<Sample>()
            val (program, outcome) = solveFlatZinc(source, engine, PresolveConfig.DEFAULT, onSample = samples::add)

            assertEquals(FiniteSolveVerdict.SAT, outcome.verdict, "$engine")
            val witness = assertNotNull(outcome.bestSample ?: samples.lastOrNull(), "$engine")
            assertValidSourceWitness(program, witness)
            val i = witness.intValue(program.intVarsByName.getValue("i"))
            val b0 = witness.boolValue(program.boolVarsByName.getValue("b0"))
            val b1 = witness.boolValue(program.boolVarsByName.getValue("b1"))
            assertTrue(i in 0L..2L)
            assertTrue(b1 || !b0)
        }
    }

    @Test
    fun `optimization float model with an independent clause should recover when a joined point is refused`() {
        val source = "$refusedBlockSource\nsolve minimize i;"
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.MIXED)) {
            val improvements = ArrayList<Sample>()
            val (program, outcome) = solveFlatZinc(
                source,
                engine,
                PresolveConfig.DEFAULT,
                onSample = { improvements.add(it) },
                onImprovement = { improvements.add(it) },
            )

            assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict, "$engine")
            val witness = assertNotNull(outcome.bestSample, "$engine")
            assertValidSourceWitness(program, witness)
            assertEquals(0L, witness.intValue(program.intVarsByName.getValue("i")), "$engine")
            val objective = assertNotNull(program.sourceProgram.linearObjective())
            val scores = improvements.map(objective::evaluateExact)
            assertTrue(scores.zipWithNext().all { (a, b) -> b < a }, "$engine")
        }
    }

    @Test
    fun `independent blocks whose row scaling diverges from the whole model should stay whole`() {
        val source = """
            var 0..10: k1 :: output_var;
            var 0..10: k2 :: output_var;
            var 0..1: flag :: output_var;
            var 0.0..1.0: fflag;
            var 0.0..2.0: x :: output_var;
            constraint int_lin_le([100, 101], [k1, k2], 500);
            constraint int_lin_le([-1, -1], [k1, k2], -1);
            constraint int2float(flag, fflag);
            constraint float_lin_le([-0.5, -0.5], [x, fflag], -1.00000008);
            solve satisfy;
        """.trimIndent()
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.MIXED)) {
            val samples = ArrayList<Sample>()
            val (program, outcome) = solveFlatZinc(source, engine, PresolveConfig.NONE, onSample = samples::add)

            assertEquals(FiniteSolveVerdict.SAT, outcome.verdict, "$engine")
            val witness = assertNotNull(outcome.bestSample ?: samples.lastOrNull(), "$engine")
            assertValidSourceWitness(program, witness)
            assertEquals(1L, witness.intValue(program.intVarsByName.getValue("flag")), "$engine")
            val k1 = witness.intValue(program.intVarsByName.getValue("k1"))
            val k2 = witness.intValue(program.intVarsByName.getValue("k2"))
            assertTrue(k1 + k2 >= 1L)
            assertTrue(100L * k1 + 101L * k2 <= 500L)
        }
    }

    private fun solveFlatZinc(
        source: String,
        engine: FiniteEngine,
        presolve: PresolveConfig,
        onSample: (Sample) -> Unit = {},
        onImprovement: (Sample) -> Unit = {},
    ): Pair<FlatZincProgram, FiniteSolveOutcome.Completed> {
        val program = parseFlatZinc(source)
        val maximize = program.sourceProgram.solve is SolveDirective.Maximize
        val objective = program.sourceProgram.linearObjective()?.let { if (maximize) it.negated() else it }
        val invocation = program.prepareSourceExecution(
            SourceSetupRequest(
                program.sourceAttachment(),
                if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE,
                engine,
                objective = objective,
                maximize = maximize,
            ),
        )
        val request = SourceExecutionPolicy().finiteRequest(
            invocation.finiteShape(),
            engine,
            presolveConfig = presolve,
            cancellation = ExecutionControl.Never,
            randomSeed = 0L,
        )
        val outcome = request.complete({ onImprovement(it.sample) }, onSample)
        return program to outcome
    }

    private fun assertValidSourceWitness(program: FlatZincProgram, witness: Sample) {
        val policy = assertNotNull(program.problem.semantics.effective.feasibilityTolerance)
        assertIs<Verification.Accepted<*, *>>(
            verifyCapturedRealTolerance(
                program.problem,
                witness,
                policy,
                ExecutionControl.Never,
                integerRows = false,
            ),
        )
    }
}

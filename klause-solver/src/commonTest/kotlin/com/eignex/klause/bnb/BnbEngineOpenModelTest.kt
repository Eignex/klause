package com.eignex.klause.bnb

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbEngineOpenModelTest {
    @Test
    fun `a theory witness should leave its improving branch open across slices`() {
        val adapter = object : BnbTheoryAdapter {
            override val integralObjective = true
            override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()

            override fun evaluateNode(node: BnbNode, stop: ExecutionControl, shouldPause: (() -> Boolean)?) =
                object : BnbNodePoint {
                    override val objective = 1.0
                    override val certifiedBound = 1.0

                    override fun check(node: BnbNode, stop: ExecutionControl): BnbIncumbentCheck {
                        if (node.depth > 0) return BnbIncumbentCheck.Feasible(1.0, null, "child", canCloseLeaf = true)
                        val children = listOf(BnbBranchChild(adapterState = 1), BnbBranchChild(adapterState = 2))
                        val split = BnbBranch(children, BnbBranchSource.ADAPTER)
                        return BnbIncumbentCheck.Feasible(2.0, null, "root",
                            followUp = BnbIncumbentCheck.NeedsBranching(split))
                    }
                }
        }

        BnbEngine(adapter).use { engine ->
            assertNull(engine.runSlice(ExecutionControl.Never, sliceNodes = 1))
            assertEquals("root", engine.incumbentWitness)
            assertEquals(1.0, engine.globalDualBound)

            val optimum = assertIs<BnbTerminal.Optimal>(engine.run(ExecutionControl.Never))

            assertEquals("child", optimum.witness)
            assertEquals(1.0, optimum.objective)
        }
    }

    @Test
    fun `numerical open linear mps reaches the optimum without exact certification`() {
        val mpsText = """
            NAME          NUMBNB
            ROWS
             N  OBJ
             G  R1
             G  R2
             G  R4
            COLUMNS
                M1        'MARKER'                 'INTORG'
                X0        OBJ       3.0
                X0        R1        2.0
                X0        R2        2.0
                X1        OBJ       4.0
                X1        R1        2.0
                X1        R2        2.0
                X2        OBJ       5.0
                X2        R1        2.0
                X2        R2        2.0
                X3        OBJ       6.0
                X3        R4        2.0
                M2        'MARKER'                 'INTEND'
                Y0        OBJ       1.0
                Y0        R4        1.0
            RHS
                RHS1      R1        3.0
                RHS1      R2        3.0
                RHS1      R4        3.0
            BOUNDS
             UP BND       X0        1.0
             UP BND       X1        1.0
             UP BND       X2        1.0
             LO BND       X3        0.0
             LO BND       Y0        0.0
            ENDATA
        """.trimIndent()
        val parsed = requireNotNull(Mps.parse(mpsText).toLinearSourceProblem())
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val result = SourceSetup.execute(SourceExecutionRequest(invocation))
        val opt = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<com.eignex.klause.solver.open.OpenTheoryExecution.Optimize>(assertLinear(result)).result,
        )
        // R1: 2*(X0+X1+X2) >= 3 requires two of {X0,X1,X2} = 1 (cost 7); R4: 2*X3 + Y0 >= 3 -> Y0=3 (cost 3).
        assertEquals(BigFraction.ofLong(10L), result.linearSource?.incumbent?.objective)
        assertEquals(0L, opt.stats.smt.sourceLp.boundCertificationWork)
        assertEquals(0L, opt.stats.smt.sourceLp.conflictCertificationWork)
    }
}

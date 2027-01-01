package com.eignex.klause.solver.plan

import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import kotlin.test.Test
import kotlin.test.assertFalse

class VariablePartitionTest {

    private fun problemOf(numInts: Int, vararg factors: Factor) = intProblem(
        Array(numInts) { IntDomain(0, 10) },
        *factors,
    )

    @Test
    fun `column a CP-only factor only bounds should still be searched`() {
        // A theory owning the column could not see the CP factor that reads its bounds.
        val boundsOnly = cpOnlyFactor(MixedVars(boundInts = intArrayOf(0)))

        assertFalse(problemOf(1, boundsOnly).variablePartition().isTheoryEligible(0))
    }

    private fun cpOnlyFactor(variables: VarList) = object : Factor {
        override val variables: VarList = variables
        override fun remap(mapping: VarRemap): Factor = this
        override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.LINEAR) { int(0) }
    }
}

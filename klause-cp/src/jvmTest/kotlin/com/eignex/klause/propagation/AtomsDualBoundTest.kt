package com.eignex.klause.propagation

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class AtomsDualBoundTest(private val lower: Boolean, private val lazy: Boolean) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "lower={0}, lazy={1}")
        fun parameters(): List<Array<Boolean>> = listOf(
            arrayOf(false, false),
            arrayOf(false, true),
            arrayOf(true, false),
            arrayOf(true, true),
        )
    }

    @Test
    fun `dual bound atoms should resolve to the decided order literal on conflict`() {
        val state = recordingState(intProblem(arrayOf(IntDomain(0, 10))))
        if (!lazy) {
            if (lower) state.atomVarLe(0, 4) else state.atomVarGe(0, 6)
        }
        assertTrue(if (lower) state.setIntMinAsDecision(0, 5) else state.setIntMaxAsDecision(0, 5))
        val decidedAtom = if (lower) state.atomVarGe(0, 5) else state.atomVarLe(0, 5)
        val dualAtom = if (lower) state.atomVarLe(0, 4) else state.atomVarGe(0, 6)

        val result = state.conflictAnalyzer.analyzeConflictClause(
            intArrayOf(Lit.make(decidedAtom, false), Lit.make(dualAtom, true)),
        )

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(result)
        assertTrue(learned.asserting)
        assertEquals(0, learned.backjumpLevel)
        assertEquals(listOf(Lit.make(decidedAtom, false)), learned.literals.toList())
    }
}

package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.solver.presolve.PresolvePipeline
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class Xcsp3ConstraintClassesPresolveTest {
    private fun streamed(constraints: String): Problem = Xcsp3.parse(
        """<instance><variables><array id="x" size="[4]">0..3</array></variables>
            <constraints>$constraints</constraints></instance>""",
    ).problem

    private fun Problem.impliedWhere(predicate: (Factor) -> Boolean): Boolean {
        val index = factors.indexOfFirst(predicate)
        assertTrue(index >= 0)
        return impliedFactorMask?.get(index) == true
    }

    @Test
    fun `a recovered distinctness should be implied only when every source row is`() {
        val rows = listOf("ne(x[0],x[1])", "ne(x[0],x[2])", "ne(x[1],x[2])").map { "<intension>$it</intension>" }
        for ((inside, expected) in listOf(3 to true, 2 to false)) {
            val source = streamed(
                """<block class="symmetry-breaking">${rows.take(inside).joinToString("")}</block>""" +
                    rows.drop(inside).joinToString(""),
            )

            val problem = Presolver.runSource(source, PresolveConfig.parse("integer-structure")).problem
            assertEquals(1, problem.factors.count { it is AllDifferent && it.isAffine })
            assertEquals(expected, problem.impliedWhere { it is AllDifferent && it.isAffine })
        }
    }

    private val symmetricSource = """<instance><variables><array id="x" size="[3]">0..2</array>
        <var id="y">0..1</var></variables><constraints><allDifferent>x[]</allDifferent>
        <instantiation class="C"><list>y</list><values>0</values></instantiation></constraints></instance>"""

    private fun symmetryFires(classes: String, override: Boolean?): Boolean {
        val overrides = PresolvePass.entries.filter { it != PresolvePass.BREAK_SYMMETRIES }.associateWith { false }
        val config = PresolveConfig(
            overrides = if (override == null) overrides else overrides + (PresolvePass.BREAK_SYMMETRIES to override),
        )
        val problem = Xcsp3.parse(symmetricSource.replace("\"C\"", "\"$classes\"")).problem
        return PresolvePipeline.run(problem, null, config, false).problem.factors.any { it is SymmetryHandling }
    }

    @Test
    fun `automatic symmetry breaking should defer to a classified source`() {
        assertTrue(symmetryFires("channeling", override = null))
        assertFalse(symmetryFires("symmetry-breaking", override = null))
    }

    @Test
    fun `an explicit symmetry override should still run over a classified source`() {
        assertTrue(symmetryFires("symmetry-breaking", override = true))
    }
}

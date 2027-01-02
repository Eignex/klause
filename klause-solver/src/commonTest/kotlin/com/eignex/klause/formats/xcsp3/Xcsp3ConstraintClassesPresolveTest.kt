package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.PresolvePipeline
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class Xcsp3ConstraintClassesPresolveTest {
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

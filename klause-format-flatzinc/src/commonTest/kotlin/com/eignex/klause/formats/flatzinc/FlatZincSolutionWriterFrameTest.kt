package com.eignex.klause.formats.flatzinc

import com.eignex.klause.solution.Sample
import kotlin.test.Test
import kotlin.test.assertFailsWith

class FlatZincSolutionWriterFrameTest {
    @Test
    fun `solution rendering should reject a foreign coordinate frame`() {
        val program = parseFlatZinc("var 0.0..1.0: x; solve satisfy;")
        val other = parseFlatZinc("var 0.0..1.0: x; solve satisfy;")
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.25))
            .withCoordinateFrame(other.problem)

        assertFailsWith<IllegalArgumentException> { writeFlatZincSolution(program, sample) }
    }
}

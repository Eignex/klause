package com.eignex.klause.formats.xcsp3

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.propagate
import kotlin.test.Test
import kotlin.test.assertIs

class Xcsp3GlobalsChannelTest {
    @Test
    fun `partial channel detects too few distinct target positions at the root`() {
        val parsed = parse(
            """<channel><list startIndex="3">x[]</list><list startIndex="7">y[]</list></channel>""",
            """<array id="x" size="[3]">7..8</array><array id="y" size="[4]">3..5</array>""",
        )

        assertIs<PropagationResult.Unsat>(parsed.problem.propagate())
    }
}

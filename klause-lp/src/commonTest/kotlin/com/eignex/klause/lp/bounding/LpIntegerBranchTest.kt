package com.eignex.klause.lp.bounding

import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LpIntegerBranchTest {
    @Test
    fun `source integer splits should preserve arbitrary precision and finite adapters should decline overflow`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(4))
        val threshold = bigIntOf(Long.MAX_VALUE) + BIG_ONE
        val value = BigFraction.ofInteger(threshold) + BigFraction.ofLong(2).reciprocal()

        val alternatives = assertNotNull(lpIntegerBranch(9, value, session, registered = true))

        val left = assertIs<RegisteredTheoryDecision>(assertIs<SearchDecision.Theory>(alternatives[0]).decision)
        val right = assertIs<RegisteredTheoryDecision>(assertIs<SearchDecision.Theory>(alternatives[1]).decision)
        assertEquals(8, left.literal)
        assertEquals(BigFraction.ofInteger(threshold), assertIs<SourceBoundAtom>(left.payload).threshold)
        assertEquals(
            BigFraction.ofInteger(threshold + BIG_ONE),
            assertIs<SourceBoundAtom>(right.payload).threshold,
        )
        assertNull(lpIntegerBranch(9, value, session, registered = false))
        assertNull(lpIntegerBranch(9, BigFraction.ONE, session, registered = true))
        val exhausted = SearchSession(emptyList(), atoms = SearchAtomRegistry(4, maxAtoms = 0))
        assertNull(lpIntegerBranch(9, value, exhausted, registered = true))
    }
}

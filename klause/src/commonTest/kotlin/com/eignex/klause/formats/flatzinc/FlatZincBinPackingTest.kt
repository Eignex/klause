package com.eignex.klause.formats.flatzinc

import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class FlatZincBinPackingTest {
    @Test
    fun `repeated assignments count every item against the same capacity`() {
        val source = "var 1..2: x; constraint fzn_bin_packing(3,[x,x],[2,2]); solve satisfy;"

        assertIs<SolveResult.Unsat>(solveFlatZinc(source))
    }

    @Test
    fun `bin packing should allow loads equal to capacity including zero`() {
        for (args in listOf("3000000000,[-4,-4],[3000000000,0]", "0,[],[]")) {
            val source = "constraint fzn_bin_packing($args); solve satisfy;"
            assertIs<SolveResult.Sat>(solveFlatZinc(source), args)
        }
    }

    @Test
    fun `packing rejects malformed arrays and negative parameters`() {
        for (args in listOf("1,[],[1]", "-1,[1],[1]", "1,[1],[-1]")) {
            assertFailsWith<FlatZincParseException> {
                parseFlatZinc("constraint fzn_bin_packing($args); solve satisfy;")
            }
        }
        parseFlatZinc("constraint fzn_bin_packing(1,[1],[1]); solve satisfy;")
    }
}

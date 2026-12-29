package com.eignex.klause.formats.flatzinc

import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class FlatZincBinPackingTest {
    @Test
    fun `three heavy items cannot share two sparse bin labels`() {
        val source = """
            var {1,8}: x;
            var {1,8}: y;
            var {1,8}: z;
            constraint fzn_bin_packing(3,[x,y,z],[2,2,2]);
            solve satisfy;
        """.trimIndent()

        assertIs<SolveResult.Unsat>(solveFlatZinc(source))
    }

    @Test
    fun `repeated assignments count every item against the same capacity`() {
        val source = "var 1..2: x; constraint fzn_bin_packing(3,[x,x],[2,2]); solve satisfy;"

        assertIs<SolveResult.Unsat>(solveFlatZinc(source))
    }

    @Test
    fun `a full bin can take a zero weight item with a wide capacity`() {
        val source = "constraint fzn_bin_packing(3000000000,[-4,-4],[3000000000,0]); solve satisfy;"

        assertIs<SolveResult.Sat>(solveFlatZinc(source))
    }

    @Test
    fun `an empty packing fits zero capacity`() {
        assertIs<SolveResult.Sat>(solveFlatZinc("constraint fzn_bin_packing(0,[],[]); solve satisfy;"))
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

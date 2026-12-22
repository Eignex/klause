package com.eignex.klause.localsearch

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.localsearch.strategy.Cbls
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class PartitionRelocationTest : RuntimeInitializedTest() {
    @Test
    fun `feasible descent should relocate and relabel while updating equality channels`() {
        val result = pickRelocation()

        assertEquals(listOf(1L, 2L, 1L, 2L, 3L), assertNotNull(result))
    }

    @Test
    fun `relocation should decline when a linked member cannot take the canonical label`() {
        assertNull(pickRelocation(copyDomain = "{1,3}"))
    }

    @Test
    fun `relocation should decline when the final label changes a caller pin`() {
        assertNull(pickRelocation(pin = "e" to 2L))
    }

    @Test
    fun `relocation should decline when the caller excludes the final label`() {
        assertNull(pickRelocation(excludeCanonicalLabel = true))
    }

    @Test
    fun `relocation should decline when the final equality changes a Boolean pin`() {
        assertNull(pickRelocation(pinIndicator = true))
    }

    @Test
    fun `relocation should reconcile an equality reading a changed prefix maximum`() {
        val result = pickRelocation(prefixChannel = true)

        assertEquals(listOf(1L, 2L, 1L, 2L, 3L), assertNotNull(result))
    }

    @Test
    fun `relocation should carry a maintained member of the equality class`() {
        val result = pickRelocation(maintainedAlias = true)

        assertEquals(listOf(1L, 2L, 1L, 2L, 3L), assertNotNull(result))
    }

    private fun pickRelocation(
        copyDomain: String = "1..3",
        pin: Pair<String, Long>? = null,
        pinIndicator: Boolean = false,
        prefixChannel: Boolean = false,
        maintainedAlias: Boolean = false,
        excludeCanonicalLabel: Boolean = false,
    ): List<Long>? {
        val program = parseFlatZinc(
            """
            var 1..3: a;
            var 1..3: b;
            var 1..3: c;
            var 1..3: d;
            var 1..3: e;
            var $copyDomain: copy;
            var 1..2: h2;
            var 1..3: h3;
            var 1..3: h4;
            var 1..3: h5;
            var bool: together;
            var 0..1: cost;
            ${if (prefixChannel) "var bool: samePrefix;" else ""}
            constraint int_max(a, 0, 1) :: klause_symmetry;
            constraint int_max(b, 1, h2) :: klause_symmetry :: defines_var(h2);
            constraint int_max(c, h2, h3) :: klause_symmetry :: defines_var(h3);
            constraint int_lin_le([1,-1], [h3,h2], 1) :: klause_symmetry;
            constraint int_max(d, h3, h4) :: klause_symmetry :: defines_var(h4);
            constraint int_lin_le([1,-1], [h4,h3], 1) :: klause_symmetry;
            constraint int_max(e, h4, h5) :: klause_symmetry :: defines_var(h5);
            constraint int_lin_le([1,-1], [h5,h4], 1) :: klause_symmetry;
            constraint int_lin_eq([1,-1], [d,copy], 0) ${if (maintainedAlias) ":: defines_var(copy)" else ""};
            constraint int_ne(copy, e);
            constraint int_ne(a, b);
            constraint int_eq_reif(b, d, together);
            ${if (prefixChannel) "constraint int_eq_reif(h4, e, samePrefix);" else ""}
            constraint bool2int(together, cost);
            solve maximize cost;
            """.trimIndent(),
        )
        val ids = program.intVarsByName
        val together = program.boolVarsByName.getValue("together")
        var assumptions = Assumptions.None.withInt(ids.getValue("b"), 2L)
        if (pin != null) assumptions = assumptions.withInt(ids.getValue(pin.first), pin.second)
        if (pinIndicator) assumptions = assumptions.withBool(together, false)
        if (excludeCanonicalLabel) assumptions = assumptions.withIntHole(ids.getValue("copy"), 2L)
        val state = LocalSearchState(program.problem.bake(), Random(5), assumptions)
        for (variable in 0 until state.problem.numIntVars) {
            state.assignment.setInt(variable, state.rootDomains[variable].min)
        }
        for ((name, variable) in ids) {
            state.assignment.setInt(variable, when (name) {
                "a", "c" -> 1L
                "b", "e", "h2", "h3" -> 2L
                "d", "copy", "h4", "h5" -> 3L
                else -> state.rootDomains[variable].min
            })
        }
        if (maintainedAlias) {
            val definitions = assertNotNull(DefinitionalSweep.fromSource(state.problem, program.definitionHints))
            state.invariants = definitions.network(state.problem.numIntVars, state.problem.numBoolVars)
        }
        state.recompute()
        assertEquals(0L, state.cost)
        val coefficients = LongArray(state.problem.numIntVars)
        coefficients[ids.getValue("cost")] = -1L
        state.shaping.objective = LinearObjective(intCoefficients = coefficients)
        val strategy = Cbls(satisfiedSampleCount = 0, pairSwapCap = 0)
        repeat(8) {
            val move = strategy.pickMove(state) ?: return@repeat
            state.apply(move)
            assertEquals(0L, state.cost)
            assertEquals(2L, state.assignment.intValue(ids.getValue("copy")))
            assertEquals(1L, state.assignment.intValue(ids.getValue("cost")))
            return listOf("a", "b", "c", "d", "e").map { state.assignment.intValue(ids.getValue(it)) }
        }
        return null
    }
}

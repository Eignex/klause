package com.eignex.klause.propagation.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.factor.global.internals.InverseCache
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.recordingState
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class InversePropagatorBoundsConflictTest {

    @Test
    fun `inverse bounds fallback should cite the hall interval instead of all variables on gap skipping conflict`() {
        val n = DEFAULT_DOMAIN_WALK_CAP.toInt() + 1
        val full = IntDomain(0L, (n - 1).toLong())
        val sparse = IntDomain(2, 6).excludeValue(3).excludeValue(4).excludeValue(5)
        val domains = Array(2 * n) { idx ->
            when (idx) {
                0, 1 -> IntDomain(1, 3)
                2, 3 -> IntDomain(5, 7)
                4 -> sparse
                else -> full
            }
        }
        val f = IntArray(n) { it }
        val g = IntArray(n) { n + it }
        val problem = intProblem(Inverse(f, g), *domains)
        val state = recordingState(problem, level = 1)
        // Mark channel closure initialized so propagate walks only the dirty rows before entering reginFilter.
        state.refPayload[0] = InverseCache().also { it.initialized = true }
        check(
            state.tightenIntMax(0, 2) && state.tightenIntMax(1, 2) &&
                state.tightenIntMin(2, 6) && state.tightenIntMin(3, 6) &&
                state.tightenIntMax(5, 10),
        )
        state.currentFactor = 0

        assertFalse(state.factorAt(0).propagate(state, 0))
        val reason = assertNotNull(state.factorAt(0).conflictReason(state, 0))
        val cited = state.citedAtoms(reason).toSet()

        assertEquals(
            setOf(
                Triple(2, AtomKind.GE, 6L),
                Triple(3, AtomKind.GE, 6L),
                Triple(4, AtomKind.GE, 6L),
            ),
            cited,
        )
        assertTrue(cited.none { it.first == 5 }, "unrelated variable must not be cited")
    }
}

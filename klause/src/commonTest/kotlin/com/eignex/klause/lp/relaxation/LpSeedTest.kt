package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpSeedTest {
    @Test
    fun `lpSeed over an open model should lie at the relaxation point inside the box`() {
        val open = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        val model = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(0, 0), open, open),
            factors = arrayOf<Factor>(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 40),
                Linear(intArrayOf(1, -1), intArrayOf(1, 0), LinearOp.EQ, 2),
            ),
        )
        val box = arrayOf(IntDomain(-1000, 1000), IntDomain(-1000, 1000))

        val seed = assertNotNull(model.lpSeed(box, ExecutionControl.Never))

        assertEquals(40L, seed.ints[0])
        assertEquals(42L, seed.ints[1])
    }

    @Test
    fun `lpSeed should solve wide box rows without shifting overflow`() {
        // 27300000000·x0 ≤ 0 with x0's box starting at −2^30: native column bounds avoid shifting rhs.
        val open = Bits(1).also { it.set(0) }
        val model = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), open, open),
            factors = arrayOf<Factor>(Linear(longArrayOf(27_300_000_000L), intArrayOf(0), LinearOp.LE, 0L)),
        )

        val seed = assertNotNull(model.lpSeed(arrayOf(IntDomain(-(1L shl 30), 1L shl 30)), ExecutionControl.Never))

        assertTrue(seed.ints[0] in -(1L shl 30)..0L)
    }
}

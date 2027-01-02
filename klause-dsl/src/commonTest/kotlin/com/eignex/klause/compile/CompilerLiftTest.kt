package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntDomainSpec
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntPower
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSum
import com.eignex.klause.propagation.bake
import com.eignex.klause.schema.abs
import com.eignex.klause.schema.div
import com.eignex.klause.schema.element
import com.eignex.klause.schema.max
import com.eignex.klause.schema.min
import com.eignex.klause.schema.plus
import com.eignex.klause.schema.rem
import com.eignex.klause.schema.times
import com.eignex.klause.schema.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CompilerLiftTest {
    @Test
    fun `materialized affine operands should preserve repeated terms`() {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())
        val x = lowering.newInt(-2, 2, "x")
        val expression = IntSum(listOf(IntRef("x"), IntRef("x"), IntLit(1)))

        val result = lowering.materializeIntVar(lowering.lift(expression))
        val samples = BacktrackSolver(lowering.buildProblem().bake())
            .enumerate(BacktrackParams(randomSeed = 0)).toList()

        assertEquals(5, samples.size)
        for (sample in samples) assertEquals(2 * sample.intValue(x) + 1, sample.intValue(result))
    }

    @Test
    fun `materialization should keep a constant at the signed 32 bit limit`() {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())

        val result = lowering.materializeIntVar(IntLit(Int.MIN_VALUE))

        assertEquals(IntDomain(Int.MIN_VALUE.toLong(), Int.MIN_VALUE.toLong()), lowering.intDomains[result])
    }

    @Test
    fun `wide integer sums should preserve cancellation before narrowing`() {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())
        for ((name, value) in listOf("x" to Long.MAX_VALUE, "y" to 1L, "z" to -Long.MAX_VALUE)) {
            lowering.newInt(value, value, name)
        }
        val sum = IntSum(listOf(IntRef("x"), IntRef("y"), IntRef("z")))

        val domain = lowering.domainOf(affine(lowering.lift(sum)))

        assertEquals(IntDomain(1, 1), domain)
    }

    @Test
    fun `an open product should keep its finite negative corner`() {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())
        lowering.bindIntName("x", lowering.declareIntDomain(IntDomainSpec(lower = -4L)))
        lowering.bindIntName("y", lowering.declareIntDomain(IntDomainSpec(0L, 2L)))

        val product = assertIs<IntColumn>(lowering.lift(IntRef("x") * IntRef("y")))
        val bounds = lowering.buildProblem().intBounds

        assertEquals(-8L, bounds.lower(product.id))
        assertTrue(bounds.isOpenUpper(product.id))
    }

    @Test
    fun `a minimum with one lower ray should stay open below`() =
        assertOpenSides(IntRef("x").min(IntRef("y")), lower = true, upper = false)

    @Test
    fun `a maximum with one upper ray should stay open above`() =
        assertOpenSides(IntRef("x").max(IntRef("y")), lower = false, upper = true)

    @Test
    fun `an absolute value should reflect the open negative ray`() =
        assertOpenSides(IntRef("x").abs(), lower = false, upper = true)

    @Test
    fun `an odd power should preserve an open lower side`() =
        assertOpenSides(IntPower(IntRef("x"), 3), lower = true, upper = false)

    @Test
    fun `an even power should reflect an open lower side`() =
        assertOpenSides(IntPower(IntRef("x"), 2), lower = false, upper = true)

    @Test
    fun `opposite sign rays should have a product open below`() =
        assertOpenSides(IntRef("x") * IntRef("y"), lower = true, upper = false)

    @Test
    fun `a negative divisor should reflect an open lower side`() =
        assertOpenSides(IntRef("x") / -2, lower = false, upper = true)

    @Test
    fun `an unbounded divisor should allow the entire negative dividend as remainder`() =
        assertOpenSides(IntRef("x") % IntRef("y"), lower = true, upper = false)

    @Test
    fun `selecting between opposite rays should leave both sides open`() =
        assertOpenSides(element(IntLit(0), listOf(IntRef("x"), IntRef("y"))), lower = true, upper = true)

    @Test
    fun `a negative affine coefficient should reverse the selected open side`() =
        assertOpenSides(element(IntLit(0), listOf(-IntRef("x") + 1)), lower = false, upper = true)

    private fun assertOpenSides(term: IntExpr, lower: Boolean, upper: Boolean) {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())
        lowering.bindIntName("x", lowering.declareIntDomain(IntDomainSpec(upper = -1L)))
        lowering.bindIntName("y", lowering.declareIntDomain(IntDomainSpec(lower = 1L)))
        val id = assertIs<IntColumn>(lowering.lift(term)).id
        val bounds = lowering.buildProblem().intBounds
        assertEquals(lower to upper, bounds.isOpenLower(id) to bounds.isOpenUpper(id), term.toString())
    }
}

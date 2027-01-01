package com.eignex.klause.schema

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.compile.compile
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntScale
import com.eignex.klause.model.IntSum
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class IntOperatorsTest {
    @Test
    fun `concatenated sums should snapshot supplied lists and preserve order and repeats`() {
        val x = IntRef("x")
        val supplied = mutableListOf<IntExpr>(IntLit(1), x)
        val prefix = IntSum(supplied) + x
        val sum = (IntLit(0) + prefix) + (prefix + IntLit(2))
        supplied.clear()

        assertEquals(IntSum(listOf(IntLit(0), IntLit(1), x, x, IntLit(1), x, x, IntLit(2))), sum)
        assertEquals(IntSum(listOf(IntLit(1), x, x)), prefix)
    }

    @Test
    fun `a long left fold should expose one ordered list of summands`() {
        var sum: IntExpr = IntLit(0)
        for (i in 1..1024) sum += i

        assertEquals((0..1024).map { IntLit(it) }, assertIs<IntSum>(sum).children)
    }

    @Test
    fun `negating an Int MIN_VALUE literal should keep its exact magnitude`() {
        assertEquals(IntScale(-1, IntLit(Int.MIN_VALUE)), -IntLit(Int.MIN_VALUE))
    }

    @Test
    fun `negating an Int MIN_VALUE coefficient should keep its exact magnitude`() {
        val scaled = IntScale(Int.MIN_VALUE, IntRef("x"))
        assertEquals(IntScale(-1, scaled), -scaled)
    }

    @Test
    fun `subtracting the smallest negatable constant should fold to Int MAX_VALUE`() {
        val x = IntRef("x")
        assertEquals(IntSum(listOf(x, IntLit(Int.MAX_VALUE))), x - (Int.MIN_VALUE + 1))
    }

    @Test
    fun `subtracting Int MIN_VALUE should refute an upper bound instead of wrapping`() {
        class S : VariableSchema() {
            val x by intVar(min = 0, max = 10)
            val cap by constraint { x - Int.MIN_VALUE le 0 }
        }

        val result = BacktrackSolver(S().compile().problem.bake()).solve(BacktrackParams(randomSeed = 0))

        assertIs<SolveResult.Unsat>(result)
    }
}

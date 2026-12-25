package com.eignex.klause.presolve

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class XorUnitsTest {
    private val xorConfig = PresolveConfig.parse("off,+xor-units").withEffort(maxRounds = 1)

    private fun derived(problem: Problem): Problem =
        Presolver.runSource(problem, xorConfig).problem

    @Test
    fun `source pins should refute exactly the incompatible sibling parities`() {
        for (c in listOf(false, true)) {
            for (d in listOf(false, true)) {
                val problem = Problem(4, 0, emptyArray(), listOf(
                    Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)), 0),
                    Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true)), 0),
                    Clause(intArrayOf(Lit.make(2, c))),
                    Clause(intArrayOf(Lit.make(3, d))),
                ))
                val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

                val result = XorUnits.deriveOnMatrix(matrix, matrix.newCursor())

                assertEquals(c != d, result.infeasible, "c=$c d=$d")
                if (c == d) assertFalse(result.changed, "c=$c d=$d")
            }
        }
    }

    @Test
    fun `constant xor rows should respect signed repeated literal parity`() {
        for (positive in listOf(false, true)) {
            for (target in 0..1) {
                for (fixed in listOf(null, false, true)) {
                    val problem = Problem(1, 0, emptyArray(), listOf(
                        Xor(intArrayOf(Lit.make(0, true), Lit.make(0, positive)), target),
                    ) + if (fixed == null) emptyList() else listOf(Clause(intArrayOf(Lit.make(0, fixed)))))
                    val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

                    val result = XorUnits.deriveOnMatrix(matrix, matrix.newCursor())
                    val expectInfeasible = target != (if (positive) 0 else 1)

                    assertEquals(expectInfeasible, result.infeasible)
                    if (!expectInfeasible) assertFalse(result.changed)
                }
            }
        }
    }

    @Test
    fun `substitution should derive signed units once while cancelling repeated literals`() {
        for (value in listOf(false, true)) {
            for (pinPositive in listOf(false, true)) {
                for (freePositive in listOf(false, true)) {
                    val problem = Problem(4, 0, emptyArray(), listOf(
                        Xor(intArrayOf(
                            Lit.make(0, pinPositive), Lit.make(1, freePositive),
                            Lit.make(2, true), Lit.make(2, true), Lit.make(3, true), Lit.make(3, false),
                        ), 0),
                        Clause(intArrayOf(Lit.make(0, value))),
                    ))
                    val expected = value xor !pinPositive xor !freePositive xor true

                    val once = Presolver.runSource(problem, xorConfig)
                    val again = Presolver.runSource(once.problem, xorConfig)

                    assertEquals(listOf(Lit.make(0, value), Lit.make(1, expected)), unitLiterals(once.problem))
                    assertTrue(once.rebuild.isEmpty)
                    assertTrue(again.passesFired.isEmpty())
                    assertFalse(again.infeasible)
                    assertTrue(again.rebuild.isEmpty)
                }
            }
        }
    }

    @Test
    fun `finite root implied pins should supply new units without republishing established pins`() {
        for (value in listOf(false, true)) {
            val source = Problem(5, 0, emptyArray(), listOf(
                Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)), 0),
                Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true)), 0),
                Clause(intArrayOf(Lit.make(4, value))),
                Clause(intArrayOf(Lit.make(4, !value), Lit.make(2, value))),
            ))
            val baked = source.bake()
            assertEquals(value, assertIs<PropagationResult.Implied>(baked.rootDeductions).boolValueOrNull(2))
            assertTrue(Presolver.runSource(source, xorConfig).passesFired.isEmpty())

            val presolved = Presolver.run(baked, xorConfig)
            val addedUnits = presolved.problem.factors.drop(baked.factors.size)
                .filterIsInstance<Clause>().map { it.literals.single() }

            assertEquals(listOf(Lit.make(3, value)), addedUnits)
            assertTrue(Presolver.run(presolved.problem, xorConfig).passesFired.isEmpty())
        }
    }

    @Test
    fun `fixed integer rows should refute exactly the incompatible constant parity`() {
        for (fixed in listOf(-3L, 0L, 2L)) {
            for (bound in 0L..1L) {
                val problem = Problem(0, 1, arrayOf(IntDomain(fixed, fixed)), listOf(
                    Linear(longArrayOf(1L), intArrayOf(0), LinearOp.EQ, bound),
                ))
                val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

                val result = XorUnits.deriveOnMatrix(matrix, matrix.newCursor())
                val expectInfeasible = (fixed and 1L) != bound

                assertEquals(expectInfeasible, result.infeasible)
                if (!expectInfeasible) assertFalse(result.changed)
            }
        }
    }

    @Test
    fun `interrupted collection and elimination should publish no partial deductions`() {
        val problem = Problem(4, 0, emptyArray(), listOf(
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)), 0),
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true)), 0),
            Clause(intArrayOf(Lit.make(2, true))),
        ))
        for (limit in listOf(0L, 1L, 5L, 11L, 17L)) {
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
            val budget = PresolveBudget(limit)

            val result = XorUnits.deriveOnMatrix(
                matrix, matrix.newCursor(), budget.orSpent(ExecutionControl.Never),
            )

            assertFalse(result.changed, "limit=$limit")
            assertFalse(result.infeasible)
            assertTrue(result.interrupted, "limit=$limit")
            assertTrue(matrix.composedRebuilds().isEmpty)
        }
        assertEquals(listOf(Lit.make(3, true)), unitLiterals(derived(problem)).filter { Lit.variable(it) == 3 })
    }

    @Test
    fun `elimination across rows should derive a unit no single xor shows`() {
        val problem = boolProblem(
            3,
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true)), targetParity = 0),
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)), targetParity = 1),
        )
        val out = derived(problem)
        assertEquals(listOf(Lit.make(2, true)), unitLiterals(out))
    }

    @Test
    fun `a contradictory xor system should refute the model`() {
        val problem = boolProblem(
            1,
            Xor(intArrayOf(Lit.make(0, true)), targetParity = 1),
            Xor(intArrayOf(Lit.make(0, true)), targetParity = 0),
        )

        assertTrue(Presolver.run(problem.bake(), xorConfig).infeasible)
    }

    @Test
    fun `an equality parity should force its 0-1 column whatever form its coefficients take`() {
        val wideOdd = parseBigInt("18446744073709551617")
        val wideEven = parseBigInt("36893488147419103232")
        val cases = listOf(
            // -x - 2y = -1: negative coefficients and bound.
            listOf(IntDomain(0, 1), IntDomain(-10, 10)) to
                Linear(longArrayOf(-1L, -2L), intArrayOf(0, 1), LinearOp.EQ, -1L),
            // (2^64 + 1)x + 2^65·y = 1: a row past 64 bits.
            listOf(IntDomain(0, 1), IntDomain(-10, 10)) to
                Linear(intArrayOf(0, 1), arrayOf(wideOdd, wideEven), LinearOp.EQ, BIG_ONE),
            // f + x + 2y = 1 with f fixed at 1, so x is even.
            listOf(IntDomain(0, 1), IntDomain(-10, 10), IntDomain(1, 1)) to
                Linear(longArrayOf(1L, 2L, 1L), intArrayOf(0, 1, 2), LinearOp.EQ, 1L),
        )
        for ((index, case) in cases.withIndex()) {
            val (domains, row) = case
            val problem = Problem(0, domains.size, domains.toTypedArray(), listOf<Factor>(row))
            val expected = if (index == 2) 0L else 1L

            val out = derived(problem)

            assertEquals(expected to expected, out.intBounds.lower(0) to out.intBounds.upper(0), "case $index")
        }
    }

    private fun parityRows(numBinaries: Int, vararg rows: Pair<IntArray, Long>): Problem {
        val numInts = numBinaries + rows.size
        return Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(
                LongArray(numInts),
                LongArray(numInts) { if (it < numBinaries) 1L else 0L },
                Bits(numInts).also { bits -> for (v in numBinaries until numInts) bits.set(v) },
                Bits(numInts).also { bits -> for (v in numBinaries until numInts) bits.set(v) },
            ),
            factors = rows.mapIndexed { r, (columns, rhs) ->
                Linear(
                    LongArray(columns.size) { 1L } + 2L,
                    columns + (numBinaries + r),
                    LinearOp.EQ,
                    rhs,
                )
            }.toTypedArray<Factor>(),
        )
    }

    @Test
    fun `parities of separate integer equalities should combine`() {
        val problem = parityRows(2, intArrayOf(0, 1) to 1L, intArrayOf(1) to 4L)

        val out = derived(problem)

        assertEquals(listOf(1L to 1L, 0L to 0L), (0..1).map { out.intBounds.lower(it) to out.intBounds.upper(it) })
    }

    @Test
    fun `an odd coefficient on a column wider than 0-1 should contribute no parity`() {
        val problem = intProblem(
            Linear(longArrayOf(1L, 2L), intArrayOf(0, 1), LinearOp.EQ, 1L),
            IntDomain(0, 3), IntDomain(0, 10),
        )

        assertTrue(Presolver.runSource(problem, xorConfig).passesFired.isEmpty())
    }

    @Test
    fun `integer equalities with contradictory parities should refute the model`() {
        val problem = parityRows(1, intArrayOf(0) to 1L, intArrayOf(0) to 2L)

        assertTrue(Presolver.runSource(problem, xorConfig).infeasible)
    }

    @Test
    fun `relaxed large-coefficient integer equality should skip parity refutation under equilibration slack`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 1) },
            Linear(longArrayOf(100_000_000L, 100_000_000L), intArrayOf(0, 1), LinearOp.EQ, 100_000_001L),
        ).withSourceSemantics(tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L))

        val res = Presolver.runSource(problem, xorConfig)

        assertFalse(res.infeasible)
    }

    @Test
    fun `xor elimination beyond old four-million work cap should refute when funded and stop on tight budget`() {
        val n = 650
        val xors = (0 until n - 1).map { i ->
            Xor(intArrayOf(Lit.make(i, true), Lit.make(i + 1, true)), 0)
        } + listOf(
            Xor(intArrayOf(Lit.make(0, true), Lit.make(n - 1, true)), 1),
        )
        val problem = Problem(n, 0, emptyArray(), xors)

        val fundedMatrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val funded = XorUnits.deriveOnMatrix(fundedMatrix, fundedMatrix.newCursor())
        assertTrue(funded.infeasible)

        val tightMatrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val tight = PresolveBudget(5_000L)
        val interrupted = XorUnits.deriveOnMatrix(
            tightMatrix, tightMatrix.newCursor(), tight.orSpent(ExecutionControl.Never),
        )
        assertTrue(interrupted.interrupted)
        assertFalse(interrupted.infeasible)
    }
}

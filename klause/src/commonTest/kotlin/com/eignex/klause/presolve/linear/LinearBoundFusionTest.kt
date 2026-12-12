package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.linearRows
import com.eignex.klause.presolve.BakeConfig
import com.eignex.klause.presolve.Presolve
import com.eignex.klause.presolve.PresolveShared.withPassDelta
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LinearBoundFusionTest {
    private fun le(coeffs: IntArray, vars: IntArray, bound: Int) = Linear(coeffs, vars, LinearOp.LE, bound)
    private fun ge(coeffs: IntArray, vars: IntArray, bound: Int) = Linear(coeffs, vars, LinearOp.GE, bound)

    private fun problem(vararg factors: Linear) = Problem(0, 3, Array(3) { IntDomain(0, 10) }, factors.toList())

    private fun equalities(p: Problem) = p.factors.filterIsInstance<Linear>().filter { it.op == LinearOp.EQ }

    @Test
    fun `an upper and lower bound that meet should fuse into an equality`() {
        val p = problem(
            le(intArrayOf(1, 1), intArrayOf(0, 1), 5),
            ge(intArrayOf(1, 1), intArrayOf(0, 1), 5),
        )
        val out = p.bake().withPassDelta(Presolve.fuseLinearBounds(p), BakeConfig.NONE)
        val eqs = equalities(out)
        assertEquals(1, eqs.size)
        assertEquals(5L, checkNotNull(eqs.single().integerConstants).bound)
        assertEquals(setOf(0, 1), eqs.single().vars.toSet())
        assertTrue(out.factors.none { it is Linear && it.op == LinearOp.LE })
    }

    @Test
    fun `crossing bounds should prove infeasibility`() {
        val p = problem(
            le(intArrayOf(1, 1), intArrayOf(0, 1), 3),
            ge(intArrayOf(1, 1), intArrayOf(0, 1), 5),
        )
        assertTrue(Presolve.fuseLinearBounds(p).infeasible)
    }

    @Test
    fun `opposed rows should become one proper interval`() {
        val p = problem(
            le(intArrayOf(1, 1), intArrayOf(0, 1), 5),
            ge(intArrayOf(1, 1), intArrayOf(0, 1), 3),
        )
        val delta = Presolve.fuseLinearBounds(p)

        assertContentEquals(intArrayOf(0, 1), delta.droppedIndices)
        val sides = delta.addedFactors.single().linearRows
        assertEquals(listOf(LinearOp.GE, LinearOp.LE), sides.map { it.relation })
        assertEquals(listOf(3L, 5L), sides.map { it.bound })
    }

    @Test
    fun `an equality contradicted by a tighter inequality should be infeasible`() {
        val p = problem(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 5),
            le(intArrayOf(1, 1), intArrayOf(0, 1), 3),
        )
        assertTrue(Presolve.fuseLinearBounds(p).infeasible)
    }

    @Test
    fun `an integer equality between adjacent activities should refute`() {
        val source = problem(Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 3))

        assertTrue(Presolve.fuseLinearBounds(source).infeasible)
    }

    @Test
    fun `a real equality should keep its fractional activity`() {
        val row = ExactLinear.of(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ofLong(2)),
            LinearOp.EQ, BigFraction.ONE)
        val upper = ExactLinear.of(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ofLong(4)),
            LinearOp.LE, BigFraction.ofLong(3))
        val source = Problem(0, 0, emptyArray(), listOf(row, upper), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))

        val delta = Presolve.fuseLinearBounds(source)

        assertContentEquals(intArrayOf(1), delta.droppedIndices)
    }

    @Test
    fun `a strict real endpoint should survive a proportional intersection`() {
        val refs = intArrayOf(Term.ofRealVar(0))
        val lower = ExactLinear.of(refs, listOf(BigFraction.ONE), LinearOp.GE, BigFraction.ZERO, strict = true)
        val upper = ExactLinear.of(refs, listOf(BigFraction.ofLong(3L)), LinearOp.LE, BigFraction.ONE)
        val source = Problem(0, 0, emptyArray(), listOf(lower, upper), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))

        val delta = Presolve.fuseLinearBounds(source)

        val rows = delta.addedFactors.single().linearRows
        assertEquals(listOf(LinearOp.GE, LinearOp.LE), rows.map { it.relation })
        assertEquals(listOf(true, false), rows.map { it.strict })
    }

    @Test
    fun `scaled nominal integer bounds should keep their original tolerance sides`() {
        val source = problem(
            le(intArrayOf(2), intArrayOf(0), 9),
            ge(intArrayOf(2), intArrayOf(0), 10),
        ).withSourceSemantics(SourceSemantics(SourceFormat.MPS,
            feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ONE)).resolve())

        val delta = Presolve.removeRedundantSourceConstraints(source, ExecutionControl.Never)

        assertTrue(delta.isEmpty && !delta.infeasible)
    }

    @Test
    fun `FlatZinc integer rows should intersect under its real tolerance`() {
        val source = problem(Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 3))
            .withSourceSemantics(SourceSemantics(SourceFormat.FLATZINC, floats = FloatSemantics.Continuous,
                feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ONE)).resolve())

        assertTrue(Presolve.fuseLinearBounds(source).infeasible)
    }

    @Test
    fun `a remapped strict range can round to a stable integer equality`() {
        val row = ExactLinearInterval.of(intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0), Term.ofRealVar(1)),
            listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.MINUS_ONE),
            BigFraction.ofLong(2L).reciprocal(), BigFraction.ONE, lowerStrict = true)
        val identity = VarRemap(intArrayOf(), intArrayOf(0))

        val collapsed = row.remap(VarRemap(intArrayOf(), intArrayOf(0), intArrayOf(0, 0)))
        val roundTrip = collapsed.remap(identity)

        assertEquals(LinearOp.EQ, roundTrip.linearForm.rows.single().relation)
        assertEquals(collapsed.structuralKey(), roundTrip.structuralKey())
    }

    @Test
    fun `wide proportional bounds should fuse without narrowing their constants`() {
        val huge = BIG_ONE shl 100
        val model = problem(
            Linear(intArrayOf(0, 1), arrayOf(huge, huge), LinearOp.LE, huge * bigIntOf(3)),
            Linear(intArrayOf(0, 1), arrayOf(huge, huge), LinearOp.GE, huge * bigIntOf(3)),
        )

        val delta = Presolve.fuseLinearBounds(model)

        assertEquals(3L, delta.addedFactors.single().linearRows.single().bound)
        assertContentEquals(intArrayOf(0, 1), delta.droppedIndices)
    }

    @Test
    fun `relaxation rows should support fusion without authorizing factor removal`() {
        val source = le(intArrayOf(1), intArrayOf(0), 5)
        val relaxation = object : Factor by source {
            override val linearForm: LinearForm = LinearForm.Relaxation(source.linearRows)
        }
        val model = Problem(
            0,
            3,
            Array(3) { IntDomain(0, 10) },
            listOf(relaxation, ge(intArrayOf(1), intArrayOf(0), 5)),
        )

        val delta = Presolve.fuseLinearBounds(model)

        assertContentEquals(intArrayOf(1), delta.droppedIndices)
        assertEquals(1, delta.addedFactors.size)
    }

    @Test
    fun `comparison alternatives should not be used as simultaneous bounds`() {
        val model = Problem(
            0,
            3,
            Array(3) { IntDomain(0, 10) },
            listOf(
                ComparisonClause(intArrayOf(0, 0), arrayOf(LinearOp.LE, LinearOp.GE), longArrayOf(0, 2)),
            ),
        )

        assertTrue(Presolve.fuseLinearBounds(model).isEmpty)
    }

    @Test
    fun `coalescing duplicate long terms should widen before fusion`() {
        val source = le(intArrayOf(1), intArrayOf(0), 0)
        val upper = object : Factor by source {
            override val linearForm: LinearForm = LinearForm.Conjunction(
                listOf(LinearRow.ofInts(intArrayOf(0, 0), longArrayOf(Long.MAX_VALUE, Long.MAX_VALUE), LinearOp.LE, 0)),
            )
        }
        val model = Problem(0, 3, Array(3) { IntDomain(0, 10) }, listOf(upper, ge(intArrayOf(1), intArrayOf(0), 0)))

        val delta = Presolve.fuseLinearBounds(model)

        assertEquals(0L, delta.addedFactors.single().linearRows.single().bound)
        assertContentEquals(intArrayOf(0, 1), delta.droppedIndices)
    }

    @Test
    fun `orienting a minimum long bound should preserve an exact contradiction`() {
        val model = problem(
            Linear(longArrayOf(-1), intArrayOf(0), LinearOp.LE, Long.MIN_VALUE),
            Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, Long.MAX_VALUE),
        )

        assertTrue(Presolve.fuseLinearBounds(model).infeasible)
    }
}

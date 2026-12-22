package com.eignex.klause.theory

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LeafRealCompletion
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class AbsRealCompletionTest {
    @Test
    fun `real absolute value completion should share conditioned mixed product encodings`() {
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(-1, 1)),
            arrayOf(
                Product.mixed(0, 0, 2),
                Abs.real(0, 1),
            ),
            numRealVars = 3,
            realLower = doubleArrayOf(-2.0, 1.0, -1.0),
            realUpper = doubleArrayOf(2.0, 1.0, -1.0),
        )

        val result = BacktrackSolver(source.bake()).solve(BacktrackParams(randomSeed = 0L))

        val witness = assertIs<SolveResult.Sat>(result).assignment
        val coordinates = assertNotNull(witness.exactReals)
        assertTrue(witness.intValue(0) in setOf(-1L, 1L))
        assertEquals(BigFraction.ofLong(-witness.intValue(0)), coordinates[0])
        assertEquals(BigFraction.ONE, coordinates[1])
        assertEquals(BigFraction.MINUS_ONE, coordinates[2])
    }

    @Test
    fun `local search real absolute value completion should refute only the proposed discrete point`() {
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(-1, 1)),
            arrayOf(
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, 0.0),
                Abs.real(0, 1),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(-2.0, 1.0),
            realUpper = doubleArrayOf(2.0, 1.0),
        )
        val completion = LeafRealCompletion(source, null)

        val refuted = completion.complete(Sample(BooleanArray(0), longArrayOf(0)), ExecutionControl.Never)
        val sibling = completion.complete(Sample(BooleanArray(0), longArrayOf(-1)), ExecutionControl.Never)

        assertIs<Completion.Refuted>(refuted)
        assertTrue(refuted.work > 0L)
        val witness = assertIs<Completion.Witness>(sibling).sample
        assertEquals(listOf(BigFraction.MINUS_ONE, BigFraction.ONE), witness.exactReals)
    }

    @Test
    fun `finite real completion should enforce the complete magnitude under fixed integer coordinates`() {
        for (integer in listOf(-1L, 0L, 1L)) {
            val source = Problem(
                0,
                1,
                arrayOf(IntDomain(integer, integer)),
                arrayOf(
                    Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, 0.0),
                    Abs.real(0, 1),
                    Linear(intArrayOf(), doubleArrayOf(), intArrayOf(1), doubleArrayOf(1.0), LinearOp.EQ, 1.0),
                ),
                numRealVars = 2,
                realLower = doubleArrayOf(-2.0, 0.0),
                realUpper = doubleArrayOf(2.0, 2.0),
            )

            val result = BacktrackSolver(source.bake()).solve(BacktrackParams(randomSeed = 0L))

            if (integer == 0L) {
                assertIs<SolveResult.Unsat>(result)
            } else {
                val witness = assertIs<SolveResult.Sat>(result).assignment
                val coordinates = assertNotNull(witness.exactReals)
                assertEquals(BigFraction.ofLong(integer), coordinates[0])
                assertEquals(BigFraction.ONE, coordinates[1])
            }
        }
    }

    @Test
    fun `finite real completion should search private signs instead of accepting an arbitrary relaxation point`() {
        val source = Problem(
            0,
            0,
            emptyArray(),
            arrayOf(Abs.real(0, 1)),
            numRealVars = 2,
            realLower = doubleArrayOf(-2.0, 1.0),
            realUpper = doubleArrayOf(2.0, 1.0),
        )

        val result = BacktrackSolver(source.bake()).solve(BacktrackParams(randomSeed = 0L))

        val witness = assertIs<SolveResult.Sat>(result).assignment
        val coordinates = assertNotNull(witness.exactReals)
        assertTrue(coordinates[0] in listOf(BigFraction.ONE, BigFraction.MINUS_ONE))
        assertEquals(BigFraction.ONE, coordinates[1])
    }

    @Test
    fun `real absolute value completion should retain the caller allowance and discard interrupted scopes`() {
        val source = Problem(
            0,
            0,
            emptyArray(),
            arrayOf(Abs.real(0, 1)),
            numRealVars = 2,
            realLower = doubleArrayOf(-2.0, 1.0),
            realUpper = doubleArrayOf(2.0, 1.0),
        )
        val completion = AbsRealCompletion(source)
        var charged = 0L
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = charged >= 7L
            override val accounting: WorkMeter get() = WorkMeter { charged += it }
        }

        val interrupted = completion.complete(Sample(BooleanArray(0), LongArray(0)), stop)
        val sibling = completion.complete(Sample(BooleanArray(0), LongArray(0)), ExecutionControl.Never)

        assertIs<AbsRealCompletion.Result.Undecided>(interrupted.result)
        assertEquals(charged, interrupted.work)
        assertTrue(charged >= 7L)
        assertIs<AbsRealCompletion.Result.Witness>(sibling.result)
        assertTrue(sibling.work > 0L)
    }

    private val tenth = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(10)))

    // Each real is declared at one value, each integer at one value, and every Boolean is true.
    private fun fixed(
        factors: List<Factor>,
        reals: DoubleArray,
        ints: LongArray = longArrayOf(),
        bools: Int = 0,
    ) = Problem(
        bools, ints.size, Array(ints.size) { IntDomain(ints[it], ints[it]) }, factors.toTypedArray(),
        numRealVars = reals.size, realLower = reals.copyOf(), realUpper = reals.copyOf(),
        semantics = SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous,
            feasibilityTolerance = tenth).resolve(),
    )

    private fun row(real: Int, op: LinearOp, bound: Double, strict: Boolean = false) =
        Linear(intArrayOf(), doubleArrayOf(), intArrayOf(real), doubleArrayOf(1.0), op, bound, strict)

    private val unitSum =
        Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 1.0)

    // Each relation with its result off the exact value by less than the tolerance.
    private fun slackOnlyRelations(): Map<String, Problem> = mapOf(
        "abs" to fixed(listOf(Abs.real(0, 1)), doubleArrayOf(0.5, 0.7)),
        "max" to fixed(listOf(ArrayMinMax.real(2, intArrayOf(0, 1), max = true)),
            doubleArrayOf(0.5, 0.25, 0.7)),
        "min" to fixed(listOf(ArrayMinMax.real(2, intArrayOf(0, 1), max = false)),
            doubleArrayOf(0.5, 0.25, 0.45)),
        "membership" to fixed(listOf(RealFiniteDomain(0, doubleArrayOf(0.25, 0.75))),
            doubleArrayOf(0.9)),
        "choice product" to fixed(listOf(Product.real(0, 1, 2, 0, doubleArrayOf(0.5, 1.0))),
            doubleArrayOf(0.5, 1.0, 0.6)),
        "guarded choice product" to fixed(listOf(Product.real(0, 1, 2, 0, doubleArrayOf(0.5, 1.0),
            intArrayOf(Lit.make(0, true), Lit.make(0, false)))), doubleArrayOf(0.5, 1.0, 0.6),
            bools = 1),
        "selection" to fixed(listOf(Element.real(0, 0, doubleArrayOf(0.5, 2.0))), doubleArrayOf(0.65),
            longArrayOf(1)),
        "variable selection" to fixed(listOf(Element.real(0, 2, intArrayOf(0, 1))),
            doubleArrayOf(0.5, 0.25, 0.7), longArrayOf(1)),
        "integer product" to fixed(listOf(Product.mixed(0, 0, 1)), doubleArrayOf(0.25, 0.7),
            longArrayOf(2)),
        "row" to fixed(listOf(unitSum), doubleArrayOf(0.6, 0.6)),
    )

    private fun discrete(problem: Problem) = Sample(BooleanArray(problem.numBoolVars) { true },
        LongArray(problem.numIntVars) { problem.intBounds.lower(it) })

    @Test
    fun `exact completion should refute a point only the tolerance admits`() {
        val results = slackOnlyRelations().mapValues { (_, problem) ->
            AbsRealCompletion(problem).complete(discrete(problem), ExecutionControl.Never).result
        }

        assertEquals(slackOnlyRelations().mapValues { AbsRealCompletion.Result.Refuted }, results)
    }

    @Test
    fun `exact minimization should complete an absolute value its leaf relaxation leaves off the graph`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), arrayOf(Abs.real(0, 1), row(0, LinearOp.EQ, 0.5)),
            numRealVars = 2, realLower = doubleArrayOf(-1.0, 0.0), realUpper = doubleArrayOf(1.0, 3.0))

        val result = BacktrackSolver(source.bake())
            .minimize(LinearObjective(intCoefficients = longArrayOf(1)), BacktrackParams(randomSeed = 0L))

        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(BigFraction.ofDouble(0.5), optimum.sample.exactReals?.get(1))
    }
}

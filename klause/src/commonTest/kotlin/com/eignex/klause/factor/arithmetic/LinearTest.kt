package com.eignex.klause.factor.arithmetic

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move.IntSet
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.relaxation.LeafRealSolver
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearTest {

    @Test
    fun `greater-equal canonicalisation should preserve exact signed word endpoints`() {
        for (coefficient in listOf(Long.MIN_VALUE, Long.MIN_VALUE + 2, -2L, 2L)) {
            for (bound in listOf(Long.MIN_VALUE, Long.MIN_VALUE + 2, -3L, 0L, 3L)) {
                val row = Linear(longArrayOf(coefficient), intArrayOf(0), LinearOp.GE, bound)

                val constants = checkNotNull(row.integralConstants)
                assertEquals(LinearOp.LE, row.op)
                assertEquals(-bigIntOf(coefficient), constants.exactCoeff(0))
                assertEquals(-bigIntOf(bound), constants.exactBound)
                if (coefficient == Long.MIN_VALUE || bound == Long.MIN_VALUE) {
                    assertIs<WideConstants>(constants)
                } else {
                    assertIs<IntegerConstants>(constants)
                }
            }
        }
    }

    @Test
    fun `promoted greater-equal rows should share keys with their exact negated forms`() {
        for ((coefficient, bound) in listOf(2L to Long.MIN_VALUE, Long.MIN_VALUE to 0L,
            Long.MIN_VALUE to Long.MIN_VALUE)) {
            val row = Linear(longArrayOf(coefficient), intArrayOf(0), LinearOp.GE, bound)
            val negated = Linear(intArrayOf(0), arrayOf(-bigIntOf(coefficient)), LinearOp.LE, -bigIntOf(bound))
            val mapping = VarRemap(intArrayOf(), intArrayOf(1))

            assertEquals(negated.structuralKey(), row.structuralKey())
            assertEquals(negated.remap(mapping).structuralKey(), row.remap(mapping).structuralKey())
            assertEquals(row.remap(mapping).structuralKey().hashCode(), row.remapStructuralHash(mapping))
        }
    }

    @Test
    fun `rows without canonical negation should retain minimum long constants`() {
        for (op in listOf(LinearOp.LE, LinearOp.EQ, LinearOp.NE)) {
            val row = Linear(longArrayOf(Long.MIN_VALUE), intArrayOf(0), op, Long.MIN_VALUE)

            val constants = assertIs<IntegerConstants>(row.constants)
            assertEquals(op, row.op)
            assertEquals(Long.MIN_VALUE, constants.coeff(0))
            assertEquals(Long.MIN_VALUE, constants.bound)
        }
    }

    @Test
    fun `canonicalisation should promote a coefficient coalesced to the minimum long`() {
        val row = Linear(longArrayOf(Long.MIN_VALUE + 2, -2, 3), intArrayOf(0, 0, 1), LinearOp.GE, 0L)

        val constants = assertIs<WideConstants>(row.constants)
        assertEquals(listOf(0, 1), row.vars.toList())
        assertEquals(-bigIntOf(Long.MIN_VALUE), constants.exactCoeff(0))
        assertEquals(bigIntOf(-3), constants.exactCoeff(1))
    }

    @Test
    fun `canonicalising a wide greater-equal row should negate its exact constants`() {
        val huge = bigIntOf(Long.MAX_VALUE) * bigIntOf(4)

        val row = Linear(intArrayOf(0), arrayOf(huge), LinearOp.GE, huge)

        val constants = assertIs<WideConstants>(row.constants)
        assertEquals(-huge, constants.bound)
        assertEquals(-huge, constants.coefficients.at(0))
    }

    @Test
    fun `factor rows should distinguish strict real and wide constants`() {
        val strictReal = Linear(
            intVars = intArrayOf(0),
            intCoeffs = doubleArrayOf(0.5),
            realVars = intArrayOf(1),
            realCoeffs = doubleArrayOf(1.0),
            op = LinearOp.LE,
            bound = 2.5,
            strict = true,
        )
        val huge = bigIntOf(Long.MAX_VALUE) * bigIntOf(4)
        val wide = Linear(intArrayOf(0), arrayOf(huge), LinearOp.LE, huge)

        val realRow = checkNotNull(strictReal.linearForm).rows.single()
        val wideRow = checkNotNull(wide.linearForm).rows.single()

        assertTrue(realRow.strict)
        assertEquals(huge, assertIs<WideConstants>(wideRow.constants).exactCoeff(0))
        assertEquals(huge, assertIs<WideConstants>(wideRow.constants).bound)
    }

    @Test
    fun `wide rows should coalesce and sort variables at construction`() {
        val wide = parseBigInt("18446744073709551616")
        val vars = intArrayOf(2, 0, 2)
        val coefficients = arrayOf(wide, bigIntOf(3), wide)

        val row = Linear(vars, coefficients, LinearOp.LE, wide)
        val reified = Linear.reified(Lit.make(0, true), vars, coefficients, LinearOp.LE, wide)

        assertContentEquals(intArrayOf(0, 2), row.vars)
        assertContentEquals(row.vars, reified.vars)
        assertContentEquals(arrayOf(bigIntOf(3), parseBigInt("36893488147419103232")),
            row.wideConstants!!.coefficients.toTypedArray())
        assertContentEquals(row.wideConstants!!.coefficients.toTypedArray(),
            reified.wideConstants!!.coefficients.toTypedArray())
    }

    @Test
    fun `an integer row should reorder its paired terms after remapping`() {
        val row = Linear(longArrayOf(7, -3, 5), intArrayOf(2, 0, 1), LinearOp.NE, 1)

        val mapped = assertIs<Linear>(row.remap(VarRemap(intArrayOf(), intArrayOf(2, 0, 1))))

        assertContentEquals(intArrayOf(0, 1, 2), mapped.vars)
        assertContentEquals(longArrayOf(5, 7, -3), mapped.integerConstants!!.coeffs)
    }

    @Test
    fun `coalescing real terms should preserve a contribution lost in binary64 addition`() {
        val row = Linear(
            intArrayOf(),
            doubleArrayOf(),
            intArrayOf(0, 0, 0),
            doubleArrayOf(1e16, 1.0, -1e16),
            LinearOp.EQ,
            1.0,
        )

        assertEquals(BigFraction.ONE, row.realConstants!!.realCoefficients.exactAt(0))
    }

    @Test
    fun `a collapsing wide remap should retain a constant row`() {
        val coefficient = bigIntOf(Long.MAX_VALUE) * bigIntOf(4)
        val map = VarRemap(intArrayOf(0), intArrayOf(0, 0))
        val linear = Linear(
            intArrayOf(0, 1),
            arrayOf(coefficient, -coefficient),
            LinearOp.EQ,
            BIG_ZERO,
        )
        val reified = Linear.reified(
            Lit.make(0, true),
            intArrayOf(0, 1),
            arrayOf(coefficient, -coefficient),
            LinearOp.EQ,
            BIG_ZERO,
        )

        val remappedLinear = assertIs<Linear>(linear.remap(map))
        val remappedReified = assertIs<Linear>(reified.remap(map))

        assertTrue(remappedLinear.vars.isEmpty())
        assertEquals(BIG_ZERO, checkNotNull(remappedLinear.wideConstants).bound)
        assertTrue(remappedReified.vars.isEmpty())
        assertEquals(BIG_ZERO, checkNotNull(remappedReified.wideConstants).bound)
    }

    @Test
    fun `equivalent and implied rows should canonicalize greater-equal to less-equal and normalize negative zero`() {
        val posAct = Lit.make(0, true)
        val eqGe = Linear.reified(posAct, longArrayOf(2L), intArrayOf(1), LinearOp.GE, 4L)
        val eqLe = Linear.reified(posAct, longArrayOf(-2L), intArrayOf(1), LinearOp.LE, -4L)
        assertEquals(LinearOp.LE, eqGe.op)
        assertEquals(eqLe.structuralKey(), eqGe.structuralKey())
        assertEquals(Linear.Reification.EQUIVALENT, eqGe.reification)
        assertFalse(eqGe.isPlainIntegerRow)

        val realGeZero = Linear.real(
            intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
            LinearOp.GE, 0.0, reification = Linear.Reification.EQUIVALENT, activatorLit = posAct,
        )
        val realLeZero = Linear.real(
            intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(-1.0),
            LinearOp.LE, 0.0, reification = Linear.Reification.EQUIVALENT, activatorLit = posAct,
        )
        assertEquals(0.0.toRawBits(), checkNotNull(realGeZero.realConstants).bound.toRawBits())
        assertEquals(realLeZero.structuralKey(), realGeZero.structuralKey())
    }

    @Test
    fun `negative equivalent activator should normalize to positive polarity by complementing comparison`() {
        val negAct = Lit.make(0, false)
        val posAct = Lit.make(0, true)
        val fromNeg = Linear.reified(negAct, longArrayOf(1L), intArrayOf(0), LinearOp.LE, 5L)
        val direct = Linear.reified(posAct, longArrayOf(-1L), intArrayOf(0), LinearOp.LE, -6L)

        assertEquals(posAct, fromNeg.activatorLit)
        assertEquals(direct.structuralKey(), fromNeg.structuralKey())
    }

    @Test
    fun `implied linear row should hide unconditional linearForm and expose guardedForm and toleranceRows`() {
        val guard = Lit.make(0, false)
        val row = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ONE),
            BigFraction.ofLong(1),
            BigFraction.ofLong(4),
            reification = Linear.Reification.IMPLIED,
            activatorLit = guard,
        )

        assertTrue(row.isImplied)
        assertTrue(row.isRange)
        assertNull(row.linearForm)
        assertTrue(row.impliedLinearRows.isEmpty())
        assertEquals(2, checkNotNull(row.guardedForm).rows.size)
        assertEquals(2, row.toleranceRows().size)
    }

    @Test
    fun `implied linear row should propagate and score only when its literal holds`() {
        val guard = Lit.make(0, true)
        val row = Linear.implied(guard, longArrayOf(1L), intArrayOf(0), LinearOp.LE, 2L)
        val problem = Problem(1, 1, arrayOf(IntDomain(5, 5)), arrayOf(row))

        val disabled = PropagationState(problem, Assumptions.None)
        disabled.pinBool(0, false)
        assertTrue(disabled.factorAt(0).propagate(disabled, 0))

        val enabled = PropagationState(problem, Assumptions.None)
        enabled.pinBool(0, true)
        assertFalse(enabled.factorAt(0).propagate(enabled, 0))

        val ls = LocalSearchState(LocalSearchModel.open(problem), Random(1))
        ls.assignment.setBool(0, false)
        ls.assignment.setInt(0, 5)
        ls.recompute()
        assertEquals(0L, ls.cost)
        ls.assignment.setBool(0, true)
        ls.recompute()
        assertTrue(ls.cost > 0L)
    }

    @Test
    fun `exact linear rows should support boolean terms and clear rational denominators`() {
        val row = Linear.exact(
            intArrayOf(Term.ofLit(Lit.make(0, false)), Term.ofIntVar(0)),
            listOf(BigFraction.of(bigIntOf(1), bigIntOf(2)), BigFraction.ONE),
            LinearOp.LE,
            BigFraction.of(bigIntOf(3), bigIntOf(2)),
        )

        assertContentEquals(intArrayOf(Lit.make(0, true)), row.boolLits)
        assertContentEquals(intArrayOf(0), row.vars)
        val c = checkNotNull(row.integerConstants)
        assertEquals(-1L, c.coeff(0))
        assertEquals(2L, c.coeff(1))
        assertEquals(2L, c.bound)
    }

    @Test
    fun `unified linear codec should round-trip exact intervals and reified and implied rows`() {
        val codecs = FactorCodecs.builtin
        val samples = listOf(
            Linear.reified(Lit.make(0, true), longArrayOf(3L, -2L), intArrayOf(0, 1), LinearOp.LE, 7L),
            Linear.exactInterval(
                intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.of(bigIntOf(1), bigIntOf(2))),
                BigFraction.of(bigIntOf(1), bigIntOf(3)),
                BigFraction.of(bigIntOf(5), bigIntOf(2)),
                reification = Linear.Reification.IMPLIED,
                activatorLit = Lit.make(0, false),
            ),
            Linear.realInterval(
                intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.5, -0.5),
                lower = -2.0, upper = 3.5,
            ),
            Linear.real(
                intArrayOf(0), doubleArrayOf(1.0), intArrayOf(), doubleArrayOf(),
                LinearOp.LE, 2.5, strict = true, reification = Linear.Reification.EQUIVALENT,
                activatorLit = Lit.make(0, true),
            ),
        )
        for (original in samples) {
            val encoded = codecs.encodeToJsonElement(original)
            val decoded = assertIs<Linear>(codecs.decodeFromJsonElement(encoded))
            assertEquals(original.structuralKey(), decoded.structuralKey())
            assertNotNull(decoded.toleranceRows())
        }
    }

    @Test
    fun `equivalent coloured intervals should hash equally after cancelled terms disappear`() {
        val lower = BigFraction.ofLong(4)
        val upper = BigFraction.ofLong(5)
        val source = Linear.exactInterval(
            IntArray(3, Term::ofIntVar),
            listOf(BigFraction.ONE, BigFraction.ofLong(2), BigFraction.ofLong(-2)),
            lower,
            upper,
        )
        val equivalent = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ONE),
            lower,
            upper,
        )
        val focalColour = 1_000_000_000
        val sourceColours = VarRemap(IntArray(0), intArrayOf(focalColour, 0, 0))
        val equivalentColours = VarRemap(IntArray(0), intArrayOf(focalColour))

        assertEquals(equivalent.remapStructuralHash(equivalentColours), source.remapStructuralHash(sourceColours))
    }

    @Test
    fun `distinct colours should keep their full ids in interval hashes`() {
        val source = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ONE),
            BigFraction.ofLong(4),
            BigFraction.ofLong(5),
        )
        val firstColours = VarRemap(IntArray(0), intArrayOf(1_000_000_000))
        val secondColours = VarRemap(IntArray(0), intArrayOf(1_000_000_000 + (1 shl 30)))

        assertNotEquals(source.remapStructuralHash(firstColours), source.remapStructuralHash(secondColours))
    }

    @Test
    fun `remapped interval hashes should agree with canonical keys after aliasing and reordering`() {
        val source = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1), Term.ofIntVar(2), Term.ofRealVar(0)),
            listOf(BigFraction.ONE, BigFraction.ofLong(2), BigFraction.ofLong(3), BigFraction.ONE),
            BigFraction.of(bigIntOf(1), bigIntOf(3)),
            BigFraction.of(bigIntOf(3), bigIntOf(2)),
        )
        val mapping = VarRemap(IntArray(0), intArrayOf(2, 0, 0))

        assertEquals(source.remap(mapping).structuralKey().hashCode(), source.remapStructuralHash(mapping))
    }

    @Test
    fun `empty integer source rows should grade exact truth at signed word bounds`() {
        for (relation in LinearOp.entries) {
            for (bound in listOf(Long.MIN_VALUE, Long.MAX_VALUE)) {
                for ((activator, indicator) in listOf(-1 to true, 0 to false, 0 to true)) {
                    val row = Linear.exact(
                        intArrayOf(),
                        emptyList(),
                        relation,
                        BigFraction.ofLong(bound),
                        reification = if (activator == LinearRow.ALWAYS) {
                            Linear.Reification.NONE
                        } else {
                            Linear.Reification.EQUIVALENT
                        },
                        activatorLit = if (activator == LinearRow.ALWAYS) Lit.NONE else Lit.make(activator, true),
                    )
                    val source = Problem(activator + 1, 0, emptyArray(), arrayOf(row))
                    val state = LocalSearchState(LocalSearchModel.open(source), Random(3))
                    if (activator >= 0) state.assignment.setBool(activator, indicator)
                    val holds = when (relation) {
                        LinearOp.LE -> bound > 0L
                        LinearOp.GE -> bound < 0L
                        LinearOp.EQ -> false
                        LinearOp.NE -> true
                    }

                    state.recompute()

                    assertEquals(holds == indicator, state.cost == 0L, "$relation $bound $activator $indicator")
                }
            }
        }
    }

    @Test
    fun `word sized constants should reject a pinned activity beyond signed 128 bits`() {
        for (coefficient in listOf(Long.MIN_VALUE, Long.MAX_VALUE)) {
            for (relation in listOf(LinearOp.LE, LinearOp.GE)) {
                val positiveActivity = relation == LinearOp.LE
                val value = if (positiveActivity == (coefficient > 0L)) Long.MAX_VALUE else Long.MIN_VALUE
                val row = Linear.exact(IntArray(4) { Term.ofIntVar(it) },
                    List(4) { BigFraction.ofLong(coefficient) }, relation, BigFraction.ZERO)
                val state = PropagationState(Problem(0, 4,
                    Array(4) { IntDomain(value, value) }, arrayOf(row)), Assumptions.None)

                val consistent = state.factorAt(0).propagate(state, 0)

                assertFalse(consistent, "$coefficient $relation")
            }
        }
    }

    @Test
    fun `reified word endpoint comparisons should enforce either truth direction exactly`() {
        val comparisons = listOf(LinearOp.LE to Long.MIN_VALUE, LinearOp.LE to Long.MAX_VALUE,
            LinearOp.GE to Long.MIN_VALUE, LinearOp.GE to Long.MAX_VALUE)
        val truthDirections = listOf(false to false, false to true, true to false, true to true)
        for ((relation, bound) in comparisons) {
            for (value in listOf(Long.MIN_VALUE, Long.MAX_VALUE)) {
                for ((strict, indicator) in truthDirections) {
                    val row = Linear.exact(
                        IntArray(2) { Term.ofIntVar(it) },
                        List(2) { BigFraction.ONE },
                        relation,
                        BigFraction.ofLong(bound),
                        strict,
                        Linear.Reification.EQUIVALENT,
                        Lit.make(0, true),
                    )
                    val state = PropagationState(Problem(1, 2,
                        Array(2) { IntDomain(value, value) }, arrayOf(row)), Assumptions.None)
                    state.pinBool(0, indicator)
                    val holds = (relation == LinearOp.GE) == (value == Long.MAX_VALUE)

                    val consistent = state.factorAt(0).propagate(state, 0)

                    assertEquals(holds == indicator, consistent, "$relation $bound $value $strict $indicator")
                }
            }
        }
    }

    @Test
    fun `integer source row repairs should cross holes toward a satisfying point`() {
        val row = Linear.exact(intArrayOf(Term.ofIntVar(0)), listOf(BigFraction.ONE),
            LinearOp.LE, BigFraction.ofLong(2))
        val domain = IntDomain(0, 3).excludeValue(1).excludeValue(2)
        val state = LocalSearchState(LocalSearchModel.open(Problem(0, 1, arrayOf(domain), arrayOf(row))), Random(3))
        state.assignment.setInt(0, 3)
        state.recompute()

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
        val move = state.moveSink.list.filterIsInstance<IntSet>().single()
        val delta = state.netDelta(move)
        val before = state.cost
        state.apply(move)

        assertEquals(0L, move.newValue)
        assertEquals(-before, delta)
        assertEquals(0L, state.cost)
    }

    @Test
    fun `reified integer source row move scores should match fresh grading`() {
        val row = Linear.exact(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ONE),
            LinearOp.LE,
            BigFraction.ONE,
            reification = Linear.Reification.EQUIVALENT,
            activatorLit = Lit.make(0, true),
        )
        val source = Problem(1, 1, arrayOf(IntDomain(0, 3)), arrayOf(row))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(3))
        state.assignment.setBool(0, true)
        state.assignment.setInt(0, 3)
        state.recompute()
        val before = state.cost

        val delta = state.netDelta(IntSet(0, 1L))
        state.apply(IntSet(0, 1L))
        val after = state.cost
        state.recompute()

        assertEquals(0L, after)
        assertEquals(after - before, delta)
        assertEquals(after, state.cost)
    }

    @Test
    fun `word sized coefficients should retain exact scores over overflowing move domains`() {
        val row = Linear.exact(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
            listOf(BigFraction.ofLong(1L shl 33), BigFraction.ofLong(-(1L shl 33))),
            LinearOp.EQ, BigFraction.ZERO)
        val source = Problem(0, 2, Array(2) { IntDomain(0, 1L shl 34) }, arrayOf(row))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(3))
        state.assignment.setInt(0, 1L shl 33)
        state.assignment.setInt(1, 1L shl 33)
        state.recompute()
        val before = state.cost

        val move = IntSet(0, (1L shl 33) + 1L)
        val delta = state.netDelta(move)
        state.apply(move)
        val after = state.cost
        state.recompute()

        assertEquals(0L, before)
        assertTrue(after > 0L)
        assertEquals(after - before, delta)
        assertEquals(after, state.cost)
    }

    @Test
    fun `integer source row deductions should follow their signed and reified premises`() {
        for (activator in listOf(-1, 0)) {
            for (relation in listOf(LinearOp.LE, LinearOp.EQ, LinearOp.NE)) {
                val row = Linear.exact(
                    intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                    listOf(BigFraction.ONE, BigFraction.ofLong(-2)),
                    relation,
                    BigFraction.ZERO,
                    reification = if (activator == LinearRow.ALWAYS) {
                        Linear.Reification.NONE
                    } else {
                        Linear.Reification.EQUIVALENT
                    },
                    activatorLit = if (activator == LinearRow.ALWAYS) Lit.NONE else Lit.make(activator, true),
                )
                val source = Problem(activator + 1, 2, Array(2) { IntDomain(0, 3) }, arrayOf(row))

                val outcome = PropagationReasonOracle.assertReasonsImply(source, "$relation activator=$activator") {
                    it.setInt(0, 2L) && (activator < 0 || it.pinBool(activator, true))
                }

                assertEquals(Outcome.DEDUCTION, outcome, "$relation activator=$activator")
            }
        }
    }

    @Test
    fun `integer source rows should reject overflowing activity at a pinned point`() {
        val coefficient = BigFraction.ofLong(1L shl 33)
        val row = Linear.exact(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
            listOf(coefficient, coefficient), LinearOp.LE, BigFraction.ofLong(10))
        val session = PropagationSession(Problem(0, 2,
            Array(2) { IntDomain(-(1L shl 62), 1L shl 62) }, arrayOf(row)))

        session.pinInt(0, 1L shl 33)
        val result = session.pinInt(1, 1L shl 33)

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `numerical completion should retain exact negative values of a free real column`() {
        val value = BigFraction.of(bigIntOf(-1), bigIntOf(10))
        val row = Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.EQ, value)
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 1)),
            arrayOf(row),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )

        val result = LeafRealSolver(source, null).use { it.solve(Sample(booleanArrayOf(), longArrayOf(0))) }

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
        assertEquals(listOf(value), result.exactReals)
    }

    @Test
    fun `remapped repeated coordinates should enforce the combined exact relation`() {
        val source = Linear.exact(
            intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
            listOf(BigFraction.of(BIG_ONE, bigIntOf(10)), BigFraction.of(BIG_ONE, bigIntOf(5))),
            LinearOp.EQ,
            BigFraction.of(bigIntOf(3), bigIntOf(5)),
        )
        val remapped = source.remap(VarRemap(intArrayOf(), intArrayOf(0, 0)))
        val model = Problem(0, 1, arrayOf(IntDomain(0, 3)), arrayOf(remapped))

        val result = BacktrackSolver(model.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(0) }.toList()

        assertEquals(listOf(2L), result)
    }

    @Test
    fun `wide exact rows should retain holes in finite domains`() {
        val coefficient = BigFraction.of(parseBigInt("100000000000000000001"), BIG_ONE)
        val row = Linear.exact(intArrayOf(Term.ofIntVar(0)), listOf(coefficient), LinearOp.EQ, coefficient)
        val model = Problem(0, 1, arrayOf(IntDomain(0, 2).excludeValue(1)), arrayOf(row))

        val result = BacktrackSolver(model.bake()).solve(BacktrackParams(randomSeed = 0L))

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `exact linear scores should agree with source truth outside signed word arithmetic`() {
        val row = Linear.exact(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.of(parseBigInt("100000000000000000001"), BIG_ONE)),
            LinearOp.EQ,
            BigFraction.of(parseBigInt("100000000000000000001"), BIG_ONE),
        )
        val model = Problem(0, 1, arrayOf(IntDomain(0, 2)), arrayOf(row))
        val state = LocalSearchState(LocalSearchModel.open(model), Random(3))

        for (value in 0L..2L) {
            state.assignment.setInt(0, value)
            state.recompute()

            assertEquals(value != 1L, state.cost != 0L)
        }
    }

    @Test
    fun `floating exact row score deltas should preserve integer and real namespaces`() {
        val row = Linear.exact(
            intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
            listOf(BigFraction.ONE, BigFraction.ofLong(-2)),
            LinearOp.EQ,
            BigFraction.ZERO,
        )
        val model = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            arrayOf(row),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(model), Random(3))
        state.assignment.setInt(0, 2)
        state.assignment.setReal(0, 1.0)
        state.recompute()
        val invariant = row.scoringView()
        val before = invariant.violationDegree(state, 0)

        val delta = invariant.deltaIfRealSet(state, 0, 0, 0.5)
        state.assignment.setReal(0, 0.5)
        state.recompute()

        assertEquals(invariant.violationDegree(state, 0) - before, delta)
    }

    @Test
    fun `strict integer rows should retain exact lattice thresholds after denominator clearing`() {
        for ((relation, expected) in listOf(LinearOp.LE to listOf(0L, 1L), LinearOp.GE to listOf(2L, 3L))) {
            val row = Linear.exact(intArrayOf(Term.ofIntVar(0)), listOf(BigFraction.ONE), relation,
                BigFraction.of(bigIntOf(3), bigIntOf(2)), strict = true)
            val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), arrayOf(row))

            val values = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.intValue(0) }.sorted().toList()

            assertEquals(expected, values)
        }
    }

    @Test
    fun `reified exact integer rows should enforce both truth directions`() {
        val row = Linear.exact(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ONE),
            LinearOp.LE,
            BigFraction.of(bigIntOf(3), bigIntOf(2)),
            strict = true,
            reification = Linear.Reification.EQUIVALENT,
            activatorLit = Lit.make(0, true),
        )
        val source = Problem(1, 1, arrayOf(IntDomain(0, 2)), arrayOf(row))

        val points = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(0) to it.boolValue(0) }.toSet()

        assertEquals(setOf(0L to true, 1L to true, 2L to false), points)
    }

    @Test
    fun `strict exact real rows should exclude a pinned boundary`() {
        val rows = arrayOf<Factor>(
            Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.LE,
                BigFraction.ONE, strict = true),
            Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.EQ, BigFraction.ONE),
        )
        val source = Problem(0, 0, emptyArray(), rows, numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY))

        val result = BacktrackSolver.source(source).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `false reified exact real rows should complement strictness`() {
        for (strict in listOf(false, true)) {
            val row = Linear.exact(
                intArrayOf(Term.ofRealVar(0)),
                listOf(BigFraction.ONE),
                LinearOp.LE,
                BigFraction.ONE,
                strict = strict,
                reification = Linear.Reification.EQUIVALENT,
                activatorLit = Lit.make(0, true),
            )
            val source = Problem(1, 0, emptyArray(), arrayOf(row, Clause(intArrayOf(Lit.make(0, false)))),
                numRealVars = 1, realLower = doubleArrayOf(1.0), realUpper = doubleArrayOf(1.0))

            val result = BacktrackSolver.source(source).solve(BacktrackParams(randomSeed = 0L))

            if (strict) assertIs<OpenTheoryResult.Sat>(result) else assertIs<OpenTheoryResult.Unsat>(result)
        }
    }

    @Test
    fun `strict reified real score changes should agree with fresh grading`() {
        val row = Linear.exact(
            intArrayOf(Term.ofRealVar(0)),
            listOf(BigFraction.ONE),
            LinearOp.LE,
            BigFraction.ONE,
            strict = true,
            reification = Linear.Reification.EQUIVALENT,
            activatorLit = Lit.make(0, true),
        )
        val source = Problem(1, 0, emptyArray(), arrayOf(row), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(2.0))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(3))
        state.assignment.setReal(0, 1.0)
        state.assignment.setBool(0, false)
        state.recompute()
        val invariant = row.scoringView()
        val before = invariant.violationDegree(state, 0)

        val delta = invariant.deltaIfBoolFlipped(state, 0, 0)
        state.assignment.setBool(0, true)
        state.recompute()

        assertEquals(0, before)
        assertTrue(invariant.violationDegree(state, 0) > 0)
        assertEquals(invariant.violationDegree(state, 0) - before, delta)
    }

    @Test
    fun `exact row keys and remapping should retain strictness and reifying identity`() {
        val row = Linear.exact(
            intArrayOf(Term.ofRealVar(0)),
            listOf(BigFraction.ONE),
            LinearOp.LE,
            BigFraction.ONE,
            strict = true,
            reification = Linear.Reification.EQUIVALENT,
            activatorLit = Lit.make(0, true),
        )
        val mapping = VarRemap(intArrayOf(1), intArrayOf(), intArrayOf(2))

        val image = row.remap(mapping)

        assertEquals(1, image.activator)
        assertTrue(image.strict)
        assertEquals(Term.ofRealVar(2), image.ref(0))
        assertEquals(image.structuralKey().hashCode(), row.remapStructuralHash(mapping))
        val nonStrict = Linear.exact(
            intArrayOf(Term.ofRealVar(0)),
            listOf(BigFraction.ONE),
            LinearOp.LE,
            BigFraction.ONE,
            reification = Linear.Reification.EQUIVALENT,
            activatorLit = Lit.make(0, true),
        )
        assertNotEquals(row.structuralKey(), nonStrict.structuralKey())
    }

    @Test
    fun `an implied interval should hash equally when either symmetric body column is focal`() {
        val factor = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
            listOf(BigFraction.ONE, BigFraction.ONE),
            BigFraction.ofLong(4),
            BigFraction.ofLong(5),
            reification = Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, true),
        )
        val focalColour = 1_000_000_000
        val firstColours = VarRemap(intArrayOf(2), intArrayOf(focalColour, 0))
        val secondColours = VarRemap(intArrayOf(2), intArrayOf(0, focalColour))

        assertEquals(factor.remapStructuralHash(firstColours), factor.remapStructuralHash(secondColours))
    }

    @Test
    fun `implied linear rows should retain both polarities across finite branches`() {
        for (whenTrue in listOf(false, true)) {
            val factor = Linear.exact(
                intArrayOf(Term.ofIntVar(0)),
                listOf(BigFraction.ONE),
                LinearOp.EQ,
                BigFraction.ONE,
                reification = Linear.Reification.IMPLIED,
                activatorLit = Lit.make(0, whenTrue),
            )
            val source = Problem(1, 1, arrayOf(IntDomain(0, 1)), arrayOf(factor))

            val points = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.bools[0] to it.ints[0] }.toSet()

            assertEquals(setOf(!whenTrue to 0L, !whenTrue to 1L, whenTrue to 1L), points)
        }
    }

    @Test
    fun `implied score deltas should include a guard aliased with its row operand`() {
        val factor = Linear.exact(
            intArrayOf(Term.ofLit(Lit.make(0, true))),
            listOf(BigFraction.ONE),
            LinearOp.EQ,
            BigFraction.ZERO,
            reification = Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, true),
        )
        val source = Problem(1, 0, emptyArray(), arrayOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(3))
        state.assignment.setBool(0, false)
        state.recompute()
        val invariant = factor.scoringView()
        val before = invariant.violationDegree(state, 0)

        val delta = invariant.deltaIfBoolFlipped(state, 0, 0)
        state.assignment.setBool(0, true)
        state.recompute()

        assertEquals(invariant.violationDegree(state, 0) - before, delta)
    }

    @Test
    fun `retracting an implied boolean pin should remove its infeasible numerical row`() {
        val tiny = BigFraction.of(BIG_ONE, parseBigInt("100000000000000000000"))
        for (coefficient in listOf(BigFraction.ONE, tiny)) {
            val factor = Linear.exact(
                intArrayOf(Term.ofRealVar(0)),
                listOf(coefficient),
                LinearOp.GE,
                BigFraction.ONE,
                reification = Linear.Reification.IMPLIED,
                activatorLit = Lit.make(0, true),
            )
            val source = Problem(
                1,
                0,
                emptyArray(),
                arrayOf(factor),
                numRealVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(0.0),
            )
            LeafRealSolver(source, null).use { completion ->
                val enabled = completion.solve(Sample(booleanArrayOf(true), longArrayOf()))
                val disabled = completion.solve(Sample(booleanArrayOf(false), longArrayOf()))

                assertEquals(LpVerdict.INFEASIBLE, enabled.verdict)
                assertEquals(LpVerdict.ATTAINED_OPTIMUM, disabled.verdict)
                assertTrue(enabled.refutingFactors.contains(0))
            }
        }
    }

    @Test
    fun `exact mixed rows with boolean terms should hash under focal colour ids without overflowing term refs`() {
        val wide = parseBigInt("100000000000000000000")
        for (scale in listOf(BIG_ONE, wide)) {
            val coeff = BigFraction.of(scale, BIG_ONE)
            val row = Linear.exact(
                intArrayOf(
                    Term.ofLit(Lit.make(0, true)),
                    Term.ofLit(Lit.make(1, true)),
                    Term.ofIntVar(0),
                    Term.ofIntVar(1),
                ),
                listOf(coeff, coeff, coeff, coeff),
                LinearOp.LE,
                coeff,
            )
            val focalColour = 1_000_000_000
            val firstBoolFocal = VarRemap(intArrayOf(focalColour, 0), intArrayOf(1, 1))
            val secondBoolFocal = VarRemap(intArrayOf(0, focalColour), intArrayOf(1, 1))
            val firstIntFocal = VarRemap(intArrayOf(0, 0), intArrayOf(focalColour, 1))
            val secondIntFocal = VarRemap(intArrayOf(0, 0), intArrayOf(1, focalColour))

            assertEquals(row.remapStructuralHash(firstBoolFocal), row.remapStructuralHash(secondBoolFocal))
            assertEquals(row.remapStructuralHash(firstIntFocal), row.remapStructuralHash(secondIntFocal))
        }
    }

    @Test
    fun `exact mixed rows should match remapped keys when aliased boolean terms cancel`() {
        val row = Linear.exact(
            intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofLit(Lit.make(1, true)), Term.ofIntVar(0)),
            listOf(BigFraction.ONE, BigFraction.ofLong(-1), BigFraction.ofLong(2)),
            LinearOp.LE,
            BigFraction.ofLong(5),
        )
        val cancelBools = VarRemap(intArrayOf(0, 0), intArrayOf(1))
        val mergeBools = VarRemap(intArrayOf(2, 1), intArrayOf(0))

        assertEquals(row.remap(cancelBools).structuralKey().hashCode(), row.remapStructuralHash(cancelBools))
        assertEquals(row.remap(mergeBools).structuralKey().hashCode(), row.remapStructuralHash(mergeBools))
        assertFailsWith<IllegalArgumentException> { row.remap(VarRemap(intArrayOf(-1, 0), intArrayOf(0))) }
    }
}

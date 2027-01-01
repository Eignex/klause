package com.eignex.klause.factor.arithmetic

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.factor.arithmetic.scoringView
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.relaxation.LeafRealSolver
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.realProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move.IntSet
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.source
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearTest {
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
                val state = PropagationState(intProblem(row, *Array(4) { IntDomain(value, value) }), Assumptions.None)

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
        val row = guardedRow(Term.ofIntVar(0), LinearOp.LE, BigFraction.ONE)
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
        val session = PropagationSession(intProblem(row, *Array(2) { IntDomain(-(1L shl 62), 1L shl 62) }))

        session.pinInt(0, 1L shl 33)
        val result = session.pinInt(1, 1L shl 33)

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `numerical completion should retain exact negative values of a free real column`() {
        val value = BigFraction.of(bigIntOf(-1), bigIntOf(10))
        val row = Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.EQ, value)
        val source = realProblem(row, intDomains = arrayOf(IntDomain(0, 1)))

        val result = LeafRealSolver(source, null).use {
            it.openSolve(Sample(booleanArrayOf(), longArrayOf(0))).complete()
        }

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
        val coefficient = BigFraction.ofInteger(parseBigInt("100000000000000000001"))
        val row = Linear.exact(intArrayOf(Term.ofIntVar(0)), listOf(coefficient), LinearOp.EQ, coefficient)
        val model = Problem(0, 1, arrayOf(IntDomain(0, 2).excludeValue(1)), arrayOf(row))

        val result = BacktrackSolver(model.bake()).solve(BacktrackParams(randomSeed = 0L))

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `exact linear scores should agree with source truth outside signed word arithmetic`() {
        val row = Linear.exact(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ofInteger(parseBigInt("100000000000000000001"))),
            LinearOp.EQ,
            BigFraction.ofInteger(parseBigInt("100000000000000000001")),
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
        val row = guardedRow(Term.ofIntVar(0), LinearOp.LE, BigFraction.of(bigIntOf(3), bigIntOf(2)), strict = true)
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
            val row = guardedRow(Term.ofRealVar(0), LinearOp.LE, BigFraction.ONE, strict)
            val source = Problem(1, 0, emptyArray(), arrayOf(row, Clause(intArrayOf(Lit.make(0, false)))),
                numRealVars = 1, realLower = doubleArrayOf(1.0), realUpper = doubleArrayOf(1.0))

            val result = BacktrackSolver.source(source).solve(BacktrackParams(randomSeed = 0L))

            if (strict) assertIs<OpenTheoryResult.Sat>(result) else assertIs<OpenTheoryResult.Unsat>(result)
        }
    }

    @Test
    fun `implied linear rows should retain both polarities across finite branches`() {
        for (whenTrue in listOf(false, true)) {
            val factor = guardedRow(Term.ofIntVar(0), LinearOp.EQ, BigFraction.ONE,
                reification = Linear.Reification.IMPLIED, guard = Lit.make(0, whenTrue))
            val source = Problem(1, 1, arrayOf(IntDomain(0, 1)), arrayOf(factor))

            val points = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.bools[0] to it.ints[0] }.toSet()

            assertEquals(setOf(!whenTrue to 0L, !whenTrue to 1L, whenTrue to 1L), points)
        }
    }

    @Test
    fun `implied score deltas should include a guard aliased with its row operand`() {
        val factor = guardedRow(Term.ofLit(Lit.make(0, true)), LinearOp.EQ, BigFraction.ZERO,
            reification = Linear.Reification.IMPLIED)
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
            val source = realProblem(
                factor,
                numBoolVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(0.0),
            )
            LeafRealSolver(source, null).use { completion ->
                val enabled = completion.openSolve(Sample(booleanArrayOf(true), longArrayOf())).complete()
                val disabled = completion.openSolve(Sample(booleanArrayOf(false), longArrayOf())).complete()

                assertEquals(LpVerdict.INFEASIBLE, enabled.verdict)
                assertEquals(LpVerdict.ATTAINED_OPTIMUM, disabled.verdict)
                assertTrue(enabled.refutingFactors.contains(0))
            }
        }
    }

    @Test
    fun `strict integer intervals with mixed denominators should enumerate exact integer points`() {
        val x = intArrayOf(Term.ofIntVar(0))
        val one = listOf(BigFraction.ONE)
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))
        val third = BigFraction.of(BIG_ONE, bigIntOf(3))
        val fourThirds = BigFraction.of(bigIntOf(4), bigIntOf(3))
        val threeHalves = BigFraction.of(bigIntOf(3), bigIntOf(2))
        val fiveHalves = BigFraction.of(bigIntOf(5), bigIntOf(2))
        val fiveSixths = BigFraction.of(bigIntOf(5), bigIntOf(6))
        val cases = listOf(
            "lower strict" to (Linear.exactInterval(x, one, BigFraction.ZERO, fiveHalves, lowerStrict = true) to
                setOf(1L, 2L)),
            "upper strict" to (Linear.exactInterval(x, one, fiveHalves, BigFraction.ofLong(4), upperStrict = true) to
                setOf(3L)),
            "both strict" to (Linear.exactInterval(x, one, third, fiveHalves, lowerStrict = true, upperStrict = true) to
                setOf(1L, 2L)),
            "fractional coeff" to (Linear.exactInterval(x, listOf(half), BigFraction.ZERO, fiveSixths, true) to
                setOf(1L)),
            "collapse lower" to (Linear.exactInterval(x, one, half, BigFraction.ONE, lowerStrict = true) to setOf(1L)),
            "collapse upper" to (Linear.exactInterval(x, one, BigFraction.ONE, threeHalves, upperStrict = true) to
                setOf(1L)),
            "collapse both" to (Linear.exactInterval(x, one, half, fourThirds, true, true) to setOf(1L)),
            "infeasible" to (Linear.exactInterval(x, one, BigFraction.ZERO, half, lowerStrict = true) to emptySet()),
        )
        for ((label, entry) in cases) {
            val (row, expected) = entry
            val problem = Problem(0, 1, arrayOf(IntDomain(0, 5)), arrayOf(row))

            val solutions = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.intValue(0) }.toSet()

            assertEquals(expected, solutions, label)
        }
    }

    @Test
    fun `strict integer intervals with mixed denominators should preserve key and hash under remapping`() {
        val x = intArrayOf(Term.ofIntVar(0))
        val one = listOf(BigFraction.ONE)
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))
        val third = BigFraction.of(BIG_ONE, bigIntOf(3))
        val fourThirds = BigFraction.of(bigIntOf(4), bigIntOf(3))
        val threeHalves = BigFraction.of(bigIntOf(3), bigIntOf(2))
        val fiveHalves = BigFraction.of(bigIntOf(5), bigIntOf(2))
        val fiveSixths = BigFraction.of(bigIntOf(5), bigIntOf(6))
        val rows = listOf(
            "lower strict" to Linear.exactInterval(x, one, BigFraction.ZERO, fiveHalves, lowerStrict = true),
            "upper strict" to Linear.exactInterval(x, one, fiveHalves, BigFraction.ofLong(4), upperStrict = true),
            "both strict" to Linear.exactInterval(x, one, third, fiveHalves, lowerStrict = true, upperStrict = true),
            "fractional coeff" to Linear.exactInterval(x, listOf(half), BigFraction.ZERO, fiveSixths, true),
            "collapse lower" to Linear.exactInterval(x, one, half, BigFraction.ONE, lowerStrict = true),
            "collapse upper" to Linear.exactInterval(x, one, BigFraction.ONE, threeHalves, upperStrict = true),
            "collapse both" to Linear.exactInterval(x, one, half, fourThirds, lowerStrict = true, upperStrict = true),
            "infeasible" to Linear.exactInterval(x, one, BigFraction.ZERO, half, lowerStrict = true),
        )
        val forward = VarRemap(intArrayOf(), intArrayOf(1))
        val back = VarRemap(intArrayOf(), intArrayOf(0, 0))
        for ((label, row) in rows) {
            val remapped = row.remap(forward)

            assertEquals(row.structuralKey(), remapped.remap(back).structuralKey(), "$label key")
            assertEquals(remapped.structuralKey().hashCode(), row.remapStructuralHash(forward), "$label hash")
        }
    }

    @Test
    fun `strict integer intervals with mixed denominators should round-trip through factor codecs`() {
        val codecs = FactorCodecs.builtin
        val x = intArrayOf(Term.ofIntVar(0))
        val one = listOf(BigFraction.ONE)
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))
        val third = BigFraction.of(BIG_ONE, bigIntOf(3))
        val fourThirds = BigFraction.of(bigIntOf(4), bigIntOf(3))
        val threeHalves = BigFraction.of(bigIntOf(3), bigIntOf(2))
        val fiveHalves = BigFraction.of(bigIntOf(5), bigIntOf(2))
        val fiveSixths = BigFraction.of(bigIntOf(5), bigIntOf(6))
        val rows = listOf(
            "lower strict" to Linear.exactInterval(x, one, BigFraction.ZERO, fiveHalves, lowerStrict = true),
            "upper strict" to Linear.exactInterval(x, one, fiveHalves, BigFraction.ofLong(4), upperStrict = true),
            "both strict" to Linear.exactInterval(x, one, third, fiveHalves, lowerStrict = true, upperStrict = true),
            "fractional coeff" to Linear.exactInterval(x, listOf(half), BigFraction.ZERO, fiveSixths, true),
            "collapse lower" to Linear.exactInterval(x, one, half, BigFraction.ONE, lowerStrict = true),
            "collapse upper" to Linear.exactInterval(x, one, BigFraction.ONE, threeHalves, upperStrict = true),
            "collapse both" to Linear.exactInterval(x, one, half, fourThirds, lowerStrict = true, upperStrict = true),
            "infeasible" to Linear.exactInterval(x, one, BigFraction.ZERO, half, lowerStrict = true),
        )
        for ((label, row) in rows) {
            val reloaded = codecs.decodeFromJsonElement(codecs.encodeToJsonElement(row))

            val decoded = assertIs<Linear>(reloaded, label)
            assertEquals(row.structuralKey(), decoded.structuralKey(), label)
        }
    }

    @Test
    fun `strict integer intervals with mixed denominators should retain exact authored tolerance rows`() {
        val x = intArrayOf(Term.ofIntVar(0))
        val one = listOf(BigFraction.ONE)
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))
        val third = BigFraction.of(BIG_ONE, bigIntOf(3))
        val fourThirds = BigFraction.of(bigIntOf(4), bigIntOf(3))
        val fiveHalves = BigFraction.of(bigIntOf(5), bigIntOf(2))
        val fiveSixths = BigFraction.of(bigIntOf(5), bigIntOf(6))
        val cases = listOf(
            "lower strict" to (Linear.exactInterval(x, one, BigFraction.ZERO, fiveHalves, lowerStrict = true) to
                setOf(1L, 2L)),
            "upper strict" to (Linear.exactInterval(x, one, fiveHalves, BigFraction.ofLong(4), upperStrict = true) to
                setOf(3L)),
            "both strict" to (Linear.exactInterval(x, one, third, fiveHalves, lowerStrict = true, upperStrict = true) to
                setOf(1L, 2L)),
            "fractional coeff" to (Linear.exactInterval(x, listOf(half), BigFraction.ZERO, fiveSixths, true) to
                setOf(1L)),
            "collapse both" to (Linear.exactInterval(x, one, half, fourThirds, true, true) to setOf(1L)),
            "infeasible" to (Linear.exactInterval(x, one, BigFraction.ZERO, half, lowerStrict = true) to emptySet()),
        )
        for ((label, entry) in cases) {
            val (row, expected) = entry
            val authored = row.toleranceRows()

            val authoredPoints = (0L..5L).filter { value ->
                authored.all { side ->
                    val c = side.constants as IntegralConstants
                    val lhs = c.exactCoeff(0) * bigIntOf(value)
                    when (side.relation) {
                        LinearOp.LE -> lhs <= c.exactBound
                        LinearOp.GE -> lhs >= c.exactBound
                        LinearOp.EQ -> lhs == c.exactBound
                        LinearOp.NE -> lhs != c.exactBound
                    }
                }
            }.toSet()

            assertEquals(expected, authoredPoints, label)
        }
    }
}

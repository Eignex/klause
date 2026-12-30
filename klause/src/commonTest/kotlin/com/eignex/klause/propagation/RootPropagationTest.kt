package com.eignex.klause.propagation
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.RunsDomain
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.DeducedRestrictions
import com.eignex.klause.solver.*
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyBooleanArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.test.fail

class RootPropagationTest {

    @Test
    fun `unchanged sparse sets should not repeat input assumptions`() {
        for (values in listOf(longArrayOf(0, 100_000), longArrayOf(Long.MIN_VALUE, 0, Long.MAX_VALUE))) {
            val problem = Problem(0, 1, arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)), emptyArray())
            val assumptions = Assumptions(
                emptyIntArray(),
                emptyBooleanArray(),
                emptyIntArray(),
                emptyLongArray(),
                deductions = DeducedRestrictions(
                    intSetKeys = intArrayOf(0),
                    intSetOffsets = intArrayOf(0, values.size),
                    intSetValues = values,
                ),
            )

            val result = implied(problem.propagate(assumptions))

            assertEquals(emptyList(), result.deductions.intSetKeys.toList())
        }
    }

    @Test
    fun `sparse signed word domains should capture narrowed survivors without walking gaps`() {
        val cases = listOf(
            longArrayOf(Long.MIN_VALUE, 0, Long.MAX_VALUE),
            longArrayOf(Long.MIN_VALUE, -1),
            longArrayOf(-1, Long.MAX_VALUE),
            longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE + 1, Long.MAX_VALUE - 1, Long.MAX_VALUE),
        )
        for (values in cases) {
            val withExtra = (values.asList() + 1L).sorted().toLongArray()
            val problem = Problem(0, 1, arrayOf(intDomainFromSurvivors(withExtra)), emptyArray())

            val result = implied(problem.propagate(Assumptions.None.withIntHole(0, 1L)))

            assertEquals(listOf(0), result.deductions.intSetKeys.toList())
            assertEquals(values.toList(), result.deductions.intSetValues.toList())
            assertEquals(0, result.deductions.intHoleValues.size)
        }
    }

    @Test
    fun `unchanged compact domains should not expand survivors or walk huge gaps`() {
        val twoRuns = RunsDomain(0L, 1_000_010_000L, longArrayOf(0L, 10_000L, 1_000_000_000L, 1_000_010_000L))
        val wideWithOutlier = RunsDomain(
            0L,
            1_000_000_000_000L,
            longArrayOf(0L, 3_000_000_000L, 1_000_000_000_000L, 1_000_000_000_000L),
        )

        val twoRunsResult = implied(Problem(0, 1, arrayOf(twoRuns), emptyArray()).propagate())
        val wideUnchanged = implied(Problem(0, 1, arrayOf(wideWithOutlier), emptyArray()).propagate())
        val wideNarrowed = implied(
            intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1), wideWithOutlier).propagate(),
        )

        assertTrue(twoRunsResult.deductions.isEmpty)
        assertTrue(wideUnchanged.deductions.isEmpty)
        assertEquals(1L, wideNarrowed.deductions.intMinOrNull(0))
        assertEquals(0, wideNarrowed.deductions.intHoleValues.size)
    }

    @Test
    fun `root propagation should poll cancellation while exporting survivors and new holes`() {
        val twoRuns = RunsDomain(0L, 1_000_002_000L, longArrayOf(0L, 2_000L, 1_000_000_000L, 1_000_002_000L))
        val narrowedProblem = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1), twoRuns)
        var survivorPolls = 0
        val survivorResult = implied(
            narrowedProblem.propagate(cancellation = ExecutionControl { ++survivorPolls > 25 }),
        )

        assertTrue(survivorPolls <= 40, "expected early cancellation, got $survivorPolls polls")
        assertEquals(emptyList(), survivorResult.deductions.intSetKeys.toList())

        val wideProblem = Problem(0, 1, arrayOf(IntDomain(0L, 3_000_000_000L)), emptyArray())
        val state = PropagationState(wideProblem, Assumptions.None)
        state.intDomains[0] = RunsDomain(0L, 3_000_000_000L, longArrayOf(0L, 10L, 100_000L, 3_000_000_000L))
        var holePolls = 0
        val holeResult = state.rootDeductions(Assumptions.None, ExecutionControl { ++holePolls > 25 })

        assertTrue(holePolls <= 40, "expected early cancellation, got $holePolls polls")
        assertTrue(holeResult.deductions.intHoleValues.size < 40)
    }

    @Test
    fun `captured sparse roots should reconstruct surviving values`() {
        val values = longArrayOf(Long.MIN_VALUE, 0, Long.MAX_VALUE)
        val problem = Problem(0, 1, arrayOf(intDomainFromSurvivors(values)), emptyArray())
        val captured = implied(problem.propagate(Assumptions.None.withIntHole(0, 0)))

        val rebuilt = BakedProblem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)),
            factors = emptyArray(),
            seedDeductions = captured,
        )

        val domain = rebuilt.rootIntDomain(0).values
        assertEquals(listOf(Long.MIN_VALUE, Long.MAX_VALUE), (0 until domain.size).map { domain.valueAt(it) })
    }

    @Test
    fun `sparse root pins should retract to the captured domain`() {
        val values = longArrayOf(Long.MIN_VALUE, 0, Long.MAX_VALUE)
        val problem = Problem(0, 1, arrayOf(intDomainFromSurvivors(values)), emptyArray()).bake()
        val session = PropagationSession(problem)

        session.pinInt(0, Long.MAX_VALUE)
        session.popLast()

        assertEquals(problem.rootIntDomain(0), session.intDomain(0))
    }

    private fun lit(v: Int, pos: Boolean) = Lit.make(v, pos)

    private fun implied(r: PropagationResult): PropagationResult.Implied =
        r as? PropagationResult.Implied ?: fail("expected Implied, got $r")

    @Test
    fun `a model stating bounds alone should propagate over the range they close`() {
        val p = intProblem(
            IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(10, 10), null, null),
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3L),
        )

        val r = implied(p.propagate())

        assertEquals(3L, r.deductions.intMaxOrNull(0))
        assertEquals(3L, r.deductions.intMaxOrNull(1))
    }

    @Test
    fun `a clause conflict should report the factors that forced its false literals`() {
        val p = boolProblem(
            3,
            Clause(intArrayOf(lit(0, true))),
            Clause(intArrayOf(lit(0, false), lit(1, true))),
            Clause(intArrayOf(lit(1, false))),
            Clause(intArrayOf(lit(2, true))),
        )

        val result = assertIs<PropagationResult.Unsat>(p.propagate())

        assertEquals(setOf(0, 1, 2), result.conflictFactors.toSet())
    }

    @Test
    fun `a cardinality conflict should report its transitive forcing factors`() {
        val implied = 2_047
        val problem = boolProblem(
            implied + 1,
            Clause(intArrayOf(lit(0, true))),
            Cardinality.exactlyOne(intArrayOf(lit(0, false), lit(implied, true))),
            Clause(intArrayOf(lit(implied, false))),
        )

        val result = assertIs<PropagationResult.Unsat>(problem.propagate())

        assertEquals(setOf(0, 1, 2), result.conflictFactors.toSet())
    }

    @Test
    fun `exactlyOne and a clause should cascade pins together`() {
        val p = boolProblem(
            3,
            Cardinality(intArrayOf(lit(0, true), lit(1, true)), 1, 1),
            Clause(intArrayOf(lit(0, false), lit(2, true))),
        )
        val r = implied(p.propagate(Assumptions(bools = mapOf(1 to false))))
        assertEquals(mapOf(0 to true, 2 to true), r.bools)
    }

    @Test
    fun `rootBake should return Unsat when seed deductions contradict factor propagation`() {
        val boolConflict = BakedProblem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(Clause(intArrayOf(lit(0, false)))),
            seedDeductions = PropagationResult.Implied(bools = mapOf(0 to true)),
        )
        val intConflict = BakedProblem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 10)),
            factors = arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 2)),
            seedDeductions = PropagationResult.Implied(ints = mapOf(0 to 5)),
        )

        val boolUnsat = assertIs<PropagationResult.Unsat>(boolConflict.baked)
        val intUnsat = assertIs<PropagationResult.Unsat>(intConflict.baked)
        assertEquals(emptyList(), boolUnsat.conflictFactors.toList())
        assertEquals(emptyList(), intUnsat.conflictFactors.toList())
    }

    @Test
    fun `propagation session should unwind integer narrowing factors on backtrack`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 9)),
            Linear.implied(lit(0, true), longArrayOf(1), intArrayOf(0), LinearOp.NE, 6),
            Linear.implied(lit(1, true), longArrayOf(1), intArrayOf(0), LinearOp.EQ, 6),
            Linear.implied(lit(2, true), longArrayOf(1), intArrayOf(0), LinearOp.LE, 5),
            numBoolVars = 3,
        )
        val session = PropagationSession(problem)
        assertIs<PropagationResult.Implied>(session.seed(Assumptions.None))

        assertIs<PropagationResult.Implied>(session.pushBool(0, true))
        val withHole = assertIs<PropagationResult.Unsat>(session.pushBool(1, true))
        assertEquals(setOf(0, 1), withHole.conflictFactors.toSet())
        session.popLast()

        assertIs<PropagationResult.Implied>(session.pushBool(1, true))
        val afterPop = assertIs<PropagationResult.Unsat>(session.pushBool(2, true))
        assertEquals(setOf(1, 2), afterPop.conflictFactors.toSet())
    }

    @Test
    fun `rootBake should deduce facts implied jointly by seed deductions and factors`() {
        val boolJoint = BakedProblem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(Clause(intArrayOf(lit(0, false), lit(1, true)))),
            seedDeductions = PropagationResult.Implied(bools = mapOf(0 to true)),
        )
        val intJoint = BakedProblem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            factors = arrayOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 6)),
            seedDeductions = PropagationResult.Implied.EMPTY.withMin(0, 4),
        )

        assertEquals(mapOf(0 to true, 1 to true), implied(boolJoint.baked).bools)
        assertEquals(4L, intJoint.rootIntDomain(0).min)
        assertEquals(2L, intJoint.rootIntDomain(1).max)
    }
}

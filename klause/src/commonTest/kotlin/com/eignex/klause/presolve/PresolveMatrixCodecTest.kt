package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.ExactWitness
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.exactComparison
import com.eignex.klause.lp.OpenIntBounds
import com.eignex.klause.lp.openRelaxation
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PresolveMatrixCodecTest {
    private fun everyFactorShape(): Problem {
        val b0 = Lit.make(0, true)
        val nb1 = Lit.make(1, false)
        val b2 = Lit.make(2, true)
        val factors = arrayOf<Factor>(
            Linear(longArrayOf(2L, -1L), intArrayOf(0, 1), LinearOp.LE, 5L),
            Linear.exact(
                intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.of(bigIntOf(1), bigIntOf(2)), BigFraction.of(bigIntOf(3), bigIntOf(4))),
                LinearOp.LE,
                BigFraction.of(bigIntOf(5), bigIntOf(2)),
            ),
            Linear.exactInterval(
                intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                listOf(BigFraction.of(bigIntOf(1), bigIntOf(2)), BigFraction.of(bigIntOf(1), bigIntOf(3))),
                BigFraction.of(bigIntOf(1), bigIntOf(6)),
                BigFraction.of(bigIntOf(5), bigIntOf(2)),
            ),
            Linear.realInterval(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), -1.0, 4.0),
            ExactRealEquality(
                SourceRealId(2),
                ExactRealValue(ExactRealExpression.Pi),
            ),
            Linear.reified(Lit.make(3, true), longArrayOf(1L, 2L), intArrayOf(0, 1), LinearOp.GE, 3L),
            Linear.reified(
                Lit.make(4, true), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(2.0),
                LinearOp.LE, 6.0,
            ),
            PseudoBoolean(longArrayOf(3L, 2L), intArrayOf(b0, nb1), PbOp.GE, 2L),
            ReifiedPseudoBoolean(3, longArrayOf(2L, 1L), intArrayOf(b0, nb1), PbOp.LE, 2L),
            Cardinality(intArrayOf(b0, nb1, b2), min = 1, max = 2),
            ReifiedCardinality(4, intArrayOf(b0, nb1, b2), min = 1, max = 2),
            Linear.exact(
                intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                listOf(BigFraction.ONE, BigFraction.ONE),
                LinearOp.LE,
                BigFraction.ofLong(4L),
                reification = Linear.Reification.IMPLIED,
                activatorLit = b2,
            ),
            Linear.exactInterval(
                intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                listOf(BigFraction.ONE, BigFraction.ONE),
                BigFraction.ofLong(1L),
                BigFraction.ofLong(3L),
                reification = Linear.Reification.IMPLIED,
                activatorLit = Lit.negate(b2),
            ),
            Clause(intArrayOf(b0, nb1)),
            Table(intArrayOf(0, 1), longArrayOf(0L, 1L, 1L, 0L)),
            AllDifferent(intArrayOf(0, 1, 2)),
        )
        return Problem.of(
            numBoolVars = 5,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L, 0L), longArrayOf(5L, 5L, 1L), null, null),
            factors = factors,
            numRealVars = 3,
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0, 10.0),
        )
    }

    @Test
    fun `round trip across all linear and nonlinear factor shapes returns original problem when unchanged`() {
        val problem = everyFactorShape()

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        assertFalse(matrix.modified)
        assertFalse(matrix.infeasible)
        assertEquals(10, matrix.liveRowCount)
        assertEquals(6, matrix.liveNonLinearCount)
        assertEquals(16, matrix.liveSlotCount)

        val unchanged = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertSame(problem, unchanged)
    }

    @Test
    fun `forced materialization rebuilds every factor with positive weights and source limits`() {
        val matrix = assertNotNull(PresolveMatrixCodec.load(everyFactorShape()))

        val rebuilt = assertNotNull(PresolveMatrixCodec.materialize(matrix, reuseUnmodifiedOrigins = false))
        assertEquals(16, rebuilt.numFactors)
        val rebuiltPb = rebuilt.factors.filterIsInstance<PseudoBoolean>().single()
        assertTrue(rebuiltPb.weights.all { it > 0L })
        val rebuiltReifiedPb = rebuilt.factors.filterIsInstance<ReifiedPseudoBoolean>().single()
        assertTrue(rebuiltReifiedPb.weights.all { it > 0L })
        val rebuiltCard = rebuilt.factors.filterIsInstance<Cardinality>().single()
        assertEquals(1, rebuiltCard.min)
        assertEquals(2, rebuiltCard.max)
        val rebuiltReifiedCard = rebuilt.factors.filterIsInstance<ReifiedCardinality>().single()
        assertEquals(1, rebuiltReifiedCard.min)
        assertEquals(2, rebuiltReifiedCard.max)
    }

    @Test
    fun `fixed column substitution preserves reified floating equality and disequality`() {
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            val comparison = Linear.reified(
                Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), op, 2.0,
            )
            val problem = Problem.of(
                numBoolVars = 1,
                numIntVars = 1,
                intDomains = arrayOf(IntDomain(1, 1)),
                factors = arrayOf(comparison),
                numRealVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(2.0),
            )
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem))

            matrix.propagateFixedColumns()
            val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))

            val row = assertIs<Linear>(reduced.factors.single())
            val witness = object : ExactWitness {
                override fun truth(boolVar: Int) = true
                override fun at(column: Int) = if (column == 0) BigFraction.ZERO else BigFraction.ONE
            }
            assertEquals(op == LinearOp.NE, row.exactComparison(1, true, witness::truth).holdsAt(witness))
        }
    }

    @Test
    fun `indicators specialize when trigger is fixed and tombstone when trigger is excluded`() {
        val triggered = Linear.exact(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ONE),
            LinearOp.GE,
            BigFraction.ofLong(4L),
            reification = Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, true),
        )
        val inactive = Linear.exactInterval(
            intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
            listOf(BigFraction.ONE, BigFraction.ONE),
            BigFraction.ofLong(0L),
            BigFraction.ofLong(1L),
            reification = Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, false),
        )
        val problem = Problem.of(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null),
            factors = arrayOf(Clause(intArrayOf(Lit.make(0, true))), triggered, inactive),
        )

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        assertTrue(matrix.modified)
        assertEquals(1, matrix.liveSlotCount)
        assertEquals(4L, matrix.columns.intLower(0))
    }

    @Test
    fun `bell3a shaped open real nonnegativity folds into realLower and avoids negative part split columns`() {
        // Two open real columns with single-variable nonnegativity rows (-r0 <= 0, r1 >= 0) plus a coupling row.
        val r0NonNeg = Linear(emptyIntArray(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 0.0)
        val r1NonNeg = Linear.exact(
            intArrayOf(Term.ofRealVar(1)),
            listOf(BigFraction.ONE),
            LinearOp.GE,
            BigFraction.ZERO,
        )
        val coupling = Linear(
            intArrayOf(0),
            doubleArrayOf(1.0),
            intArrayOf(0, 1),
            doubleArrayOf(1.0, 2.0),
            LinearOp.LE,
            10.0,
        )
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0L, 5L)),
            factors = arrayOf(r0NonNeg, r1NonNeg, coupling),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        assertFalse(matrix.infeasible)
        assertEquals(0.0, matrix.columns.realLower(0))
        assertEquals(0.0, matrix.columns.realLower(1))
        assertEquals(1, matrix.liveRowCount)

        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(0.0, materialized.realLower[0])
        assertEquals(0.0, materialized.realLower[1])
        assertEquals(1, materialized.numFactors)
        assertTrue(materialized.factors.all { f -> (f as? Linear)?.size != 1 })

        val realLinearFactors = materialized.factors.filterIsInstance<Linear>().filter { it.realConstants != null }
        val openRx = openRelaxation(
            bounds = arrayOf(OpenIntBounds(0L, 5L)),
            constraints = emptyList(),
            realConstraints = realLinearFactors,
            realLower = materialized.realLower,
            realUpper = materialized.realUpper,
        )
        assertEquals(2, openRx.realCol.size)
        assertEquals(3, openRx.builder.varCount)

        val cpRx = CpToLpRelaxation(materialized, objective = null).build(PropagationSession(materialized))
        // 1 integer column + 2 unsplit real columns = 3 total columns (0 negative-part split columns).
        assertEquals(3, cpRx.model.n)
    }

    @Test
    fun `budget charging records counted matrix work rowVisits and cancels cooperatively`() {
        val rows = Array<Factor>(10) { k ->
            Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 10L + k)
        }
        val problem = Problem.of(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(20L, 20L), null, null),
            factors = rows,
        )

        val budget = PresolveBudget(10_000L)
        val control = budget.orSpent(ExecutionControl.Never)
        val matrix = assertNotNull(
            budget.observe("matrix-test", PresolveLane.SOURCE, { PresolveSizeStats(10, 0, 2) }, null) {
                val loaded = assertNotNull(PresolveMatrixCodec.load(problem, control = control))
                val cursor = loaded.newCursor()
                for (slot in assertNotNull(loaded.drainChangedSlots(cursor, control))) {
                    assertNotNull(loaded.readRow(slot, control))
                }
                loaded
            },
        )
        assertTrue(budget.spent() > 0L)
        val stats = assertNotNull(budget.lastInvocation)
        assertEquals(rows.size.toLong(), stats.rowVisits)
        assertEquals(budget.spent(), stats.work)
        assertEquals(10, matrix.liveRowCount)

        // Tiny budget cancels load cooperatively while retaining charged work.
        val tinyBudget = PresolveBudget(5L)
        val cancelled = PresolveMatrixCodec.load(problem, control = tinyBudget.orSpent(ExecutionControl.Never))
        assertNull(cancelled)
        assertTrue(tinyBudget.spent() > 0L)
    }

    @Test
    fun `interrupted transaction rolls back slots columns occurrences and change logs while keeping work charged`() {
        val problem = Problem.of(
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null),
            factors = arrayOf(
                Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 10L),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val cursor = matrix.newCursor()
        matrix.syncCursor(cursor)

        val budget = PresolveBudget(1_000L)
        var polls = 0
        val stopAfterSecondPoll = budget.orSpent(ExecutionControl { ++polls >= 2 })

        val result = matrix.runTransaction(stopAfterSecondPoll) {
            matrix.pinBool(0, true, stopAfterSecondPoll)
            matrix.tightenIntUpper(0, 4L, stopAfterSecondPoll)
            matrix.tightenRealLower(0, 1.5, stopAfterSecondPoll)
            matrix.tombstone(1, stopAfterSecondPoll)
            matrix.replaceRow(
                0,
                MatrixRow.ofLong(
                    intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)), longArrayOf(1L, 2L), false, 0L, true, 8L,
                ),
                control = stopAfterSecondPoll,
            )
            matrix.addRow(
                MatrixRow.ofLong(
                    intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)), longArrayOf(2L, 1L), false, 0L, true, 9L,
                ),
                control = stopAfterSecondPoll,
            )
            "committed"
        }

        assertNull(result)
        assertTrue(budget.spent() > 0L)
        assertFalse(matrix.modified)
        assertFalse(matrix.infeasible)
        assertFalse(matrix.columns.isBoolPinned(0))
        assertEquals(10L, matrix.columns.intUpper(0))
        assertEquals(Double.NEGATIVE_INFINITY, matrix.columns.realLower(0))
        assertEquals(2, matrix.slotCount)
        assertEquals(2, matrix.liveSlotCount)
        assertEquals(1, matrix.liveRowCount)
        assertEquals(1, matrix.liveNonLinearCount)
        assertEquals(1, matrix.occurrences.boolDegree(0))
        assertEquals(1, matrix.occurrences.boolDegree(1))
        assertEquals(1, matrix.occurrences.intDegree(0))
        assertEquals(1, matrix.occurrences.intDegree(1))
        val restoredRow = assertIs<MatrixRow.LongRow>(matrix.rowOrNull(0))
        assertEquals(10L, restoredRow.upper)
        assertEquals(emptyList(), matrix.drainChangedSlots(cursor).toList())
        assertEquals(emptyList(), matrix.drainChangedIntCols(cursor).toList())
    }

    @Test
    fun `runTransaction should roll back when bounded polling stop fires inside block`() {
        val problem = Problem.of(
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null),
            factors = arrayOf(
                Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 10L),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val budget = PresolveBudget(1_000L)
        var stopped = false
        val control = budget.orSpent(ExecutionControl { stopped }).withBoundedPolling()

        val result = matrix.runTransaction(control) {
            matrix.addBoolColumn(control)
            matrix.tombstone(1, control)
            stopped = true
            "committed"
        }

        assertNull(result)
        assertEquals(2, matrix.numBoolVars)
        assertFalse(matrix.modified)
        assertTrue(matrix.isLive(1))
    }

    @Test
    fun `runTransaction should roll back when block returns null`() {
        val problem = Problem.of(
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null),
            factors = arrayOf(
                Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 10L),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))

        val result = matrix.runTransaction<String> {
            matrix.addBoolColumn()
            matrix.tombstone(1)
            null
        }

        assertNull(result)
        assertEquals(2, matrix.numBoolVars)
        assertFalse(matrix.modified)
        assertTrue(matrix.isLive(1))
    }

    @Test
    fun `exact ingestion should preserve authored contributions on repeated floating columns`() {
        val tiny = 1.0 / (1L shl 54).toDouble()
        val row = Linear(
            intVars = intArrayOf(0, 0),
            intCoeffs = doubleArrayOf(1.0, tiny),
            realVars = emptyIntArray(),
            realCoeffs = doubleArrayOf(),
            op = LinearOp.GE,
            bound = 1.0,
            strict = true,
        )
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0L, 1L)),
            factors = arrayOf(row),
        )

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))

        assertFalse(matrix.infeasible)
        assertEquals(1L, matrix.columns.intLower(0))
        assertEquals(1L, matrix.columns.intUpper(0))
    }

    @Test
    fun `exact ingestion should preserve a strict bound when complementing a large floating Boolean literal`() {
        val row = Linear.real(
            intVars = emptyIntArray(),
            intCoeffs = doubleArrayOf(),
            realVars = emptyIntArray(),
            realCoeffs = doubleArrayOf(),
            op = LinearOp.LE,
            bound = 1.0,
            strict = true,
            boolLits = intArrayOf(Lit.make(0, false)),
            boolCoeffs = doubleArrayOf((1L shl 54).toDouble()),
        )
        val problem = Problem.of(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(row),
        )

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))

        assertFalse(matrix.infeasible)
        assertEquals(true, matrix.columns.boolValueOrNull(0))
    }
}

package com.eignex.klause.presolve

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ProbingTest {
    private fun probed(problem: Problem): Problem =
        Presolver.run(problem.bake(), PresolveConfig.parse("off,+probe").withEffort(maxRounds = 1)).problem

    private fun probeSource(
        problem: Problem,
        control: ExecutionControl = ExecutionControl.Never,
        resume: ProbeResumeState = ProbeResumeState(),
    ): Pair<PresolveMatrix, MatrixPassResult> {
        val matrix = checkNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val result = Probing.probeIntervalOnMatrix(matrix, matrix.newCursor(), control, resume)
        return matrix to result
    }

    private fun assertStopsWithinStride(problem: Problem, vararg allowances: Long) {
        for (allowance in allowances) {
            val budget = PresolveBudget(allowance)

            val (_, result) = probeSource(problem, budget.orSpent(ExecutionControl.Never))

            assertFalse(result.changed, "allowance=$allowance")
            assertFalse(result.infeasible)
            assertTrue(result.interrupted, "allowance=$allowance")
            assertTrue(budget.spent() in allowance..allowance + 639, "spent=${budget.spent()}")
        }
    }

    private fun pinnedUnits(matrix: PresolveMatrix): Set<Int> = buildSet {
        for (b in 0 until matrix.numBoolVars) {
            if (matrix.columns.isNewlyPinnedBool(b)) {
                add(Lit.make(b, checkNotNull(matrix.columns.boolValueOrNull(b))))
            }
        }
    }

    private fun feasibleAssignments(problem: Problem): Set<String> = buildSet {
        forEachBoxPoint(problem.finiteIntDomains()) { ints ->
            for (mask in 0 until (1 shl problem.numBoolVars)) {
                val bools = boolPoint(mask, problem.numBoolVars)
                if (isFeasible(problem, ints, bools)) add(ints.joinToString(",") + "|" + mask)
            }
        }
    }

    @Test
    fun `a failed literal should be emitted as a forcing unit`() {
        // b0 = true forces both b1 and !b1.
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
        )
        val out = probed(problem)
        assertTrue(Lit.make(0, false) in unitLiterals(out))
        assertEquals(feasibleAssignments(problem), feasibleAssignments(out))
    }

    @Test
    fun `a bound implied under both polarities should be tightened`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 10)),
            Linear.reified(
                activatorLit = Lit.make(0, true),
                coeffs = intArrayOf(1),
                vars = intArrayOf(0),
                op = LinearOp.GE,
                bound = 2,
            ),
            Linear.reified(
                activatorLit = Lit.make(1, true),
                coeffs = intArrayOf(1),
                vars = intArrayOf(0),
                op = LinearOp.GE,
                bound = 7,
            ),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            numBoolVars = 2,
        )
        val out = probed(problem)
        assertEquals(2L, out.finiteIntDomain(0).min)
        assertEquals(feasibleAssignments(problem), feasibleAssignments(out))
    }

    @Test
    fun `unused columns should not block probing of later failed literals`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
        )
        assertTrue(Lit.make(1, false) in unitLiterals(probed(problem)))
        val baked = problem.bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false))
        Probing.probeFiniteOnMatrix(matrix, matrix.newCursor(), baked, ExecutionControl.Never)
        assertEquals(setOf(Lit.make(1, false)), pinnedUnits(matrix))
    }

    @Test
    fun `a consequence holding under only one polarity should not be applied`() {
        // b0 <-> (x >= 6) bounds x only under b0 = true.
        val problem = intProblem(
            arrayOf(IntDomain(0, 10)),
            Linear.reified(
                activatorLit = Lit.make(0, true),
                coeffs = intArrayOf(1),
                vars = intArrayOf(0),
                op = LinearOp.GE,
                bound = 6,
            ),
            numBoolVars = 1,
        )
        val out = probed(problem)
        assertEquals(0L, out.finiteIntDomain(0).min)
        assertTrue(unitLiterals(out).isEmpty())
        assertEquals(feasibleAssignments(problem), feasibleAssignments(out))
    }

    @Test
    fun `source probing should fix the activator of a row the declared range rules out`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 100)),
            factors = listOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, -1),
            ),
            openIntHi = booleanArrayOf(true),
        )

        val (matrix, result) = probeSource(problem)

        assertTrue(result.changed)
        assertEquals(setOf(Lit.make(0, false)), pinnedUnits(matrix))
    }

    @Test
    fun `source probing should force the other polarity of a failed literal on an open column`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 0)),
            factors = listOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 10),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            ),
            openIntLo = booleanArrayOf(true),
            openIntHi = booleanArrayOf(true),
        )

        val (matrix, result) = probeSource(problem)

        assertTrue(result.changed)
        assertTrue(Lit.make(0, false) in pinnedUnits(matrix))
    }

    @Test
    fun `source probing should close an open side both polarities bound`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 100)),
            factors = listOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 5),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 7),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            ),
            openIntHi = booleanArrayOf(true),
        )

        val (matrix, result) = probeSource(problem)

        assertTrue(result.changed)
        assertTrue(matrix.columns.hasIntUpper(0))
        assertEquals(7L, matrix.columns.intUpper(0))
    }

    @Test
    fun `source probing should leave a consequence of only one polarity alone`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 100)),
            factors = listOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 6),
            ),
            openIntHi = booleanArrayOf(true),
        )

        assertFalse(probeSource(problem).second.changed)
    }

    @Test
    fun `root fixed columns should not emit redundant units`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, false))),
        ).bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))

        Probing.probeFiniteOnMatrix(matrix, matrix.newCursor(), problem, ExecutionControl.Never)

        assertEquals(setOf(Lit.make(2, true)), pinnedUnits(matrix))
    }

    @Test
    fun `unused columns should cause no finite probe construction`() {
        val problem = Problem(16, 0, emptyArray(), emptyList()).bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val budget = PresolveBudget(Long.MAX_VALUE)

        val result = Probing.probeFiniteOnMatrix(
            matrix, matrix.newCursor(), problem, budget.orSpent(ExecutionControl.Never),
        )

        assertFalse(result.changed)
        assertEquals(0L, budget.rootConstructionEntries)
    }

    @Test
    fun `source probing should reach failed literals beyond 2048 free booleans`() {
        val target = 2060
        val clauses = listOf(
            Clause(IntArray(target) { Lit.make(it, true) }),
            Clause(intArrayOf(Lit.make(target, false), Lit.make(target + 1, true))),
            Clause(intArrayOf(Lit.make(target, false), Lit.make(target + 1, false))),
        )
        val problem = Problem(target + 2, 0, emptyArray(), clauses)

        val sourceMatrix = checkNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val sourceRes = Probing.probeIntervalOnMatrix(sourceMatrix, sourceMatrix.newCursor())
        assertTrue(sourceRes.changed)
        assertTrue(Lit.make(target, false) in pinnedUnits(sourceMatrix))
    }

    @Test
    fun `finite probing should reach failed literals beyond 2048 free booleans`() {
        val target = 2060
        val clauses = listOf(
            Clause(IntArray(target) { Lit.make(it, true) }),
            Clause(intArrayOf(Lit.make(target, false), Lit.make(target + 1, true))),
            Clause(intArrayOf(Lit.make(target, false), Lit.make(target + 1, false))),
        )
        val baked = Problem(target + 2, 0, emptyArray(), clauses).bake()
        val finiteMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false))
        val finiteRes = Probing.probeFiniteOnMatrix(finiteMatrix, finiteMatrix.newCursor(), baked)
        assertTrue(finiteRes.changed)
        assertTrue(Lit.make(target, false) in pinnedUnits(finiteMatrix))
    }

    @Test
    fun `interrupted probing should resume at the next unprobed boolean`() {
        val clauses = (0 until 20 step 2).map { v ->
            Clause(intArrayOf(Lit.make(v, true), Lit.make(v + 1, true)))
        } + listOf(
            Clause(intArrayOf(Lit.make(20, false), Lit.make(21, true))),
            Clause(intArrayOf(Lit.make(20, false), Lit.make(21, false))),
        )
        val problem = Problem(22, 0, emptyArray(), clauses)
        val matrix = checkNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val resume = ProbeResumeState()

        val firstBudget = PresolveBudget(3500L)
        val first = Probing.probeIntervalOnMatrix(matrix, cursor, firstBudget.orSpent(ExecutionControl.Never), resume)
        assertTrue(first.interrupted)
        assertFalse(Lit.make(20, false) in pinnedUnits(matrix))

        val secondBudget = PresolveBudget(Long.MAX_VALUE)
        val second = Probing.probeIntervalOnMatrix(matrix, cursor, secondBudget.orSpent(ExecutionControl.Never), resume)
        assertTrue(second.changed)
        assertFalse(second.interrupted)
        assertTrue(Lit.make(20, false) in pinnedUnits(matrix))
    }

    @Test
    fun `interrupted mid-probe boolean should be retried on resume instead of skipped`() {
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, false))),
        )
        val problem = Problem(4, 0, emptyArray(), clauses)
        val matrix = checkNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val resume = ProbeResumeState()

        val firstBudget = PresolveBudget(530L)
        val first = Probing.probeIntervalOnMatrix(matrix, cursor, firstBudget.orSpent(ExecutionControl.Never), resume)
        assertTrue(first.interrupted)
        assertFalse(Lit.make(0, false) in pinnedUnits(matrix))

        val secondBudget = PresolveBudget(Long.MAX_VALUE)
        val second = Probing.probeIntervalOnMatrix(matrix, cursor, secondBudget.orSpent(ExecutionControl.Never), resume)
        assertTrue(second.changed)
        assertFalse(second.interrupted)
        assertTrue(Lit.make(0, false) in pinnedUnits(matrix))
    }

    @Test
    fun `source preparation and root rows should stop within one metered stride`() {
        val problem = Problem(
            0, 8, Array(8) { IntDomain(0, 1) },
            List(8) { Linear(intArrayOf(1), intArrayOf(it), LinearOp.LE, 1) },
        )

        assertStopsWithinStride(problem, 1L, 81L, 201L, 331L, 451L, 581L, 721L)
    }

    @Test
    fun `source root interruption should retain a proved bound`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 10) },
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 5),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 5),
        )
        val budget = PresolveBudget(170L)

        val (matrix, result) = probeSource(problem, budget.orSpent(ExecutionControl.Never))

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertTrue(result.interrupted)
        assertEquals(5L, matrix.columns.intUpper(0))
        assertEquals(10L, matrix.columns.intUpper(1))
        assertTrue(budget.spent() >= 170L)
    }

    @Test
    fun `interrupted hypothetical propagation should never publish its assumption`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
        )

        assertStopsWithinStride(problem, 451L, 491L, 531L, 581L, 631L, 681L, 701L, 781L, 811L)
    }

    @Test
    fun `metered external cancellation should stop compilation within one stride`() {
        val problem = Problem(
            0, 128, Array(128) { IntDomain(0, 1) },
            List(128) { Linear(intArrayOf(1), intArrayOf(it), LinearOp.LE, 1) },
        )
        var work = 0L
        var polls = 0
        val meter = WorkMeter { work += it }
        val token = object : ExecutionControl() {
            override fun isCancelled(): Boolean {
                polls++
                return work >= 451L
            }
            override val accounting: WorkMeter get() = meter
        }

        val (_, result) = probeSource(problem, token)

        assertFalse(result.changed)
        assertFalse(result.infeasible)
        assertTrue(result.interrupted)
        assertTrue(work in 451L..1_090L, "work=$work")
        assertTrue(polls in 1..4, "polls=$polls")
    }

    @Test
    fun `external cancellation should stop source compilation without deductions`() {
        val problem = Problem(
            0, 128, Array(128) { IntDomain(0, 1) },
            List(128) { Linear(intArrayOf(1), intArrayOf(it), LinearOp.LE, 1) },
        )
        var polls = 0
        val token = ExecutionControl { ++polls == 3 }

        val (_, result) = probeSource(problem, token)

        assertEquals(3, polls)
        assertFalse(result.changed)
        assertFalse(result.infeasible)
        assertTrue(result.interrupted)
    }

    @Test
    fun `wide row compilation and propagation should poll individual terms`() {
        val problem = Problem(
            0, 16, Array(16) { IntDomain(0, 1) },
            listOf(Linear(IntArray(16) { 1 }, IntArray(16) { it }, LinearOp.LE, 16)),
        )

        assertStopsWithinStride(problem, 181L, 701L, 851L)
    }

    @Test
    fun `high degree incidence should stop inside a hypothetical column scan`() {
        val problem = Problem(
            129, 0, emptyArray(),
            List(128) { Clause(intArrayOf(Lit.make(0, false), Lit.make(it + 1, true))) },
        )

        assertStopsWithinStride(problem, 21801L, 22441L, 23081L)
    }

    @Test
    fun `binary integer probing lifts knapsack conflicts and indirect variable bounds`() {
        val problem = intProblem(
            arrayOf(
                IntDomain(0, 1),
                IntDomain(0, 1),
                IntDomain(0, 1),
                IntDomain(0, 10),
                IntDomain(0, 10),
            ),
            Linear(intArrayOf(3, 3, 2), intArrayOf(0, 1, 2), LinearOp.LE, 5),
            Linear(intArrayOf(1, -6), intArrayOf(4, 0), LinearOp.GE, 0),
            Linear(intArrayOf(1, 1), intArrayOf(3, 4), LinearOp.LE, 10),
        )

        val (matrix, result) = probeSource(problem)
        val out = checkNotNull(PresolveMatrixCodec.materialize(matrix))

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        val impliedRows = (0 until matrix.slotCount).mapNotNull { slot ->
            if (matrix.isImplied(slot)) matrix.rowOrNull(slot) else null
        }
        assertTrue(impliedRows.any { it.size == 2 && it.containsInt(0) && it.containsInt(1) })
        assertTrue(impliedRows.any { it.size == 2 && it.containsInt(0) && it.containsInt(3) })
        assertEquals(feasibleAssignments(problem), feasibleAssignments(out))
    }

    @Test
    fun `binary integer probing refutes failed binary variable through finite presolve`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        )

        val out = probed(problem)

        assertEquals(IntDomain(0, 0), out.finiteIntDomain(0))
        assertEquals(feasibleAssignments(problem), feasibleAssignments(out))
    }

    @Test
    fun `boolean probing lifts indirect binary conflict and variable bound on both probe lanes`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.GE, 6),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 7),
            numBoolVars = 2,
        )

        val (sourceMatrix, sourceRes) = probeSource(problem)
        assertTrue(sourceRes.changed)
        val sourceClauses = (0 until sourceMatrix.slotCount).mapNotNull { slot ->
            if (sourceMatrix.isImplied(slot)) sourceMatrix.factorOrNull(slot) as? Clause else null
        }
        val sourceVBounds = (0 until sourceMatrix.slotCount).mapNotNull { slot ->
            if (sourceMatrix.isImplied(slot)) sourceMatrix.rowOrNull(slot) else null
        }
        assertTrue(sourceClauses.any { it.literals.size == 2 })
        assertTrue(sourceVBounds.any { it.size == 2 && it.containsBoolTerm(0) && it.containsInt(0) })
        assertEquals(
            feasibleAssignments(problem),
            feasibleAssignments(checkNotNull(PresolveMatrixCodec.materialize(sourceMatrix))),
        )

        val finiteOut = probed(problem)
        assertTrue(
            finiteOut.factors.any { it is Clause && it.literals.size == 2 },
        )
        assertTrue(
            finiteOut.factors.any { f ->
                f is Linear && f.isUnconditional && 0 in f.boolVars && 0 in f.intVars
            },
        )
        assertEquals(feasibleAssignments(problem), feasibleAssignments(finiteOut))
    }

    @Test
    fun `real variable bound lifting stays sound at tolerance boundary and skips relative tolerance`() {
        val baseProblem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(1L, 10L), null, null),
            factors = arrayOf(
                Linear(intArrayOf(1, -6), intArrayOf(1, 0), LinearOp.GE, 0),
                Linear.real(
                    intVars = intArrayOf(1),
                    intCoeffs = doubleArrayOf(1.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.LE,
                    bound = 10.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
            semantics = mpsSemantics.resolve(),
        )

        val (matrix, result) = probeSource(baseProblem)
        assertTrue(result.changed)
        val lifted = (0 until matrix.slotCount).mapNotNull { slot ->
            if (matrix.isImplied(slot)) matrix.rowOrNull(slot) as? MatrixRow.DoubleRow else null
        }.single()
        assertTrue(lifted.hasUpper)
        val tol = checkNotNull(mpsSemantics.feasibilityTolerance).absolute.toDouble()
        val xCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofIntVar(0))]
        val yCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofRealVar(0))]
        // Cuts fractional point (x0 = 0.5, y = 10.0) while admitting tolerance-boundary points on both branches.
        assertTrue(yCoeff * 10.0 + xCoeff * 0.5 > lifted.upper + 1.0)
        assertTrue(yCoeff * (10.0 + tol) + xCoeff * 0.0 <= lifted.upper)
        assertTrue(yCoeff * (4.0 + tol) + xCoeff * 1.0 <= lifted.upper)

        val relSemantics = mpsSemantics.copy(
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.fromDouble(1e-6),
                relative = SemanticRational.fromDouble(1e-4),
            ),
        ).resolve()
        val (relMatrix, relResult) = probeSource(baseProblem.withSourceSemantics(relSemantics))
        assertFalse(relResult.changed)
        assertTrue((0 until relMatrix.slotCount).none { relMatrix.isImplied(it) })
    }

    @Test
    fun `real variable bound lifting accounts for contributor bound slack across wide rows`() {
        val extras = 40
        val numReals = 2 + extras
        val realVars = IntArray(numReals) { it }
        val realCoeffs = DoubleArray(numReals) { 1.0 }
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(1L), null, null),
            factors = arrayOf(
                Linear.real(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(-6.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.GE,
                    bound = 0.0,
                ),
                Linear.real(
                    intVars = IntArray(0),
                    intCoeffs = DoubleArray(0),
                    realVars = realVars,
                    realCoeffs = realCoeffs,
                    op = LinearOp.LE,
                    bound = 10.0,
                ),
            ),
            numRealVars = numReals,
            realLower = DoubleArray(numReals) { 0.0 },
            realUpper = DoubleArray(numReals) { if (it < 2) 10.0 else 1.0 },
            semantics = mpsSemantics.resolve(),
        )

        val (matrix, result) = probeSource(problem)
        assertTrue(result.changed)
        val lifted = (0 until matrix.slotCount).mapNotNull { slot ->
            if (matrix.isImplied(slot)) matrix.rowOrNull(slot) as? MatrixRow.DoubleRow else null
        }.single()
        val tol = checkNotNull(mpsSemantics.feasibilityTolerance).absolute.toDouble()
        val pCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofIntVar(0))]
        val zCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofRealVar(1))]
        // Source-feasible point with p = 1, y = 6, 40 contributors at -0.9*tol, and z = 4 + 36*tol must pass.
        assertTrue(zCoeff * (4.0 + 36.0 * tol) + pCoeff * 1.0 <= lifted.upper)
        assertTrue(zCoeff * 10.0 + pCoeff * 0.5 > lifted.upper + 1.0)
    }

    @Test
    fun `source probing should keep a literal feasible when a huge real bound absorbs the other terms`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(1L), null, null),
            factors = arrayOf(
                Linear.real(
                    intVars = IntArray(0),
                    intCoeffs = DoubleArray(0),
                    realVars = intArrayOf(0, 1),
                    realCoeffs = doubleArrayOf(1.0, 1.0),
                    op = LinearOp.LE,
                    bound = 0.0,
                ),
                Linear.real(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(-100.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.GE,
                    bound = -103.75,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(-1e16, 3.5),
            realUpper = doubleArrayOf(0.0, 10.0),
            semantics = mpsSemantics.resolve(),
        )

        val (matrix, result) = probeSource(problem)

        // x = -3.6, y = 3.5 satisfies both rows with the binary at one.
        assertFalse(result.infeasible)
        assertEquals(1L, matrix.columns.intUpper(0))
    }

    @Test
    fun `real variable bound lifting admits large finite coefficients without an arbitrary cutoff`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(1L), null, null),
            factors = arrayOf(
                Linear.real(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(-4_194_304.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.GE,
                    bound = 0.0,
                ),
                Linear.real(
                    intVars = IntArray(0),
                    intCoeffs = DoubleArray(0),
                    realVars = intArrayOf(0, 1),
                    realCoeffs = doubleArrayOf(1.0, 1.0),
                    op = LinearOp.LE,
                    bound = 8_388_608.0,
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(8_388_608.0, 8_388_608.0),
            semantics = mpsSemantics.resolve(),
        )

        val (matrix, result) = probeSource(problem)
        assertTrue(result.changed)
        val lifted = (0 until matrix.slotCount).mapNotNull { slot ->
            if (matrix.isImplied(slot)) matrix.rowOrNull(slot) as? MatrixRow.DoubleRow else null
        }.single()
        val pCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofIntVar(0))]
        val yCoeff = lifted.coeffs[lifted.indexOfRef(Term.ofRealVar(1))]
        assertTrue(pCoeff > 1_000_000.0)
        assertTrue(yCoeff * 8_388_608.0 + pCoeff * 0.5 > lifted.upper + 1.0)
    }

    @Test
    fun `probing lift slice interrupts and resumes without losing implications on interval lane`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 10), IntDomain(0, 10)),
            Linear(intArrayOf(1, -6), intArrayOf(1, 0), LinearOp.GE, 0),
            Linear(intArrayOf(1, 3), intArrayOf(1, 0), LinearOp.LE, 10),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.EQ, 10),
        )
        val (unslicedMatrix, unslicedRes) = probeSource(problem)
        assertTrue(unslicedRes.changed)
        assertFalse(unslicedRes.interrupted)
        val expectedImplied = (0 until unslicedMatrix.slotCount).count { unslicedMatrix.isImplied(it) }
        assertEquals(2, expectedImplied)

        val slicedTuning = PresolveTuning(probeLiftSliceFloor = 1, probeLiftSliceRatio = 0.0)
        val matrix = checkNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false, tuning = slicedTuning))
        val cursor = matrix.newCursor()
        val resume = ProbeResumeState()

        val first = Probing.probeIntervalOnMatrix(matrix, cursor, resume = resume)
        assertTrue(first.changed)
        assertTrue(first.interrupted)
        assertEquals(1, (0 until matrix.slotCount).count { matrix.isImplied(it) })

        var steps = 1
        var last = first
        while (last.interrupted && steps < 8) {
            last = Probing.probeIntervalOnMatrix(matrix, cursor, resume = resume)
            steps++
        }
        assertFalse(last.interrupted)
        assertEquals(expectedImplied, (0 until matrix.slotCount).count { matrix.isImplied(it) })

        val settled = Probing.probeIntervalOnMatrix(matrix, cursor, resume = resume)
        assertFalse(settled.changed)
        assertFalse(settled.interrupted)
        assertEquals(
            feasibleAssignments(problem),
            feasibleAssignments(checkNotNull(PresolveMatrixCodec.materialize(matrix))),
        )
    }

    @Test
    fun `probing lift slice interrupts and resumes without losing implications on finite lane`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 2), IntDomain(0, 2)),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.GE, 6),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 7),
            AllDifferent(intArrayOf(2, 3)),
            numBoolVars = 2,
        )
        val baked = problem.bake()
        val unsliced = checkNotNull(PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false))
        val unslicedRes = Probing.probeFiniteOnMatrix(unsliced, unsliced.newCursor(), baked)
        assertTrue(unslicedRes.changed)
        assertFalse(unslicedRes.interrupted)
        val expectedImplied = (0 until unsliced.slotCount).count { unsliced.isImplied(it) }
        assertTrue(expectedImplied >= 2)

        val slicedTuning = PresolveTuning(probeLiftSliceFloor = 1, probeLiftSliceRatio = 0.0)
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false, tuning = slicedTuning))
        val cursor = matrix.newCursor()
        val resume = ProbeResumeState()

        val first = Probing.probeFiniteOnMatrix(matrix, cursor, baked, resume = resume)
        assertTrue(first.changed)
        assertTrue(first.interrupted)
        assertEquals(1, (0 until matrix.slotCount).count { matrix.isImplied(it) })

        var steps = 1
        var last = first
        while (last.interrupted && steps < 16) {
            last = Probing.probeFiniteOnMatrix(matrix, cursor, baked, resume = resume)
            steps++
        }
        assertFalse(last.interrupted)
        assertEquals(expectedImplied, (0 until matrix.slotCount).count { matrix.isImplied(it) })

        val settled = Probing.probeFiniteOnMatrix(matrix, cursor, baked, resume = resume)
        assertFalse(settled.changed)
        assertFalse(settled.interrupted)
        assertEquals(
            feasibleAssignments(problem),
            feasibleAssignments(checkNotNull(PresolveMatrixCodec.materialize(matrix))),
        )
    }
}

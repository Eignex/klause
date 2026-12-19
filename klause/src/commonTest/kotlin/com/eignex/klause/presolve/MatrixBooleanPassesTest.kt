package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.Element
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.structural.ComparisonClauseFold
import com.eignex.klause.presolve.structural.StructuralReduction
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MatrixBooleanPassesTest {

    private fun pos(v: Int) = Lit.make(v, true)
    private fun neg(v: Int) = Lit.make(v, false)

    @Test
    fun `incremental cursors skip unchanged rounds with zero visits across matrix passes`() {
        val problem = Problem(
            numBoolVars = 4,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 5), IntDomain(1, 6), IntDomain(2, 7)),
            factors = listOf(
                Linear(intArrayOf(1, 2, 1), intArrayOf(0, 1, 2), LinearOp.LE, 15),
                Linear.reified(Lit.make(0, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 8),
                Clause(intArrayOf(pos(0), pos(1), pos(2))),
                Clause(intArrayOf(neg(1), pos(2), pos(3))),
                Clause(intArrayOf(neg(2), neg(3), pos(0))),
            ),
        )
        val baked = problem.bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false))
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)
        val sizeStats = { PresolveSizeStats(matrix.liveSlotCount, matrix.numBoolVars, matrix.numIntVars) }
        val protectedBools = setOf(0, 1, 2, 3)
        val protectedInts = setOf(0, 1, 2)

        val structuralCursor = matrix.newCursor()
        val compCursor = matrix.newCursor()
        val xorCursor = matrix.newCursor()
        val subsumeCursor = matrix.newCursor()
        val amoCursor = matrix.newCursor()
        val implCursor = matrix.newCursor()
        val bveCursor = matrix.newCursor()
        val bceCursor = matrix.newCursor()
        val probeOpenCursor = matrix.newCursor()
        val probeCursor = matrix.newCursor()
        val symCursor = matrix.newCursor()

        StructuralReduction.reduceOnMatrix(matrix, structuralCursor, isFinite = true, control = token)
        ComparisonClauseFold.foldOnMatrix(matrix, compCursor, protectedBools, control = token)
        XorUnits.deriveOnMatrix(matrix, xorCursor, token)
        OriginalClauseSubsumption.simplifyOnMatrix(matrix, subsumeCursor, token)
        AmoCliqueMerge.mergeOnMatrix(matrix, amoCursor, source = false, control = token)
        ImplicationGraph.reduceOnMatrix(
            matrix, implCursor, isFinite = false, maxCandidates = 64, protectedBools, control = token,
        )
        BoundedVariableElimination.eliminateOnMatrix(matrix, bveCursor, protectedBools, token)
        BlockedClauseElimination.eliminateOnMatrix(matrix, bceCursor, protectedBools, token)
        Probing.probeIntervalOnMatrix(matrix, probeOpenCursor, maxCandidates = 64, control = token)
        Probing.probeFiniteOnMatrix(matrix, probeCursor, baked, maxCandidates = 64, control = token)
        SymmetryBreaking.breakOnMatrix(
            matrix, symCursor, isFinite = true, objectiveIntVars = protectedInts, objectiveBoolVars = protectedBools,
            control = token,
        )

        fun assertZeroWork(label: String, run: () -> Unit) {
            val spentBefore = budget.spent()
            budget.observe(label, PresolveLane.FINITE, sizeStats, null) { run() }
            assertEquals(0L, budget.invocations.last().rowVisits, "$label should have zero row visits")
            assertEquals(spentBefore, budget.spent(), "$label should charge zero work on unchanged matrix")
        }

        assertZeroWork("structural-2") {
            StructuralReduction.reduceOnMatrix(matrix, structuralCursor, isFinite = true, control = token)
        }
        assertZeroWork("comp-2") {
            ComparisonClauseFold.foldOnMatrix(matrix, compCursor, protectedBools, control = token)
        }
        assertZeroWork("xor-2") { XorUnits.deriveOnMatrix(matrix, xorCursor, token) }
        assertZeroWork("subsume-2") { OriginalClauseSubsumption.simplifyOnMatrix(matrix, subsumeCursor, token) }
        assertZeroWork("amo-2") { AmoCliqueMerge.mergeOnMatrix(matrix, amoCursor, source = false, control = token) }
        assertZeroWork("impl-2") {
            ImplicationGraph.reduceOnMatrix(
                matrix, implCursor, isFinite = false, maxCandidates = 64, protectedBools, control = token,
            )
        }
        assertZeroWork("bve-2") {
            BoundedVariableElimination.eliminateOnMatrix(matrix, bveCursor, protectedBools, token)
        }
        assertZeroWork("bce-2") { BlockedClauseElimination.eliminateOnMatrix(matrix, bceCursor, protectedBools, token) }
        assertZeroWork("probe-open-2") {
            Probing.probeIntervalOnMatrix(matrix, probeOpenCursor, maxCandidates = 64, control = token)
        }
        assertZeroWork("probe-2") {
            Probing.probeFiniteOnMatrix(matrix, probeCursor, baked, maxCandidates = 64, control = token)
        }
        assertZeroWork("sym-2") {
            SymmetryBreaking.breakOnMatrix(
                matrix, symCursor, isFinite = true, objectiveIntVars = protectedInts,
                objectiveBoolVars = protectedBools, control = token,
            )
        }
    }

    @Test
    fun `boolean column growth updates matrix structures and rolls back cleanly on transaction abort`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 1)),
            factors = listOf(Clause(intArrayOf(pos(0), pos(1)))),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        matrix.beginTransaction()
        val firstNew = matrix.appendBoolColumns(3)
        assertEquals(2, firstNew)
        assertEquals(5, matrix.numBoolVars)
        assertEquals(5, matrix.occurrences.numBoolVars)
        val addedSlot = matrix.addFactor(Clause(intArrayOf(pos(2), neg(4))))
        assertEquals(1, matrix.occurrences.boolDegree(2))
        assertEquals(1, matrix.occurrences.boolDegree(4))
        assertTrue(matrix.pinBool(3, true))
        assertTrue(matrix.columns.isBoolPinned(3))
        matrix.rollbackTransaction()

        assertEquals(2, matrix.numBoolVars)
        assertEquals(2, matrix.occurrences.numBoolVars)
        assertEquals(1, matrix.liveSlotCount)
        assertFalse(matrix.isLive(addedSlot))
        assertEquals(1, matrix.occurrences.boolDegree(0))
        assertEquals(1, matrix.occurrences.boolDegree(1))
        assertFalse(matrix.columns.boolColumnsModified)

        // Commit path persists grown Boolean columns into materialized Problem.
        matrix.beginTransaction()
        val b = matrix.addBoolColumn()
        assertEquals(2, b)
        matrix.addFactor(Clause(intArrayOf(pos(0), pos(b))))
        matrix.commitTransaction()

        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(3, materialized.numBoolVars)
        assertEquals(2, materialized.factors.size)
    }

    @Test
    fun `structural reduction on matrix handles vacuous cardinality unit pb globals and clipped source declarations`() {
        val literals = intArrayOf(pos(0), pos(1))
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 100)),
            factors = listOf(
                Cardinality(literals, min = 0, max = 2),
                PseudoBoolean(longArrayOf(1L, 1L), literals, PbOp.LE, 1L),
                PseudoBoolean(longArrayOf(1L, 1L), literals, PbOp.LE, 2L),
                Element(idx = 0, result = 1, arr = longArrayOf(10, 20, 30), arrIsVars = false, indexOffset = 0),
            ),
            modelBounds = IntBounds.fromModelBounds(longArrayOf(1, 0), longArrayOf(1, 100), null, null),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val res = StructuralReduction.reduceOnMatrix(matrix, matrix.newCursor(), isFinite = false)

        assertTrue(res.changed)
        assertFalse(res.infeasible)
        assertTrue(res.clippedDeclarations)
        val mat = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertTrue(mat.factors.none { it is Element })
        assertTrue(mat.factors.none { it is PseudoBoolean })
        val card = mat.factors.filterIsInstance<Cardinality>().single()
        assertEquals(0, card.min)
        assertEquals(1, card.max)
        val eq = mat.factors.filterIsInstance<Linear>().single()
        assertEquals(20L, checkNotNull(eq.integerConstants).bound)
    }

    @Test
    fun `comparison clause fold impl graph bve and bce reconstruct valid original witnesses on matrix`() {
        val problem = Problem(
            numBoolVars = 6,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            factors = listOf(
                // Comparison-clause pair over b0, b1 -> ComparisonClause(x0 <= 2 || x1 >= 3)
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(1), LinearOp.GE, 3),
                Clause(intArrayOf(pos(0), pos(1))),
                // Equivalence b2 <-> b3 -> merges b3 into b2
                Clause(intArrayOf(neg(2), pos(3))),
                Clause(intArrayOf(neg(3), pos(2))),
                // Pure-SAT chain over b2, b4, b5 for BVE & BCE
                Clause(intArrayOf(pos(2), pos(4))),
                Clause(intArrayOf(neg(4), pos(5))),
                Clause(intArrayOf(neg(2), neg(5))),
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        assertTrue(ComparisonClauseFold.foldOnMatrix(matrix, matrix.newCursor()).changed)
        assertTrue(
            ImplicationGraph.reduceOnMatrix(matrix, matrix.newCursor(), isFinite = false, maxCandidates = 64).changed,
        )
        assertTrue(BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor()).changed)
        BlockedClauseElimination.eliminateOnMatrix(matrix, matrix.newCursor())

        val mat = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertTrue(mat.factors.any { it is ComparisonClause })
        val rebuild = matrix.composedRebuilds()
        val bools = BooleanArray(6)
        val ints = longArrayOf(1L, 0L)
        rebuild.rebuildInto(bools, ints)
        var a = Assumptions.None
        for (b in bools.indices) a = a.withBool(b, bools[b])
        for (v in ints.indices) a = a.withInt(v, ints[v])
        assertFalse(problem.propagate(a) is PropagationResult.Unsat)
    }

    @Test
    fun `xor units clause subsumption and amo clique merge operate directly on matrix`() {
        val xorProblem = Problem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Xor(intArrayOf(pos(0), pos(1)), targetParity = 1),
                Xor(intArrayOf(pos(0)), targetParity = 1),
            ),
        )
        val xorMatrix = assertNotNull(PresolveMatrixCodec.load(xorProblem, foldSingleVar = false))
        assertTrue(XorUnits.deriveOnMatrix(xorMatrix, xorMatrix.newCursor()).changed)
        assertEquals(true, xorMatrix.columns.boolValueOrNull(0))
        assertEquals(false, xorMatrix.columns.boolValueOrNull(1))

        val subProblem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Clause(intArrayOf(pos(0), pos(1))),
                Clause(intArrayOf(pos(0), neg(1))),
                Clause(intArrayOf(pos(0), pos(2))),
            ),
        )
        val subMatrix = assertNotNull(PresolveMatrixCodec.load(subProblem, foldSingleVar = false))
        assertTrue(OriginalClauseSubsumption.simplifyOnMatrix(subMatrix, subMatrix.newCursor()).changed)
        assertEquals(true, subMatrix.columns.boolValueOrNull(0))

        val amoProblem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Clause(intArrayOf(neg(0), neg(1))),
                Clause(intArrayOf(neg(0), neg(2))),
                Clause(intArrayOf(neg(1), neg(2))),
                Clause(intArrayOf(pos(0), pos(1), pos(2))),
            ),
        )
        val amoMatrix = assertNotNull(PresolveMatrixCodec.load(amoProblem, foldSingleVar = false))
        assertTrue(AmoCliqueMerge.mergeOnMatrix(amoMatrix, amoMatrix.newCursor(), source = true).changed)
        val amoMat = assertNotNull(PresolveMatrixCodec.materialize(amoMatrix))
        val eqOne = amoMat.factors.filterIsInstance<Cardinality>().single()
        assertEquals(1, eqOne.min)
        assertEquals(1, eqOne.max)
        assertEquals(3, eqOne.literals.size)
    }

    @Test
    fun `interval probing on matrix tightens bool and int bounds while leaving real boxes untouched`() {
        val exactProblem = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            declaredIntDomains = IntBounds.fromFiniteBounds(
                lowerBounds = longArrayOf(0L),
                upperBounds = longArrayOf(0L),
                openLo = booleanArrayOf(true),
                openHi = booleanArrayOf(true),
                packedOpenLo = null,
                packedOpenHi = null,
            ).let { com.eignex.klause.ir.SourceIntDomains.ofBounds(it) },
            factors = arrayOf<Factor>(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 4),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 9),
                Clause(intArrayOf(pos(0), pos(1))),
                Linear.reified(
                    Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.GE, 2.5,
                ),
                Linear.reified(
                    Lit.make(1, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.GE, 6.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val exactMatrix = assertNotNull(PresolveMatrixCodec.load(exactProblem, foldSingleVar = false))
        val exactRes = Probing.probeIntervalOnMatrix(exactMatrix, exactMatrix.newCursor(), maxCandidates = 64)

        assertTrue(exactRes.changed)
        assertFalse(exactRes.infeasible)
        assertTrue(exactMatrix.columns.hasIntLower(0))
        assertEquals(4L, exactMatrix.columns.intLower(0))
        assertEquals(Double.NEGATIVE_INFINITY, exactMatrix.columns.realLower(0))

        val numProblem = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            declaredIntDomains = exactProblem.declaredIntDomains,
            factors = exactProblem.factors,
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            semantics = mpsSemantics.resolve(),
        )
        val numMatrix = assertNotNull(PresolveMatrixCodec.load(numProblem, foldSingleVar = false))
        val numRes = Probing.probeIntervalOnMatrix(numMatrix, numMatrix.newCursor(), maxCandidates = 64)

        assertTrue(numRes.changed)
        assertFalse(numRes.infeasible)
        assertTrue(numMatrix.columns.hasIntLower(0))
        assertEquals(4L, numMatrix.columns.intLower(0))
    }

    @Test
    fun `symmetry breaking and objective symmetry add symmetry factors directly on matrix`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 3) },
            factors = listOf(AllDifferent(intArrayOf(0, 1, 2))),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 2L, 2L), constant = 5L)
        val matrix = assertNotNull(
            PresolveMatrixCodec.loadFinite(problem.bake(), objective = objective, foldSingleVar = false),
        )
        val cursor = matrix.newCursor()
        val res = SymmetryBreaking.breakOnMatrix(
            matrix = matrix,
            cursor = cursor,
            isFinite = true,
            objective = objective,
            useObjectiveSymmetry = true,
        )

        assertTrue(res.changed)
        assertFalse(res.infeasible)
        val mat = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertTrue(mat.factors.any { it is SymmetryHandling })
        assertTrue(mat.factors.any { it is Linear })
        // Second call sees no new changes beyond symmetry-breaking factors only after cursor synced.
        assertFalse(
            SymmetryBreaking.breakOnMatrix(
                matrix = matrix,
                cursor = cursor,
                isFinite = true,
                objective = objective,
                useObjectiveSymmetry = true,
            ).changed,
        )
    }

    @Test
    fun `binary column substitution on matrix converts binary columns updates objective and reconstructs witnesses`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            factors = listOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(3L, 5L), constant = 2L)
        val matrix = assertNotNull(
            PresolveMatrixCodec.loadFinite(problem.bake(), objective = objective, foldSingleVar = false),
        )

        val res = BinaryColumnSubstitution.substituteOnMatrix(matrix)

        assertTrue(res.changed)
        assertEquals(2, res.substitutedColumns)
        assertEquals(2, matrix.numBoolVars)
        assertEquals(0L, matrix.columns.intLower(0))
        assertEquals(0L, matrix.columns.intUpper(0))
        assertEquals(0L, matrix.columns.intLower(1))
        assertEquals(0L, matrix.columns.intUpper(1))

        val nextObj = assertNotNull(matrix.objective)
        assertEquals(0L, nextObj.intCoefficientValues[0])
        assertEquals(0L, nextObj.intCoefficientValues[1])
        assertEquals(3L, nextObj.boolWeightValues[0])
        assertEquals(5L, nextObj.boolWeightValues[1])

        val mat = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(2, mat.numBoolVars)
        assertTrue(mat.factors.any { it is Clause })
        val rebuild = matrix.composedRebuilds()
        // Reconstruct (b0=false, b1=true) -> (x0=0, x1=1), truncated back to 1 source Boolean.
        val lift = assertNotNull(rebuild.asSampleLift())
        val lifted = lift(
            com.eignex.klause.solver.Sample(booleanArrayOf(false, true), longArrayOf(0L, 0L)),
        )
        assertEquals(1, lifted.bools.size)
        assertEquals(false, lifted.bools[0])
        assertEquals(0L, lifted.ints[0])
        assertEquals(1L, lifted.ints[1])
    }
}

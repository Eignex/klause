package com.eignex.klause.presolve.structural

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class DuplicateColumnsTest {
    @Test
    fun `interrupted row indexing and rewrite scans should discard the whole column merge`() {
        for (source in listOf(true, false)) {
            var forms = 0
            val row = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10)
            val factor = object : Factor by row, Propagator by row.propagatorProjection() {
                override val linearForm: LinearForm?
                    get() {
                        forms++
                        return row.linearForm
                    }
            }
            val problem = BakedProblem(
                0, 2, Array(2) { IntDomain(0, 2) }, List(4) { factor },
                openIntHi = booleanArrayOf(true, false), alreadyFolded = true,
            )
            // Interrupt during matrix load.
            forms = 0
            val loadToken = ExecutionControl { forms >= 3 }
            val loaded = if (source) {
                PresolveMatrixCodec.load(problem, control = loadToken, foldSingleVar = false)
            } else {
                PresolveMatrixCodec.loadFinite(problem, control = loadToken, foldSingleVar = false)
            }
            if (loaded != null) {
                val loadRes = DuplicateColumns.mergeOnMatrix(
                    loaded, loaded.newCursor(), emptySet(), isFinite = !source, control = loadToken,
                )
                assertFalse(loadRes.changed, "load $source")
                assertTrue(loadRes.interrupted, "load $source")
                if (source) {
                    assertFalse(loaded.columns.hasIntUpper(0))
                } else {
                    assertEquals(2L, loaded.columns.intUpper(0))
                }
            }

            // Interrupt during merge scan / rewrite transaction.
            val mergeMatrix = assertNotNull(
                if (source) {
                    PresolveMatrixCodec.load(problem, foldSingleVar = false)
                } else {
                    PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false)
                },
            )
            val mergeBudget = PresolveBudget(60L)
            val mergeToken = mergeBudget.orSpent(ExecutionControl.Never)
            val mergeRes = DuplicateColumns.mergeOnMatrix(
                mergeMatrix, mergeMatrix.newCursor(), emptySet(), isFinite = !source, control = mergeToken,
            )
            assertFalse(mergeRes.changed, "merge $source")
            assertTrue(mergeRes.interrupted, "merge $source")
            if (source) {
                assertFalse(mergeMatrix.columns.hasIntUpper(0))
            } else {
                assertEquals(2L, mergeMatrix.columns.intUpper(0))
            }
        }
    }

    @Test
    fun `declining every unrepresentable merge should keep the model and its coordinates`() {
        val top = 1L shl 62
        val problem = BakedProblem(0, 2, Array(2) { IntDomain(0, top) },
            listOf(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.NE, -1L)), alreadyFolded = true)
        val budget = PresolveBudget(Long.MAX_VALUE)

        val result = Presolver.run(problem, PresolveConfig.parse("off,+dup-columns"),
            PresolveContext(presolveBudget = budget), budget.orSpent(ExecutionControl.Never))

        assertSame(problem, result.problem)
        assertTrue(result.passesFired.isEmpty())
        assertEquals(PresolveInvocationOutcome.COMPLETE_MISS,
            budget.invocations.single { it.pass == "dup-columns" }.outcome)
        val coordinates = assertNotNull(result.mapping.retainedCoordinates())
        assertEquals(listOf(0, 1), List(2) { coordinates.int(it) })
    }

    @Test
    fun `a declined merge should leave its columns beside an accepted merge`() {
        val top = 1L shl 62
        val wide = Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.NE, -1L)
        val narrow = Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 7)
        val domains = arrayOf(IntDomain(0, top), IntDomain(0, top), IntDomain(0, 5), IntDomain(0, 5))
        val problem = BakedProblem(0, 4, domains, listOf(wide, narrow), alreadyFolded = true)

        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val res = DuplicateColumns.mergeOnMatrix(matrix, matrix.newCursor(), emptySet(), isFinite = true)

        assertTrue(res.changed)
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(2, materialized.factors.size)
        assertEquals(listOf(2), assertIs<Linear>(materialized.factors[1]).vars.toList())
        assertEquals(listOf(top, top, 10L, 5L), List(4) { matrix.columns.intUpper(it) })
        val point = DuplicateColumnMerges(res.finiteBatches).reconstruct(
            Sample(BooleanArray(0), longArrayOf(top, 0, 7, 0)),
        )
        assertEquals(listOf(top, 0L, 2L, 5L), point.ints.toList())
    }

    @Test
    fun `merging extreme columns in successive batches should round trip every aggregate`() {
        val domains = arrayOf(
            IntDomain(-Long.MAX_VALUE, -Long.MAX_VALUE + 20),
            IntDomain(Long.MAX_VALUE - 20, Long.MAX_VALUE),
            IntDomain(-5, 5),
        )
        val problem = BakedProblem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = domains,
            factors = listOf(Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 100)),
            alreadyFolded = true,
        )

        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val res = DuplicateColumns.mergeOnMatrix(matrix, matrix.newCursor(), emptySet(), isFinite = true)

        assertTrue(res.changed)
        val reconstruct = DuplicateColumnMerges(res.finiteBatches)::reconstruct
        for (z in -25L..25L) {
            val result = reconstruct(Sample(BooleanArray(0), longArrayOf(z, 0, 0))).ints
            for (v in domains.indices) assertTrue(result[v] in domains[v].min..domains[v].max)
            assertEquals(bigIntOf(z), bigIntOf(result[0]) + bigIntOf(result[1]) + bigIntOf(result[2]))
        }
    }

    @Test
    fun `duplicate declared columns should reconstruct a feasible assignment`() {
        val source = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3)
        val factor = object : Factor by source, Propagator by source.propagatorProjection() {}
        val model = Problem(0, 2, Array(2) { IntDomain(0, 2) }, listOf(factor))

        checkRoundTrip("declared columns", model, expectMerged = true, expectSat = true)
    }

    private fun isFeasible(problem: Problem, sample: Sample): Boolean {
        var a = Assumptions.None
        for (v in 0 until problem.numBoolVars) a = a.withBool(v, sample.bools[v])
        for (v in 0 until problem.numIntVars) a = a.withInt(v, sample.ints[v])
        return problem.propagate(a) !is PropagationResult.Unsat
    }

    private fun verdictSat(problem: Problem): Boolean =
        BacktrackSolver(problem.bake()).solve(BacktrackParams()) is SolveResult.Sat

    private fun checkRoundTrip(name: String, original: Problem, expectMerged: Boolean, expectSat: Boolean) {
        val baked = original.bake()
        val res = Presolver.run(baked, PresolveConfig.parse("off,+dup-columns").withEffort(maxRounds = 1))
        assertEquals(expectMerged, res.passesFired.isNotEmpty(), "$name: merge expectation wrong")
        val reduced = res.problem
        val reconstruct = res.reconstruct
        assertEquals(expectSat, verdictSat(original), "$name: original verdict unexpected")
        assertEquals(verdictSat(original), verdictSat(reduced), "$name: verdict changed by merge")
        if (verdictSat(reduced)) {
            val solved = BacktrackSolver(reduced.bake()).solve(BacktrackParams())
            check(solved is SolveResult.Sat)
            val full = reconstruct(solved.assignment)
            assertTrue(isFeasible(original, full), "$name: reconstructed sample infeasible in original")
        }
    }

    private fun sourceModel(x: IntDomain, y: IntDomain, openLo: BooleanArray? = null, openHi: BooleanArray? = null) =
        Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(x, y, IntDomain(0, 3)),
            factors = listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 7),
                Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 40),
            ),
            openIntLo = openLo,
            openIntHi = openHi,
        )

    @Test
    fun `source merging should fold a column closed at zero into a representative open above`() {
        val model = sourceModel(IntDomain(0, 100), IntDomain(0, 5), openHi = booleanArrayOf(true, false, false))
        val res = Presolver.runSource(model, PresolveConfig.parse("off,+dup-columns").withEffort(maxRounds = 1))
        val ints = longArrayOf(12, 0, 3)

        res.rebuild.rebuildInto(BooleanArray(0), ints)

        assertTrue(res.passesFired.isNotEmpty())
        assertTrue(res.problem.factors.none { 1 in it.intVars })
        assertEquals(listOf(7L, 5L), ints.take(2), "y takes all it can of 12, x the rest")
    }

    @Test
    fun `source merging should split an aggregate of two free columns`() {
        val free = booleanArrayOf(true, true, false)
        val model = sourceModel(IntDomain(0, 9), IntDomain(0, 9), openLo = free, openHi = free)
        val res = Presolver.runSource(model, PresolveConfig.parse("off,+dup-columns").withEffort(maxRounds = 1))
        val ints = arrayOf(bigIntOf(-3), BIG_ZERO, BIG_ZERO)

        res.rebuild.rebuildInto(BooleanArray(0), ints)

        assertTrue(res.passesFired.isNotEmpty())
        assertEquals(listOf(bigIntOf(-3), BIG_ZERO), ints.take(2))
    }

    @Test
    fun `source merging should leave closed columns whose aggregate would need a wider range`() {
        val model = sourceModel(IntDomain(0, 9), IntDomain(1, 5))

        val res = Presolver.runSource(model, PresolveConfig.parse("off,+dup-columns").withEffort(maxRounds = 1))

        assertTrue(res.passesFired.isEmpty())
    }

    @Test
    fun `source merging should use the declared endpoints of an absorbed column`() {
        for ((boundLower, valueLower) in listOf(0L to 5L, 5L to 0L)) {
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = 2,
                intDomains = arrayOf(IntDomain(0, 10), IntDomain(valueLower, 8)),
                factors = listOf(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 4)),
                modelBounds = IntBounds.fromModelBounds(
                    longArrayOf(0, boundLower), longArrayOf(10, 8), null, Bits(2).also { it.set(0) },
                ),
            )

            val res = Presolver.runSource(problem, PresolveConfig.parse("off,+dup-columns").withEffort(maxRounds = 1))

            assertTrue(res.passesFired.isEmpty())
        }
    }

    @Test
    fun `source merging should not fold a column declaring holes`() {
        val model = sourceModel(
            IntDomain(0, 100),
            IntDomain(0, 4).excludeValue(2),
            openHi = booleanArrayOf(true, false, false),
        )

        val res = Presolver.runSource(model, PresolveConfig.parse("off,+dup-columns").withEffort(maxRounds = 1))

        assertTrue(res.passesFired.isEmpty())
    }

    @Test
    fun `columns that differ in one factor should not be merged`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3)),
            factors = listOf(
                Linear(intArrayOf(2, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 5),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
        )
        checkRoundTrip("differ-one-factor", problem, expectMerged = false, expectSat = true)
    }

    @Test
    fun `a variable in a non-linear factor should not be merged`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3)),
            factors = listOf(
                Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 4),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                AllDifferent(intArrayOf(0, 2), domainMin = 0, domainSize = 4),
            ),
        )
        checkRoundTrip("var-in-global", problem, expectMerged = false, expectSat = true)
    }

    @Test
    fun `an incremental run should match the full merge when a touched column is eligible`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3)),
            factors = listOf(
                Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 4),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
        )
        val full = Presolver.run(problem.bake(), PresolveConfig.parse("off,+dup-columns").withEffort(maxRounds = 1))
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem.bake(), foldSingleVar = false))
        val incremental = DuplicateColumns.mergeOnMatrix(matrix, matrix.newCursor(), emptySet(), isFinite = true)
        assertTrue(incremental.changed)
        assertTrue(full.passesFired.isNotEmpty())
    }

    @Test
    fun `columns should merge after their differing coefficient row is removed`() {
        val model = Problem(
            0, 2, Array(2) { IntDomain(0, 5) },
            listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
                Linear(intArrayOf(1, 2), intArrayOf(0, 1), LinearOp.LE, 8),
            ),
        ).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(model, foldSingleVar = false))
        val cursor = matrix.newCursor()
        assertFalse(DuplicateColumns.mergeOnMatrix(matrix, cursor, emptySet(), isFinite = true).changed)
        matrix.tombstone(1)

        val result = DuplicateColumns.mergeOnMatrix(matrix, cursor, emptySet(), isFinite = true)

        assertTrue(result.changed)
        assertEquals(1, result.finiteBatches.size)
    }

    @Test
    fun `a matrix session should read updated row coefficients after replacement`() {
        val shared = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10)
        val unequal = Linear(intArrayOf(1, 2), intArrayOf(0, 1), LinearOp.LE, 10)
        val first = Problem(0, 2, Array(2) { IntDomain(0, 5) }, listOf(shared)).bake()
        val firstMatrix = assertNotNull(PresolveMatrixCodec.loadFinite(first, foldSingleVar = false))
        val firstRes = DuplicateColumns.mergeOnMatrix(
            firstMatrix, firstMatrix.newCursor(), emptySet(), isFinite = true,
        )
        assertTrue(firstRes.changed)

        val replaced = assertNotNull(PresolveMatrixCodec.loadFinite(first, foldSingleVar = false))
        replaced.replaceRow(0, PresolveMatrixCodec.rowFromLinear(unequal), foldSingleVar = false)
        val replacedRes = DuplicateColumns.mergeOnMatrix(
            replaced, replaced.newCursor(), emptySet(), isFinite = true,
        )
        assertFalse(replacedRes.changed)
    }

    @Test
    fun `every aggregate value should split within extreme and ordinary domains`() {
        val m = Long.MAX_VALUE
        val cases = listOf(
            IntDomain(-m, -m + 100) to IntDomain(m - 100, m),
            IntDomain(Long.MIN_VALUE, Long.MIN_VALUE + 100) to IntDomain(m - 100, m),
            IntDomain(m - 100, m) to IntDomain(-m, -m + 100),
            IntDomain(m - 100, m) to IntDomain(Long.MIN_VALUE, Long.MIN_VALUE + 100),
            IntDomain(-2, 0) to IntDomain(Long.MIN_VALUE + 2, Long.MIN_VALUE + 10),
            IntDomain(0, 2) to IntDomain(m - 10, m - 2),
            IntDomain(-7, 3) to IntDomain(-2, 8),
        )
        for ((keep, drop) in cases) {
            val merge = DuplicateColumnMerge(listOf(ColumnMerge(0, 1, keep, drop)))
            for (z in (keep.min + drop.min)..(keep.max + drop.max)) {
                val result = merge.reconstruct(Sample(BooleanArray(0), longArrayOf(z, 0))).ints

                assertTrue(result[0] in keep.min..keep.max)
                assertTrue(result[1] in drop.min..drop.max)
                assertEquals(bigIntOf(z), bigIntOf(result[0]) + bigIntOf(result[1]))
            }
        }
    }

    @Test
    fun `reverse batches should recover each extreme source column`() {
        val keep = IntDomain(Long.MIN_VALUE, Long.MIN_VALUE + 20)
        val first = IntDomain(Long.MAX_VALUE - 20, Long.MAX_VALUE)
        val second = IntDomain(-5, 5)
        val aggregate = IntDomain(keep.min + first.min, keep.max + first.max)
        val merges = DuplicateColumnMerges(listOf(
            listOf(ColumnMerge(0, 1, keep, first)),
            listOf(ColumnMerge(0, 2, aggregate, second)),
        ))
        for (z in (aggregate.min + second.min)..(aggregate.max + second.max)) {
            val result = merges.reconstruct(Sample(BooleanArray(0), longArrayOf(z, 0, 0))).ints

            assertTrue(result[0] in keep.min..keep.max)
            assertTrue(result[1] in first.min..first.max)
            assertTrue(result[2] in second.min..second.max)
            assertEquals(bigIntOf(z), bigIntOf(result[0]) + bigIntOf(result[1]) + bigIntOf(result[2]))
        }
    }

    @Test
    fun `an aggregate outside the feasible sum should reject reconstruction`() {
        val merge = DuplicateColumnMerge(listOf(ColumnMerge(0, 1, IntDomain(-3, 2), IntDomain(1, 4))))

        assertFailsWith<IllegalStateException> {
            merge.reconstruct(Sample(BooleanArray(0), longArrayOf(-3, 0)))
        }
    }
}

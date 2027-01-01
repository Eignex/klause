package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.executionScope
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ContinuousPresolveTest {
    private val source = Problem(5, 0, emptyArray(), listOf(
        clause(pos(0), pos(1)), clause(neg(0), pos(2)), clause(pos(0), pos(1), pos(3)),
        clause(neg(1), pos(4)),
    ))

    @Test
    fun `automatic admission should release small preparations and borrow lanes on larger inputs`() =
        executionScope(2) { scope ->
            val config = PresolveConfig.DEFAULT.withPassLanes(4, scope)
            val small = config.withSolveLanes(source, 4)
            assertEquals(1, small.passLanes)
            assertNull(small.passScope)
            val large = Problem(4096, 0, emptyArray(), source.factors.toList())
            val borrowed = config.withSolveLanes(large, 4)
            assertEquals(2, borrowed.passLanes)
            assertTrue(borrowed.passScope === scope)
            assertNull(config.withSolveLanes(large, 1).passScope)
        }

    @Test
    fun `compacting and pinning a fork should leave the live postings and bounds unchanged`() {
        val matrix = assertNotNull(PresolveMatrixCodec.load(source))
        val cursor = matrix.syncedCursor()
        matrix.freeze()
        val fork = assertNotNull(matrix.fork(ExecutionControl.Never))
        fork.tombstone(0)
        fork.pinBool(1, true)
        assertFalse(0 in fork.occurrences.liveBoolSlots(0, fork, ExecutionControl.Never))
        assertTrue(0 in matrix.occurrences.liveBoolSlots(0, matrix, ExecutionControl.Never))
        assertFalse(matrix.columns.isBoolPinned(1))
        assertTrue(matrix.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true))
    }

    @Test
    fun `a productive interrupted elimination can finish without another writer`() = executionScope(2) { scope ->
        val count = 64
        val model = Problem(2 * count, 0, emptyArray(), List(count) { i -> clause(pos(2 * i), pos(2 * i + 1)) })
        val base = model.bake()
        val passes = listOf(PresolvePass.ELIMINATE_BOOL_VARS)
        val probe = assertNotNull(PresolveMatrixCodec.load(model))
        val full = PresolveBudget(Long.MAX_VALUE)
        BoundedVariableElimination.eliminateOnMatrix(
            probe, probe.newCursor(), control = full.orSpent(ExecutionControl.Never),
        )
        fun reduce(rounds: Int): PresolveMatrix {
            val budget = PresolveBudget(1_000_000L)
            val stop = budget.orSpent(ExecutionControl.Never)
            val ctx = PresolveContext(presolveBudget = budget)
            val host = MatrixRoundHost(model, true, passes, ctx, stop, base)
            val input = assertNotNull(host.ensureMatrix(stop))
            val grant = input.snapshotWork() + full.spent() * 9 / 10
            ContinuousPresolve(host, passes, base, budget, scope, stop, PresolveTuning.DEFAULT, grant)
                .run(passes, maxRounds = rounds)
            return assertNotNull(host.matrix)
        }

        assertTrue(reduce(1).liveSlotCount in 1 until count)
        val reduced = reduce(2)
        assertEquals(0, reduced.liveSlotCount)
        val values = BooleanArray(model.numBoolVars)
        reduced.composedRebuilds().rebuildInto(values)
        assertTrue(clausesHold(model.factors, values))
    }

    @Test
    fun `competing clause passes should preserve reconstruction`() {
        val budget = PresolveBudget(10_000_000L)
        val config = PresolveConfig.parse("off,+clause-subsume,+bce").withEffort(maxRounds = 1).withPassLanes(4)
        val reduced = PresolvePipeline.prepareSource(source, config, presolveBudget = budget)
        assertFalse(reduced.infeasible)
        assertTrue(reduced.problem.factors.size < source.factors.size)
        val values = booleanArrayOf(true, false, false, false, false)
        assertTrue(clausesHold(reduced.problem.factors, values))
        reduced.rebuild.rebuildInto(values)
        assertTrue(clausesHold(source.factors, values))
        val publishedRows = budget.invocations.sumOf { call ->
            call.matrixAnalysis.filterKeys { it.startsWith("Published") && it.endsWith("NetRows") }.values.sum()
        }
        assertEquals(source.factors.size.toLong() - reduced.problem.factors.size, publishedRows)
        assertTrue(budget.invocations.sumOf { it.work } <= budget.spent())
    }

    @Test
    fun `one publication should admit another pass before the second publication`() = executionScope(2) { scope ->
        val published = mutableListOf<Int>()
        val admissions = mutableListOf<Int>()
        val tasks = ArrayDeque(listOf(1, 2, 3))
        PassQueue<Int>(scope, ExecutionControl.Never).run(
            stopped = { false },
            next = { tasks.removeFirstOrNull()?.also { admissions.add(published.size) } },
            short = { false },
            analyze = { _, _ -> },
            commit = { published.add(it) },
            abandon = { error("abandoned a funded pass") },
        )
        assertEquals(listOf(0, 0, 1), admissions)
        assertEquals(listOf(1, 2, 3), published.sorted())
    }

    @Test
    fun `a stale sweep should remove only the redundant row that was left unchanged`() {
        val model = intProblem(
            Array(4) { IntDomain(0, 9) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 25),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 25),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 12),
        )
        val base = assertNotNull(PresolveMatrixCodec.load(model))
        base.freeze()
        val candidate = assertNotNull(base.fork(ExecutionControl.Never))
        MatrixRowSweep.sweep(candidate, candidate.newCursor())
        assertFalse(candidate.isLive(0))
        assertFalse(candidate.isLive(1))
        val head = assertNotNull(base.fork(ExecutionControl.Never))
        val replacement = assertNotNull(head.rowOrNull(2))
        head.replaceRow(0, replacement)
        head.freeze()

        val edits = MatrixReductions(PresolvePass.STRENGTHEN_COEFFICIENTS, base, candidate)
        val merged = assertNotNull(edits.replay(head, true, ExecutionControl.Never))
        assertFalse(edits.fullyApplied)
        assertTrue(merged.rowOrNull(0) === replacement)
        assertFalse(merged.isLive(1))
        assertTrue(head.isLive(1))
    }

    @Test
    fun `a lone writer can wake another group after idle helpers leave`() = executionScope(4) { scope ->
        val ready = ArrayDeque(listOf(1, 2))
        val published = mutableListOf<Int>()
        PassQueue<Int>(scope, ExecutionControl.Never).run(
            stopped = { false },
            next = { ready.removeFirstOrNull() },
            short = { false },
            analyze = { _, _ -> },
            commit = {
                published.add(it)
                if (published.size == 2) ready.addAll(listOf(3, 4, 5))
            },
            abandon = { error("abandoned a funded pass") },
        )
        assertEquals(listOf(1, 2, 3, 4, 5), published.sorted())
    }

    @Test
    fun `a stopped queue should settle all admitted work without publishing`() = executionScope(2) { scope ->
        val grants = ArrayDeque(listOf(1, 2, 3))
        val returned = mutableListOf<Int>()
        var stopped = false
        PassQueue<Int>(scope, ExecutionControl.Never).run(
            stopped = { stopped.also { stopped = false } },
            next = { grants.removeFirstOrNull() },
            short = { false },
            first = { it == 1 },
            analyze = { task, _ -> if (task == 1) stopped = true },
            commit = { error("published") },
            abandon = { returned.add(it) },
        )
        assertEquals(listOf(1, 2), returned.sorted())
        assertEquals(3, grants.single())
    }

    @Test
    fun `worker failure should join children and settle both grants`() {
        val grants = ArrayDeque(listOf(1, 2))
        val returned = mutableListOf<Int>()
        assertFailsWith<IllegalArgumentException> {
            executionScope(2) { scope ->
                PassQueue<Int>(scope, ExecutionControl.Never).run(
                    stopped = { false },
                    next = { grants.removeFirstOrNull() },
                    short = { false },
                    analyze = { task, _ -> if (task == 1) throw IllegalArgumentException() },
                    commit = { returned.add(it) },
                    abandon = { returned.add(it) },
                )
            }
        }
        assertEquals(listOf(1, 2), returned.sorted())
    }

    @Test
    fun `a live witness should justify only its own stale clause deletion`() {
        val model = Problem(5, 0, emptyArray(), source.factors.toList() + clause(neg(1), pos(4), neg(2)))
        val base = assertNotNull(PresolveMatrixCodec.load(model))
        base.freeze()
        val candidate = assertNotNull(base.fork(ExecutionControl.Never))
        candidate.clauseEdits = mutableListOf()
        val pass = PresolvePass.SUBSUME_CLAUSES
        val state = MatrixPassState(false, listOf(pass))
        assertTrue(pass.applyMatrix(candidate, state, PresolveContext.EMPTY, ExecutionControl.Never).changed)
        val head = assertNotNull(base.fork(ExecutionControl.Never))
        head.tombstone(0)
        head.freeze()
        val merged = assertNotNull(MatrixReductions(pass, base, candidate).replay(head, false, ExecutionControl.Never))
        assertTrue(merged.isLive(2))
        assertFalse(merged.isLive(4))
        assertTrue(head.isLive(4))
        assertTrue(base.isLive(0))
    }

    @Test
    fun `probing should keep a forced literal after an independent dual fix`() {
        val model = Problem(3, 0, emptyArray(), listOf(
            clause(pos(0), pos(1)), clause(pos(0), neg(1)), clause(neg(0), pos(1), pos(2)),
        ))
        val base = assertNotNull(PresolveMatrixCodec.load(model))
        base.freeze()
        val probe = PresolvePass.PROBE
        val dual = PresolvePass.DUAL_FIX
        val state = MatrixPassState(false, listOf(probe, dual))
        val earlier = assertNotNull(base.fork(ExecutionControl.Never))
        val head = assertNotNull(base.fork(ExecutionControl.Never))
        probe.applyMatrix(earlier, state, PresolveContext.EMPTY, ExecutionControl.Never)
        dual.applyMatrix(head, state, PresolveContext.EMPTY, ExecutionControl.Never)
        assertFalse(head.columns.isBoolPinned(0))
        assertEquals(true, head.columns.boolValueOrNull(2))
        head.freeze()

        val edits = MatrixReductions(probe, base, earlier)
        val merged = assertNotNull(edits.replay(head, dual.keepsPriorDeductions(base, head), ExecutionControl.Never))
        assertEquals(true, merged.columns.boolValueOrNull(0))
        assertEquals(true, merged.columns.boolValueOrNull(2))
        assertNull(MatrixReductions(dual, base, head).replay(base, true, ExecutionControl.Never))
    }

    @Test
    fun `removing a transitive implication should keep earlier deductions`() {
        val model = Problem(3, 0, emptyArray(), listOf(
            clause(neg(0), pos(1)), clause(neg(1), pos(2)), clause(neg(0), pos(2)),
        ))
        val base = assertNotNull(PresolveMatrixCodec.load(model))
        base.freeze()
        val head = assertNotNull(base.fork(ExecutionControl.Never))
        val graph = PresolvePass.IMPLICATION_GRAPH
        graph.applyMatrix(head, MatrixPassState(false, listOf(graph)), PresolveContext.EMPTY, ExecutionControl.Never)
        assertEquals(2, head.liveSlotCount)
        assertTrue(graph.keepsPriorDeductions(base, head))
    }

    @Test
    fun `substituting an equivalent literal should invalidate earlier deductions`() {
        val model = Problem(3, 0, emptyArray(), listOf(
            clause(neg(0), pos(1)), clause(neg(1), pos(0)), clause(pos(1), pos(2)),
        ))
        val base = assertNotNull(PresolveMatrixCodec.load(model))
        base.freeze()
        val head = assertNotNull(base.fork(ExecutionControl.Never))
        val graph = PresolvePass.IMPLICATION_GRAPH
        graph.applyMatrix(head, MatrixPassState(false, listOf(graph)), PresolveContext.EMPTY, ExecutionControl.Never)
        assertFalse(graph.keepsPriorDeductions(base, head))
    }

    @Test
    fun `independent bounds should intersect across versions until a column rewrite`() {
        val model = intProblem(arrayOf(IntDomain(0, 9), IntDomain(0, 9)))
        val base = assertNotNull(PresolveMatrixCodec.load(model))
        base.freeze()
        val earlier = assertNotNull(base.fork(ExecutionControl.Never))
        earlier.tightenIntLower(0, 3)
        earlier.excludeIntValue(1, 4)
        val current = assertNotNull(base.fork(ExecutionControl.Never))
        current.tightenIntUpper(0, 7)
        current.tightenIntUpper(1, 8)
        current.freeze()
        val edits = MatrixReductions(PresolvePass.PROBE, base, earlier)
        assertNull(edits.replay(current, false, ExecutionControl.Never))
        val merged = assertNotNull(edits.replay(current, true, ExecutionControl.Never))
        assertTrue(edits.fullyApplied)
        assertEquals(3L, merged.columns.intLower(0))
        assertEquals(7L, merged.columns.intUpper(0))
        assertTrue(merged.columns.isIntValueExcluded(1, 4))
        assertEquals(8L, merged.columns.intUpper(1))
        assertEquals(0L, current.columns.intLower(0))
    }

    @Test
    fun `a delayed probe should still run after dual fixing and keep the forced literal`() {
        val model = Problem(3, 0, emptyArray(), listOf(
            clause(pos(0), pos(1)), clause(pos(0), neg(1)), clause(neg(0), pos(1), pos(2)),
        ))
        val config = PresolveConfig.parse("off,+dual-fix,+probe").withEffort(maxRounds = 1).withPassLanes(2)
        val budget = PresolveBudget(10_000_000L)
        val result = PresolvePipeline.prepareSource(model, config, presolveBudget = budget)
        assertFalse(result.infeasible)
        val trials = budget.invocations.filter { it.matrixAnalysis.isNotEmpty() }
        assertEquals(listOf(PresolvePass.DUAL_FIX.id, PresolvePass.PROBE.id), trials.map { it.pass })
        assertTrue(trials.last().fixedColumns > 0)
    }

    @Test
    fun `a stronger published bound should satisfy an older deduction without another publication`() {
        val base = assertNotNull(PresolveMatrixCodec.load(intProblem(arrayOf(IntDomain(0, 9)))))
        base.freeze()
        val earlier = assertNotNull(base.fork(ExecutionControl.Never))
        earlier.tightenIntLower(0, 3)
        val head = assertNotNull(base.fork(ExecutionControl.Never))
        head.tightenIntLower(0, 5)
        head.freeze()

        val edits = MatrixReductions(PresolvePass.PROBE, base, earlier)
        assertNull(edits.replay(head, true, ExecutionControl.Never))
        assertTrue(edits.fullyApplied)
        assertEquals(5L, head.columns.intLower(0))
    }

    @Test
    fun `saturated callers should drain their own queues before returning`() {
        executionScope(2) { parent ->
            parent.forkJoin(2) {
                val budget = PresolveBudget(10_000_000L)
                val config = PresolveConfig.parse("off,+clause-subsume,+bce").withEffort(maxRounds = 1)
                    .withPassLanes(4, parent)
                val result = PresolvePipeline.prepareSource(source, config, presolveBudget = budget)
                assertTrue(result.problem.factors.size < source.factors.size)
                assertFalse(result.infeasible)
                assertTrue(budget.invocations.any { it.matrixAnalysis.isNotEmpty() })
            }
        }
    }

    @Test
    fun `an unfunded snapshot should leave its grant untouched`() {
        val matrix = assertNotNull(PresolveMatrixCodec.load(source))
        matrix.freeze()
        val budget = PresolveBudget(10L)
        assertNull(matrix.fork(budget.slice(10)))
        assertEquals(budget.allowance, budget.remaining())
    }

    @Test
    fun `one lane and work scheduled solves should stay on the serial path`() {
        for (width in listOf(1, 4)) {
            val config = PresolveConfig.parse("off,+clause-subsume,+bce").withPassLanes(width)
            val budget = PresolveBudget(10_000_000L)
            val stop = if (width == 1) ExecutionControl.Never else ExecutionControl.workScheduled()
            val result = PresolvePipeline.prepareSource(source, config, cancellation = stop, presolveBudget = budget)
            assertFalse(result.infeasible)
            assertTrue(budget.invocations.isNotEmpty())
            assertTrue(budget.invocations.all { it.matrixAnalysis.isEmpty() })
        }
    }

    @Test
    fun `whole bound and hole passes should merge root deductions`() {
        val budget = PresolveBudget(100_000_000L)
        val token = budget.orSpent(ExecutionControl.Never)
        val model = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
        ).bake(token)
        val config = PresolveConfig.parse("off,+probe-int-holes").withPassLanes(2)
        val result = config.withPassScope(token, budget) { scoped ->
            RootBaker.reseed(model, BakeConfig.from(scoped), token, scope = scoped.passScope)
        }
        assertTrue(budget.invocations.any { it.matrixAnalysis.isNotEmpty() })
        assertTrue(budget.invocations.sumOf { it.work } <= budget.spent())
        assertTrue(budget.probeCalls > 0)
        for (v in 0..1) assertEquals(listOf(1L, 2L, 3L), (0L..3L).filter { it in result.rootIntDomain(v) })
    }

    @Test
    fun `a binary rewrite should discard the LP and preserve reconstruction`() = executionScope(2) { scope ->
        val model = intProblem(
            Array(3) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 1),
        ).bake()
        val budget = PresolveBudget(100_000_000L)
        val config = PresolveConfig.parse("off,+lp-harvest,+binary-columns").withPassLanes(2, scope)
        val prepared = PresolvePipeline.prepareSource(model, config, presolveBudget = budget)
        val result = PresolvePipeline.run(prepared, null, config, false)
        assertFalse(scope.isCancelled)
        assertFalse(result.stats.infeasible)
        assertEquals(3, result.problem.numBoolVars)
        val lifted = result.reconstruct(Sample(booleanArrayOf(true, false, false), LongArray(3)))
        assertEquals(listOf(1L, 0L, 0L), lifted.ints.toList())
        assertTrue(budget.invocations.any { it.pass == "lp-harvest" })
        assertTrue(budget.spent() <= budget.allowance)
    }

    @Test
    fun `finite rounds and LP harvest should share the borrowed lanes`() {
        val model = intProblem(
            arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 3),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.LE, 3),
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 5),
        ).bake()
        val budget = PresolveBudget(100_000_000L)
        executionScope(2) { scope ->
            val config = PresolveConfig.parse("off,+lp-harvest,+dup-columns").withPassLanes(4, scope)
            assertEquals(2, config.passLanes)
            val prepared = PresolvePipeline.prepareSource(model, config, presolveBudget = budget)
            val result = PresolvePipeline.run(prepared, null, config, false)
            assertFalse(result.stats.infeasible)
            assertTrue(result.problem.factors.size < model.factors.size)
        }
        assertTrue(budget.invocations.any { it.pass == "lp-harvest" && it.matrixAnalysis.isNotEmpty() })
        assertTrue(budget.spent() <= budget.allowance)
    }
}

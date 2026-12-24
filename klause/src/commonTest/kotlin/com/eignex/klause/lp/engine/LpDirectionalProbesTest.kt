package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisRepair
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpDirectionalProbesTest {
    @Test
    fun `cancellation after a seeded child withholds advice and retains work`() {
        val model = assertNotNull(diagonalCovers().authorityState().ownerWorkingModel())
        RevisedSimplex(model).use { parent ->
            val point = assertNotNull(parent.solve())
            val before = parent.lastMetrics
            var cancelled = false
            val ledger = ProbeLedger()

            val gains = parent.directionalGains(model, intArrayOf(0), longArrayOf(0), 1_000_000L,
                ExecutionControl { cancelled }) {
                ledger.record(it)
                if (it.numerical?.parentValues == true) cancelled = true
            }

            assertNull(gains)
            assertEquals(1, ledger.completed)
            assertEquals(LpProbeDecline.CANCELLED, ledger.decline)
            assertTrue(ledger.work in 1L..1_000_000L)
            assertEquals(before, parent.lastMetrics)
            assertEquals(point.objective, assertNotNull(parent.resolveBounds()).objective, 1e-7)
        }
    }

    @Test
    fun `strict private probes decline repair with the failed work retained`() {
        val model = assertNotNull(pairCovers(3L, 2L, 4L).authorityState().ownerWorkingModel())
        var closed = 0
        RevisedSimplex(model, basisSolverFactory = { matrix ->
            val backend = KotlinBasisSolver(matrix)
            object : BasisSolver by backend {
                override fun refactorize(basicIndex: IntArray): Boolean = false
                override fun refactorizeRepairing(basicIndex: IntArray, control: BasisRepairControl): BasisRepair? =
                    error("unfunded repair")
                override fun close() {
                    closed++
                    backend.close()
                }
            }
        }).use { privateSolver ->
            privateSolver.boundProbeWork(1_000L)

            assertNull(privateSolver.solve())

            assertEquals(LpFloatTermination.WORK, privateSolver.lastTermination)
            assertTrue(privateSolver.lastMetrics.workOps in 1L..1_000L)
            assertEquals(1, closed)
            assertNull(privateSolver.continuationBasis(model))
        }
    }

    @Test
    fun `cancellation after an imported child withholds the comparison and preserves its charge`() {
        val model = assertNotNull(pairCovers(3L, 2L, 4L).authorityState().ownerWorkingModel())
        RevisedSimplex(model).use { parent ->
            assertNotNull(parent.solve())
            val metrics = parent.lastMetrics
            var cancelled = false
            val ledger = ProbeLedger()
            var copies = 0

            assertNull(parent.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                10_000L, ExecutionControl { cancelled }) {
                ledger.record(it)
                if (it.numerical?.factorCopy == true) copies++
                if (ledger.completed == 1) cancelled = true
            })

            assertEquals(1, ledger.completed)
            assertEquals(1, copies)
            assertEquals(LpProbeDecline.CANCELLED, ledger.decline)
            assertTrue(ledger.work in 1L..10_000L)
            assertEquals(metrics, parent.lastMetrics)
            assertEquals(4.5, assertNotNull(parent.resolveBounds()).objective, 1e-7)
        }
    }

    @Test
    fun `pooled child values match independent queries with less work`() {
        for (rowScale in listOf(1L, 1_000_000L)) {
            for (columns in listOf(intArrayOf(0, 1), intArrayOf(1, 0))) {
                val cover = pairCovers(3L, 2L, 4L, rowScale = rowScale)
                val model = assertNotNull(cover.authorityState().ownerWorkingModel())
                RevisedSimplex(model).use { owner ->
                    val point = assertNotNull(owner.solve())
                    assertEquals(rowScale != 1L, owner.scalingMetrics.applied)
                    val source = LpProbeSource(model, point.basis)
                    var independentWork = 0L
                    val independent = columns.map { column ->
                        assertNotNull(owner.directionalValues(source, intArrayOf(column), longArrayOf(0),
                            1_000_000L, ExecutionControl.Never) { independentWork += it.work }).single()
                    }
                    val ledger = ProbeLedger()
                    val numerical = ledger.numerical
                    val preflights = ledger.preflights

                    val result = owner.directionalValues(source, columns, longArrayOf(0, 0),
                        independentWork - 1L, ExecutionControl.Never, ledger::record)
                    val pooled = assertNotNull(result,
                        "scale=$rowScale columns=${columns.toList()} independent=$independentWork " +
                            "work=${ledger.work} decline=${ledger.decline} preflights=$preflights")

                    assertEquals(independent.size, pooled.size)
                    for (index in pooled.indices) {
                        assertEquals(independent[index].down, pooled[index].down, 1e-7)
                        assertEquals(independent[index].up, pooled[index].up, 1e-7)
                    }
                    assertTrue(ledger.work in 1L until independentWork)
                    assertEquals(4, preflights.size)
                    assertEquals(4, numerical.size)
                    assertEquals(0, numerical.count { it.orderHint })
                    assertEquals(1, numerical.count { it.factorCopy })
                    assertTrue(numerical.first().copiedFactorEntries > 0L)
                    assertEquals(0L, numerical.first().basisBuildWork)
                    assertTrue(preflights.first().factorCopyWork > 0L)
                    assertEquals(36L, preflights.first().sourceCopyWorkSaved)
                    assertEquals(0L, preflights.sumOf { it.parentValueWork })
                    assertTrue(numerical.none { it.parentValues })
                    assertEquals(0L, preflights.drop(1).sumOf { it.sourceCopyWorkSaved })
                    assertEquals(280L + preflights.first().factorCopyWork, preflights.first().workspaceWork)
                    assertEquals(numerical.first().copiedFactorEntries, preflights.first().factorCopyEntries)
                    assertTrue(numerical.first().entryLimit >= numerical.first().copiedFactorEntries)
                    assertEquals(3, preflights.count { it.ownerReused })
                    val reuse = if (rowScale == 1L) LpProbeReuse.IDENTITY else LpProbeReuse.SCALED
                    assertTrue(preflights.all { it.reuse == reuse && it.stop == null })
                }
            }
        }
    }

    @Test
    fun `cancellation after a pooled child retires private factors`() {
        for (rowScale in listOf(1L, 1_000_000L)) {
            val model = assertNotNull(pairCovers(3L, 2L, 4L, rowScale = rowScale).authorityState().ownerWorkingModel())
            val solvers = CountedBasisSolvers()
            RevisedSimplex(model, basisSolverFactory = solvers::open).use { owner ->
                assertNotNull(owner.solve())
                val parentLive = solvers.created - solvers.closed
                var cancelled = false
                val ledger = ProbeLedger()

                val gains = owner.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                    1_000_000L, ExecutionControl { cancelled }) {
                    ledger.record(it)
                    if (it.completed > 0) cancelled = true
                }

                assertNull(gains)
                assertEquals(1, ledger.completed)
                assertEquals(LpProbeDecline.CANCELLED, ledger.decline)
                assertEquals(parentLive, solvers.created - solvers.closed)
                assertTrue(ledger.work in 1L..1_000_000L)
                assertEquals(4.5, assertNotNull(owner.resolveBounds()).objective, 1e-7)
            }
            assertEquals(solvers.created, solvers.closed)
        }
    }

    @Test
    fun `scaled child failures decline without constructing an unscaled retry`() {
        val model = assertNotNull(pairCovers(3L, 2L, 4L, rowScale = 1_000_000L).authorityState().ownerWorkingModel())
        var probing = false
        val solvers = CountedBasisSolvers()
        RevisedSimplex(model, basisSolverFactory = { matrix ->
            val backend = solvers.open(matrix)
            val fail = probing
            object : BasisSolver by backend {
                override fun ftran(x: IndexedVector, expectedDensity: Double) {
                    backend.ftran(x, expectedDensity)
                    if (fail) throw BasisArithmeticException("injected private child failure")
                }
            }
        }).use { owner ->
            assertNotNull(owner.solve())
            assertTrue(owner.scalingMetrics.applied)
            val beforeCreated = solvers.created
            val beforeClosed = solvers.closed
            val parentMetrics = owner.lastMetrics
            val parentScaling = owner.scalingMetrics
            probing = true
            val ledger = ProbeLedger()

            val gains = owner.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl.Never, ledger::record)

            assertNull(gains)
            assertEquals(LpProbeDecline.CHILD, ledger.decline)
            assertEquals(beforeCreated + 1, solvers.created)
            assertEquals(beforeClosed + 1, solvers.closed)
            assertTrue(ledger.work in 1L..1_000_000L)
            assertEquals(parentMetrics, owner.lastMetrics)
            assertEquals(parentScaling, owner.scalingMetrics)
        }
        assertEquals(solvers.created, solvers.closed)
    }

    @Test
    fun `child values preserve normalized source units without a common objective constant`() {
        for (sense in listOf(Sense.MINIMIZE, Sense.MAXIMIZE)) {
            for (scale in listOf(1L, 4L)) {
                for (origin in listOf(0L, 7L, -3L)) {
                    for (negative in listOf(false, true)) {
                        val model = shiftedPairCovers(sense, scale, origin, negative, recenter = origin != 0L)
                        RevisedSimplex(model).use { owner ->
                            val point = assertNotNull(owner.solve())
                            var completed = 0

                            val values = owner.directionalValues(LpProbeSource(model, point.basis), intArrayOf(0, 1),
                                longArrayOf(origin, origin), 1_000_000L, ExecutionControl.Never) {
                                completed += it.completed
                            }

                            assertNotNull(values)
                            assertEquals((if (negative) -4.0 else 6.0) / scale, values[0].down, 1e-7)
                            assertEquals((if (negative) -3.0 else 5.0) / scale, values[0].up, 1e-7)
                            assertEquals((if (negative) -4.0 else 7.0) / scale, values[1].down, 1e-7)
                            assertEquals((if (negative) -2.0 else 5.0) / scale, values[1].up, 1e-7)
                            assertEquals(4, completed)
                        }
                    }
                }
            }
        }
    }

    @Test
    fun `cancellation during the parent objective scan retains its work charge`() {
        val model = assertNotNull(pairCovers(3L, 2L, 4L).authorityState().ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            assertNotNull(solver.solve())
            var cancelled = false
            val ledger = ProbeLedger()

            val gains = solver.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl { cancelled }) {
                ledger.record(it)
                if (it.preparationWork > 0L) cancelled = true
            }

            assertNull(gains)
            assertEquals(LpProbeDecline.CANCELLED, ledger.decline)
            assertTrue(ledger.work in 1L..1_000_000L)
            assertEquals(0, ledger.completed)
            assertEquals(4.5, assertNotNull(solver.resolveBounds()).objective, 1e-7)
        }
    }

    @Test
    fun `a retained child state supplies complete probe gains after bound resolution`() {
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
        val auxiliary = builder.addVar(0, 1)
        repeat(3) { builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 1L) }
        val state = builder.build(Sense.MINIMIZE).authorityState()
        LpScopedSolver(state).use { owner ->
            assertTrue(assertNotNull(owner.solveFloat()?.second).optimal)
            assertTrue(owner.push())
            assertTrue(owner.assertBound(auxiliary, false, ExactLpSide(ExactLpNumber.of(1L)), 1L))
            assertTrue(assertNotNull(owner.solveFloat()?.second).optimal)
            val point = assertNotNull(owner.state.ownerWorkingModel())
            val ledger = ProbeLedger()

            val gains = owner.directionalGains(point, intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl.Never, ledger::record)

            assertNotNull(gains, ledger.decline.toString())
            assertEquals(4, ledger.completed)
            assertPairCoverGains(gains)
        }
    }

    @Test
    fun `child probes preserve objective units across sense scale and common constants`() {
        for (sense in listOf(Sense.MINIMIZE, Sense.MAXIMIZE)) {
            for (scale in listOf(1L, 4L)) {
                for (origin in listOf(0L, 7L, -3L)) {
                    val model = shiftedPairCovers(sense, scale, origin)
                    RevisedSimplex(model).use { solver ->
                        assertNotNull(solver.solve())
                        val ledger = ProbeLedger()

                        val gains = assertNotNull(solver.directionalGains(
                            model, intArrayOf(0, 1), longArrayOf(origin, origin),
                            1_000_000L, ExecutionControl.Never, ledger::record))

                        assertPairCoverGains(gains, scale)
                        assertEquals(4, ledger.completed)
                        assertTrue(ledger.work in 1L..1_000_000L)
                    }
                }
            }
        }
    }

    @Test
    fun `cancelled comparisons with a completed child withhold all gains`() {
        for (valueMode in listOf(false, true)) {
            val state = pairCovers(3L, 2L, 4L).authorityState()
            val model = assertNotNull(state.ownerWorkingModel())
            RevisedSimplex(model).use { parent ->
                val optimum = assertNotNull(parent.solve())
                var children = 0
                val ledger = ProbeLedger()
                val token = ExecutionControl { children == 2 }
                val probes = LpDirectionalProbes(state, optimum.basis, 4.5) { child, grant, _, view ->
                    children++
                    RevisedSimplex(child, cancellation = token, workLimit = grant, initialScaling = view)
                }

                val gains = if (valueMode) {
                    probes.runValues(intArrayOf(0, 1), longArrayOf(0, 0), 1_000_000L, token, ledger::record)
                } else probes.run(intArrayOf(0, 1), longArrayOf(0, 0), 1_000_000L, token, ledger::record)

                assertNull(gains)
                assertEquals(1, ledger.completed)
                assertTrue(ledger.work in 1L..1_000_000L)
                assertEquals(4.5, assertNotNull(parent.resolveBounds()).objective, 1e-7)
            }
        }
    }

    @Test
    fun `child probes leave the parent state optimum basis and metrics unchanged`() {
        for (rowScale in listOf(1L, 1_000_000L)) {
            for (valueMode in listOf(false, true)) {
                val cover = pairCovers(3L, 2L, 4L, rowScale = rowScale)
                val trail = LpBoundTrail(assertNotNull(cover.authoritativeModel()))
                val state = trail.state
                val model = assertNotNull(state.ownerWorkingModel())
                RevisedSimplex(model).use { solver ->
                    val before = assertNotNull(solver.solve())
                    val basic = before.basis.basicVars.copyOf()
                    val statuses = before.basis.status.copyOf()
                    val metrics = solver.lastMetrics

                    assertNotNull(solver.probeDirections(valueMode, LpProbeSource(model, before.basis),
                        intArrayOf(0, 1), longArrayOf(0, 0), 1_000_000L, ExecutionControl.Never) {})

                    assertTrue(trail.state === state)
                    assertContentEquals(basic, assertNotNull(solver.retainedBasis()).basicVars)
                    assertContentEquals(statuses, assertNotNull(solver.retainedBasis()).status)
                    assertContentEquals(basic, before.basis.basicVars)
                    assertContentEquals(statuses, before.basis.status)
                    assertEquals(metrics, solver.lastMetrics)
                    assertEquals(4.5, assertNotNull(solver.resolveBounds()).objective, 1e-7)
                }
            }
        }
    }

    @Test
    fun `a malformed child value basis retains its validation work without solving children`() {
        val model = assertNotNull(pairCovers(3L, 2L, 4L).authorityState().ownerWorkingModel())
        RevisedSimplex(model).use { owner ->
            val point = assertNotNull(owner.solve())
            val metrics = owner.lastMetrics
            val headings = point.basis.basicVars.copyOf()
            headings[1] = headings[0]
            val source = LpProbeSource(model, Basis(headings, point.basis.status))
            val ledger = ProbeLedger()

            val values = owner.directionalValues(source, intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl.Never, ledger::record)

            assertNull(values)
            assertEquals(LpProbeDecline.SPLIT, ledger.decline)
            assertTrue(ledger.work in 1L..1_000_000L)
            assertEquals(0, ledger.completed)
            assertEquals(metrics, owner.lastMetrics)
        }
    }

    @Test
    fun `cancelled child queries retire scratch factors and preserve the parent`() {
        for (valueMode in listOf(false, true)) {
            val model = assertNotNull(pairCovers(3L, 2L, 4L).authorityState().ownerWorkingModel())
            val solvers = CountedBasisSolvers()
            var probing = false
            var cancelled = false
            RevisedSimplex(model, basisSolverFactory = { matrix ->
                if (probing) cancelled = true
                solvers.open(matrix)
            }).use { solver ->
                val point = assertNotNull(solver.solve())
                val beforeCreated = solvers.created
                val beforeLive = solvers.created - solvers.closed
                probing = true
                var work = 0L

                val token = ExecutionControl { cancelled }
                val gains = solver.probeDirections(valueMode, LpProbeSource(model, point.basis),
                    intArrayOf(0, 1), longArrayOf(0, 0), 1_000_000L, token) { work += it.work }

                assertNull(gains)
                assertTrue(solvers.created > beforeCreated)
                assertEquals(beforeLive, solvers.created - solvers.closed)
                assertTrue(work > 0L)
                assertEquals(4.5, assertNotNull(solver.resolveBounds()).objective, 1e-7)
            }
            assertEquals(solvers.created, solvers.closed)
        }
    }

    @Test
    fun `stopped child probes keep spent work and do not publish partial gains`() {
        for (valueMode in listOf(false, true)) {
            val model = assertNotNull(pairCovers(3L, 2L, 4L).authorityState().ownerWorkingModel())
            RevisedSimplex(model).use { solver ->
                val point = assertNotNull(solver.solve())
                val ledger = ProbeLedger()

                val gains = solver.probeDirections(valueMode, LpProbeSource(model, point.basis),
                    intArrayOf(0, 1), longArrayOf(0, 0), 100L, ExecutionControl.Never, ledger::record)

                assertNull(gains)
                assertTrue(ledger.work in 1L..100L)
                assertEquals(0, ledger.completed)
                assertEquals(LpProbeDecline.ALLOWANCE, ledger.decline)
                assertEquals(4.5, assertNotNull(solver.resolveBounds()).objective, 1e-7)
            }
        }
    }

    // pairCovers(3, 2, 4) with every column moved by `origin` and an objective of the given sense and scale.
    // `negative` turns the signs of the costs and the direction of the rows around.
    private fun shiftedPairCovers(
        sense: Sense,
        scale: Long,
        origin: Long,
        negative: Boolean = false,
        recenter: Boolean = false,
    ): LpModel {
        val builder = LpBuilder()
        val sign = (if (sense == Sense.MAXIMIZE) -1L else 1L) * (if (negative) -1L else 1L)
        repeat(3) { builder.addVar(origin, origin + 1L, cost = longArrayOf(3L, 2L, 4L)[it] * sign) }
        repeat(3) {
            builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1),
                if (negative) Relation.LE else Relation.GE, 2L * origin + 1L)
        }
        val trail = LpBoundTrail(assertNotNull(builder.build(sense).authoritativeModel()))
        if (recenter) assertTrue(trail.recenter(List(3) { ExactLpNumber.of(origin) }))
        val objective = trail.state.model.objective
        assertTrue(trail.replaceObjective(ExactLpObjective(List(objective.size) { objective.cost(it) },
            scale = ExactLpNumber.of(scale), externalConstant = ExactLpNumber.of(1L shl 60))))
        return assertNotNull(trail.state.ownerWorkingModel())
    }
}

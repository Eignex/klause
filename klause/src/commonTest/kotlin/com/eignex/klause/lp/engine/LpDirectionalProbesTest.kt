package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisRepair
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import kotlin.math.ulp
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpDirectionalProbesTest {
    @Test
    fun `retained pivot prices match completed private children`() {
        val builder = LpBuilder()
        val split = builder.addVar(0, 1)
        val lowerMove = builder.addVar(0, 1, cost = 1)
        val upperMove = builder.addVar(0, 1, cost = 3)
        builder.addRow(intArrayOf(split, lowerMove, upperMove), longArrayOf(2, 2, -2), Relation.EQ, 1)
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            val parent = assertNotNull(solver.solve())
            assertEquals(0.5, parent.primal[split], 1e-8)
            val privateGains = assertNotNull(solver.directionalGains(model, intArrayOf(split), longArrayOf(0),
                100_000, ExecutionControl.Never) {}).single()
            var paid = 0L

            val retained = assertNotNull(solver.retainedDirectionalGains(model, intArrayOf(split), longArrayOf(0),
                100_000, ExecutionControl.Never) { paid += it.work }).single()

            assertEquals(privateGains.down, retained.down, 1e-8)
            assertEquals(privateGains.up, retained.up, 1e-8)
            assertTrue(paid in 1L..100_000L)
            assertEquals(parent.objective, assertNotNull(solver.resolveBounds()).objective, 1e-8)
        }
    }

    @Test
    fun `retained pricing declines when the cheapest move violates another bound`() {
        val builder = LpBuilder()
        val split = builder.addVar(0, 1)
        val lowerMove = builder.addVar(0, 1, cost = 1)
        val upperMove = builder.addVar(0, 1, cost = 3)
        builder.addRow(intArrayOf(split, lowerMove, upperMove), longArrayOf(2, 2, -2), Relation.EQ, 1)
        builder.addRow(intArrayOf(lowerMove), longArrayOf(4), Relation.LE, 1)
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            assertEquals(0.5, assertNotNull(solver.solve()).primal[split], 1e-8)
            var receipt: LpProbeMetrics? = null

            assertNull(solver.retainedDirectionalGains(model, intArrayOf(split), longArrayOf(0),
                100_000, ExecutionControl.Never) { receipt = it })
            assertEquals(LpRetainedProbeOutcome.BASIC_INTERVAL, receipt?.retainedProbe)
            assertEquals(true, receipt?.retainedDown)
        }
    }

    @Test
    fun `retained pricing tries another equally priced move when the first violates a bound`() {
        val builder = LpBuilder()
        val split = builder.addVar(0, 1)
        val restrictedMove = builder.addVar(0, 1, cost = 1)
        val feasibleMove = builder.addVar(0, 1, cost = 1)
        val upperMove = builder.addVar(0, 1, cost = 3)
        builder.addRow(intArrayOf(split, restrictedMove, feasibleMove, upperMove),
            longArrayOf(2, 2, 2, -2), Relation.EQ, 1)
        builder.addRow(intArrayOf(restrictedMove), longArrayOf(4), Relation.LE, 1)
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            assertEquals(0.5, assertNotNull(solver.solve()).primal[split], 1e-8)

            val retained = assertNotNull(solver.retainedDirectionalGains(model, intArrayOf(split), longArrayOf(0),
                100_000, ExecutionControl.Never) {}).single()

            assertEquals(0.5, retained.down, 1e-8)
            assertEquals(1.5, retained.up, 1e-8)
        }
    }

    @Test
    fun `retained pricing preserves work when an entering bound rules out a tied move`() {
        val builder = LpBuilder()
        val split = builder.addVar(0, 2)
        val shortMove = builder.addVar(0, 1, cost = 1)
        val lowerMove = builder.addVar(0, 3, cost = 1)
        val upperMove = builder.addVar(0, 3, cost = 3)
        builder.addRow(intArrayOf(split, shortMove, lowerMove, upperMove),
            longArrayOf(4, 1, 1, -1), Relation.EQ, 6)
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            assertEquals(1.5, assertNotNull(solver.solve()).primal[split], 1e-8)
            var receipt: LpProbeMetrics? = null

            val result = solver.retainedDirectionalGains(model, intArrayOf(split), longArrayOf(1),
                150, ExecutionControl.Never) { receipt = it }
            val retained = assertNotNull(result, receipt.toString()).single()

            assertEquals(2.0, retained.down, 1e-8)
            assertEquals(6.0, retained.up, 1e-8)
        }
    }

    @Test
    fun `a gain pair should accept only the requested negative roundoff`() {
        val builder = LpBuilder()
        builder.addVar(0, 1)
        val priced = builder.addVar(0, 2, cost = 1L)
        builder.addRow(intArrayOf(priced), longArrayOf(1L), Relation.GE, 1L)
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val model = assertNotNull(state.ownerWorkingModel())
        val ulp = 1.0.ulp

        RevisedSimplex(model).use { parent ->
            val basis = assertNotNull(parent.solve()).basis
            for ((deficit, allowance) in listOf(2 to 2, 2 to 0, 3 to 2)) {
                val probes = LpDirectionalProbes(state, basis, 1.0 + deficit * ulp) { child, work, _, view ->
                    RevisedSimplex(child, workLimit = work, initialScaling = view)
                }

                val result = probes.run(intArrayOf(0), longArrayOf(0), 100_000L, ExecutionControl.Never, allowance) {}

                val expected = if (deficit <= allowance) listOf(LpDirectionalGain(2 * ulp, 2 * ulp)) else null
                assertEquals(expected, result)
            }
        }
    }

    @Test
    fun `cancellation after a seeded child withholds advice and retains work`() {
        val n = 12
        val diagonal = n / 2 + 2L
        val rhs = diagonal + n - 1L
        val builder = LpBuilder()
        repeat(n) { builder.addVar(0, 1, cost = 2L * rhs) }
        repeat(n) { row ->
            builder.addRow(IntArray(n) { it }, LongArray(n) {
                2L * if (it == row) diagonal else 1L
            }, Relation.GE, rhs)
        }
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        RevisedSimplex(model).use { parent ->
            val point = assertNotNull(parent.solve())
            val before = parent.lastMetrics
            var cancelled = false
            var charged = 0L
            var completed = 0
            var decline: LpProbeDecline? = null

            val gains = parent.directionalGains(model, intArrayOf(0), longArrayOf(0), 1_000_000L,
                ExecutionControl { cancelled }) {
                charged += it.work
                completed += it.completed
                decline = it.decline
                if (it.numerical?.parentValues == true) cancelled = true
            }

            assertNull(gains)
            assertEquals(1, completed)
            assertEquals(LpProbeDecline.CANCELLED, decline)
            assertTrue(charged in 1L..1_000_000L)
            assertEquals(before, parent.lastMetrics)
            assertEquals(point.objective, assertNotNull(parent.resolveBounds()).objective, 1e-7)
        }
    }

    @Test
    fun `strict private probes decline repair with the failed work retained`() {
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
        repeat(3) { builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 1L) }
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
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
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
        repeat(3) { builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 1L) }
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        RevisedSimplex(model).use { parent ->
            assertNotNull(parent.solve())
            val metrics = parent.lastMetrics
            var cancelled = false
            var work = 0L
            var completed = 0
            var copies = 0
            var decline: LpProbeDecline? = null

            assertNull(parent.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                10_000L, ExecutionControl { cancelled }) {
                work += it.work
                completed += it.completed
                if (it.numerical?.factorCopy == true) copies++
                decline = it.decline
                if (completed == 1) cancelled = true
            })

            assertEquals(1, completed)
            assertEquals(1, copies)
            assertEquals(LpProbeDecline.CANCELLED, decline)
            assertTrue(work in 1L..10_000L)
            assertEquals(metrics, parent.lastMetrics)
            assertEquals(4.5, assertNotNull(parent.resolveBounds()).objective, 1e-7)
        }
    }

    @Test
    fun `pooled child values match independent queries with less work`() {
        for (rowScale in listOf(1L, 1_000_000L)) {
            for (columns in listOf(intArrayOf(0, 1), intArrayOf(1, 0))) {
                val builder = LpBuilder()
                repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
                repeat(3) {
                    builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(rowScale, rowScale), Relation.GE, rowScale)
                }
                val model =
                    assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
                        .ownerWorkingModel())
                RevisedSimplex(model).use { owner ->
                    val point = assertNotNull(owner.solve())
                    assertEquals(rowScale != 1L, owner.scalingMetrics.applied)
                    val source = LpProbeSource(model, point.basis)
                    var independentWork = 0L
                    val independent = columns.map { column ->
                        assertNotNull(owner.directionalValues(source, intArrayOf(column), longArrayOf(0),
                            1_000_000L, ExecutionControl.Never) { independentWork += it.work }).single()
                    }
                    var pooledWork = 0L
                    val preflights = ArrayList<LpProbePreflight>()
                    val numerical = ArrayList<LpProbeNumerical>()
                    var decline: LpProbeDecline? = null

                    val result = owner.directionalValues(source, columns, longArrayOf(0, 0),
                        independentWork - 1L, ExecutionControl.Never) {
                        pooledWork += it.work
                        it.preflight?.let(preflights::add)
                        it.numerical?.let(numerical::add)
                        decline = it.decline
                    }
                    val pooled = assertNotNull(result,
                        "scale=$rowScale columns=${columns.toList()} independent=$independentWork work=$pooledWork " +
                            "decline=$decline preflights=$preflights")

                    assertEquals(independent.size, pooled.size)
                    for (index in pooled.indices) {
                        assertEquals(independent[index].down, pooled[index].down, 1e-7)
                        assertEquals(independent[index].up, pooled[index].up, 1e-7)
                    }
                    assertTrue(pooledWork in 1L until independentWork)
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
            val builder = LpBuilder()
            repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
            repeat(3) {
                builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(rowScale, rowScale), Relation.GE, rowScale)
            }
            val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
                .ownerWorkingModel())
            var created = 0
            var closed = 0
            RevisedSimplex(model, basisSolverFactory = { matrix ->
                created++
                val backend = KotlinBasisSolver(matrix)
                object : BasisSolver by backend {
                    private var retired = false
                    override fun close() {
                        if (!retired) {
                            retired = true
                            closed++
                        }
                        backend.close()
                    }
                }
            }).use { owner ->
                assertNotNull(owner.solve())
                val parentLive = created - closed
                var cancelled = false
                var completed = 0
                var work = 0L
                var decline: LpProbeDecline? = null

                val gains = owner.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                    1_000_000L, ExecutionControl { cancelled }) {
                    work += it.work
                    completed += it.completed
                    decline = it.decline
                    if (it.completed > 0) cancelled = true
                }

                assertNull(gains)
                assertEquals(1, completed)
                assertEquals(LpProbeDecline.CANCELLED, decline)
                assertEquals(parentLive, created - closed)
                assertTrue(work in 1L..1_000_000L)
                assertEquals(4.5, assertNotNull(owner.resolveBounds()).objective, 1e-7)
            }
            assertEquals(created, closed)
        }
    }

    @Test
    fun `scaled child failures decline without constructing an unscaled retry`() {
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
        repeat(3) {
            builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1_000_000, 1_000_000), Relation.GE, 1_000_000L)
        }
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        var probing = false
        var created = 0
        var closed = 0
        RevisedSimplex(model, basisSolverFactory = { matrix ->
            created++
            val backend = KotlinBasisSolver(matrix)
            val fail = probing
            object : BasisSolver by backend {
                private var retired = false
                override fun ftran(x: IndexedVector, expectedDensity: Double) {
                    backend.ftran(x, expectedDensity)
                    if (fail) throw BasisArithmeticException("injected private child failure")
                }
                override fun close() {
                    if (!retired) {
                        retired = true
                        closed++
                    }
                    backend.close()
                }
            }
        }).use { owner ->
            assertNotNull(owner.solve())
            assertTrue(owner.scalingMetrics.applied)
            val beforeCreated = created
            val beforeClosed = closed
            val parentMetrics = owner.lastMetrics
            val parentScaling = owner.scalingMetrics
            probing = true
            var work = 0L
            var decline: LpProbeDecline? = null

            val gains = owner.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl.Never) {
                work += it.work
                decline = it.decline
            }

            assertNull(gains)
            assertEquals(LpProbeDecline.CHILD, decline)
            assertEquals(beforeCreated + 1, created)
            assertEquals(beforeClosed + 1, closed)
            assertTrue(work in 1L..1_000_000L)
            assertEquals(parentMetrics, owner.lastMetrics)
            assertEquals(parentScaling, owner.scalingMetrics)
        }
        assertEquals(created, closed)
    }

    @Test
    fun `child values preserve normalized source units without a common objective constant`() {
        for (sense in listOf(Sense.MINIMIZE, Sense.MAXIMIZE)) {
            for (scale in listOf(1L, 4L)) {
                for (origin in listOf(0L, 7L, -3L)) {
                    for (negative in listOf(false, true)) {
                        val builder = LpBuilder()
                        val sign = (if (sense == Sense.MAXIMIZE) -1L else 1L) * (if (negative) -1L else 1L)
                        repeat(3) { builder.addVar(origin, origin + 1L, cost = longArrayOf(3L, 2L, 4L)[it] * sign) }
                        repeat(3) {
                            builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1),
                                if (negative) Relation.LE else Relation.GE, 2L * origin + 1L)
                        }
                        val trail = LpBoundTrail(assertNotNull(builder.build(sense).authoritativeModel()))
                        val objective = trail.state.model.objective
                        assertTrue(trail.replaceObjective(ExactLpObjective(List(objective.size) { objective.cost(it) },
                            scale = ExactLpNumber.of(scale), externalConstant = ExactLpNumber.of(1L shl 60))))
                        val model = assertNotNull(trail.state.ownerWorkingModel())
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
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
        repeat(3) { builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 1L) }
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            assertNotNull(solver.solve())
            var cancelled = false
            var work = 0L
            var completed = 0
            var decline: LpProbeDecline? = null

            val gains = solver.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl { cancelled }) {
                work += it.work
                completed += it.completed
                decline = it.decline
                if (it.preparationWork > 0L) cancelled = true
            }

            assertNull(gains)
            assertEquals(LpProbeDecline.CANCELLED, decline)
            assertTrue(work in 1L..1_000_000L)
            assertEquals(0, completed)
            assertEquals(4.5, assertNotNull(solver.resolveBounds()).objective, 1e-7)
        }
    }

    @Test
    fun `a retained child state supplies complete probe gains after bound resolution`() {
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
        val auxiliary = builder.addVar(0, 1)
        repeat(3) { builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 1L) }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        LpScopedSolver(state).use { owner ->
            assertTrue(assertNotNull(owner.solveFloat()?.second).optimal)
            assertTrue(owner.push())
            assertTrue(owner.assertBound(auxiliary, false, ExactLpSide(ExactLpNumber.of(1L)), 1L))
            assertTrue(assertNotNull(owner.solveFloat()?.second).optimal)
            val point = assertNotNull(owner.state.ownerWorkingModel())
            var decline: LpProbeDecline? = null
            var completed = 0
            val pairs = mutableListOf<Pair<Int, LpDirectionalGain>>()

            val gains = owner.directionalGains(point, intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl.Never) {
                decline = it.decline
                completed += it.completed
                it.gainSample?.let { sample -> pairs += sample.candidate to sample.gain }
            }

            assertNotNull(gains, decline.toString())
            assertEquals(4, completed)
            assertEquals(gains.mapIndexed { index, gain -> index to gain }, pairs)
            assertEquals(1.5, gains[0].down, 1e-7)
            assertEquals(0.5, gains[0].up, 1e-7)
            assertEquals(2.5, gains[1].down, 1e-7)
            assertEquals(0.5, gains[1].up, 1e-7)
        }
    }

    @Test
    fun `numerical probes should finish the nearer side before a farther infeasible side`() {
        val model = nearSideModel()
        RevisedSimplex(model).use { solver ->
            assertTrue(assertNotNull(solver.solve()).optimal)
            var completed = 0

            val gains = solver.directionalGains(model, intArrayOf(0), longArrayOf(0L),
                100_000L, ExecutionControl.Never) { completed += it.completed }

            assertNull(gains)
            assertEquals(1, completed)
        }
    }

    @Test
    fun `a requested sibling can report its gain when the other sibling is infeasible`() {
        val model = nearSideModel()
        RevisedSimplex(model).use { solver ->
            assertTrue(assertNotNull(solver.solve()).optimal)
            val before = solver.lastMetrics
            var completed = 0
            var charged = 0L

            val gain = solver.directionalGain(model, LpProbeBranch(0, 0L, upper = false),
                100_000L, ExecutionControl.Never) {
                completed += it.completed
                charged += it.work
            }

            assertEquals(0.25, assertNotNull(gain), 1e-7)
            assertEquals(1, completed)
            assertTrue(charged in 1L..100_000L)
            assertEquals(before, solver.lastMetrics)
        }
    }

    @Test
    fun `a stopped sibling can report a checked gain in source units`() {
        val n = 8
        val rhs = 13L
        val builder = LpBuilder()
        repeat(n) { builder.addVar(0, 1, cost = 2L * rhs) }
        repeat(n) { row ->
            builder.addRow(IntArray(n) { it }, LongArray(n) { if (it == row) 12L else 2L }, Relation.GE, rhs)
        }
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val objective = trail.state.model.objective
        assertTrue(trail.replaceObjective(ExactLpObjective(List(objective.size) { objective.cost(it) },
            scale = ExactLpNumber.of(4L), externalConstant = ExactLpNumber.of(1L shl 60))))
        val model = assertNotNull(trail.state.ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            assertTrue(assertNotNull(solver.solve()).optimal)
            val before = solver.lastMetrics
            val receipts = ArrayList<LpProbeMetrics>()
            val allowance = 5_500L

            val gain = solver.directionalGain(model, LpProbeBranch(0, 0L, upper = true),
                allowance, ExecutionControl.Never, receipts::add)

            assertEquals(16.25, assertNotNull(gain), 1e-7)
            val checkpoint = receipts.single { it.checkpointGain }
            assertEquals(LpFloatTermination.WORK, checkpoint.numerical?.termination)
            assertNull(checkpoint.fixedPointCheckpoint)
            assertTrue(checkpoint.checkpointWork in 1L..checkpoint.preparationWork)
            assertTrue(receipts.sumOf { it.work } in 1L..allowance)
            assertEquals(before, solver.lastMetrics)
        }
    }

    @Test
    fun `a stopped mixed sibling uses its exact integral data for a checked gain`() {
        val n = 8
        val builder = LpBuilder()
        repeat(n - 1) { builder.addVar(0, 1, cost = 26L) }
        builder.addRealVar(0.0, 1.0, cost = 26.0)
        repeat(n) { row ->
            builder.addRow(IntArray(n) { it }, LongArray(n) { if (it == row) 12L else 2L }, Relation.GE, 13L)
        }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val model = assertNotNull(state.ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            assertTrue(assertNotNull(solver.solve()).optimal)
            val receipts = ArrayList<LpProbeMetrics>()
            val allowance = 5_500L

            val gain = solver.directionalGain(model, LpProbeBranch(0, 0L, upper = true),
                allowance, ExecutionControl.Never, receipts::add)

            assertEquals(65.0, assertNotNull(gain), 1e-4)
            val checkpoint = receipts.single { it.checkpointGain }
            assertEquals(LpFloatTermination.WORK, checkpoint.numerical?.termination)
            assertNull(checkpoint.rationalCheckpoint)
            assertTrue(receipts.sumOf { it.work } in 1L..allowance)
        }
    }

    private fun nearSideModel(): LpModel {
        val builder = LpBuilder()
        val column = builder.addVar(0, 2, cost = 1L)
        builder.addRow(intArrayOf(column), longArrayOf(4L), Relation.GE, 3L)
        return assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
    }

    @Test
    fun `probing the up side first should preserve both directional gain labels`() {
        val builder = LpBuilder()
        val x = builder.addVar(0, 2)
        val deviation = builder.addVar(0, 8, cost = 1L)
        builder.addRow(intArrayOf(x, deviation), longArrayOf(4L, 1L), Relation.GE, 3L)
        builder.addRow(intArrayOf(x, deviation), longArrayOf(-4L, 1L), Relation.GE, -3L)
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            assertTrue(assertNotNull(solver.solve()).optimal)

            val gains = assertNotNull(solver.directionalGains(model, intArrayOf(x), longArrayOf(0L),
                100_000L, ExecutionControl.Never) {}).single()

            assertEquals(3.0, gains.down, 1e-7)
            assertEquals(1.0, gains.up, 1e-7)
        }
    }

    @Test
    fun `child probes preserve objective units across sense scale and common constants`() {
        for (sense in listOf(Sense.MINIMIZE, Sense.MAXIMIZE)) {
            for (scale in listOf(1L, 4L)) {
                for (origin in listOf(0L, 7L, -3L)) {
                    val builder = LpBuilder()
                    val sign = if (sense == Sense.MAXIMIZE) -1L else 1L
                    repeat(3) { builder.addVar(origin, origin + 1L, cost = longArrayOf(3L, 2L, 4L)[it] * sign) }
                    repeat(3) {
                        builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 2L * origin + 1L)
                    }
                    val trail = LpBoundTrail(assertNotNull(builder.build(sense).authoritativeModel()))
                    val objective = trail.state.model.objective
                    assertTrue(trail.replaceObjective(ExactLpObjective(List(objective.size) { objective.cost(it) },
                        scale = ExactLpNumber.of(scale), externalConstant = ExactLpNumber.of(1L shl 60))))
                    val model = assertNotNull(trail.state.ownerWorkingModel())
                    RevisedSimplex(model).use { solver ->
                        assertNotNull(solver.solve())
                        var work = 0L
                        var completed = 0

                        val gains = assertNotNull(solver.directionalGains(
                            model, intArrayOf(0, 1), longArrayOf(origin, origin),
                            1_000_000L, ExecutionControl.Never) {
                            work += it.work
                            completed += it.completed
                        })

                        assertEquals(1.5 / scale, gains[0].down, 1e-7)
                        assertEquals(0.5 / scale, gains[0].up, 1e-7)
                        assertEquals(2.5 / scale, gains[1].down, 1e-7)
                        assertEquals(0.5 / scale, gains[1].up, 1e-7)
                        assertEquals(4, completed)
                        assertTrue(work in 1L..1_000_000L)
                    }
                }
            }
        }
    }

    @Test
    fun `cancelled comparisons with a completed child withhold all gains`() {
        for (valueMode in listOf(false, true)) {
            val builder = LpBuilder()
            repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
            repeat(3) { builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 1L) }
            val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            val model = assertNotNull(state.ownerWorkingModel())
            RevisedSimplex(model).use { parent ->
                val optimum = assertNotNull(parent.solve())
                var children = 0
                var work = 0L
                var completed = 0
                val token = ExecutionControl { children == 2 }
                val probes = LpDirectionalProbes(state, optimum.basis, 4.5) { child, grant, _, view ->
                    children++
                    RevisedSimplex(child, cancellation = token, workLimit = grant, initialScaling = view)
                }

                val observe: (LpProbeMetrics) -> Unit = {
                    work += it.work
                    completed += it.completed
                }
                val gains = if (valueMode) {
                    probes.runValues(intArrayOf(0, 1), longArrayOf(0, 0), 1_000_000L, token, observe)
                } else probes.run(intArrayOf(0, 1), longArrayOf(0, 0), 1_000_000L, token, observe = observe)

                assertNull(gains)
                assertEquals(1, completed)
                assertTrue(work in 1L..1_000_000L)
                assertEquals(4.5, assertNotNull(parent.resolveBounds()).objective, 1e-7)
            }
        }
    }

    @Test
    fun `child probes leave the parent state optimum basis and metrics unchanged`() {
        for (rowScale in listOf(1L, 1_000_000L)) {
            for (valueMode in listOf(false, true)) {
                val builder = LpBuilder()
                repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
                repeat(3) {
                    builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(rowScale, rowScale), Relation.GE, rowScale)
                }
                val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
                val state = trail.state
                val model = assertNotNull(state.ownerWorkingModel())
                RevisedSimplex(model).use { solver ->
                    val before = assertNotNull(solver.solve())
                    val basic = before.basis.basicVars.copyOf()
                    val statuses = before.basis.status.copyOf()
                    val metrics = solver.lastMetrics

                    val result = if (valueMode) {
                        solver.directionalValues(LpProbeSource(model, before.basis), intArrayOf(0, 1),
                            longArrayOf(0, 0), 1_000_000L, ExecutionControl.Never) {}
                    } else {
                        solver.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                            1_000_000L, ExecutionControl.Never) {}
                    }
                    assertNotNull(result)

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
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
        repeat(3) { builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 1L) }
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        RevisedSimplex(model).use { owner ->
            val point = assertNotNull(owner.solve())
            val metrics = owner.lastMetrics
            val headings = point.basis.basicVars.copyOf()
            headings[1] = headings[0]
            val source = LpProbeSource(model, Basis(headings, point.basis.status))
            var work = 0L
            var completed = 0
            var decline: LpProbeDecline? = null

            val values = owner.directionalValues(source, intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl.Never) {
                work += it.work
                completed += it.completed
                decline = it.decline
            }

            assertNull(values)
            assertEquals(LpProbeDecline.SPLIT, decline)
            assertTrue(work in 1L..1_000_000L)
            assertEquals(0, completed)
            assertEquals(metrics, owner.lastMetrics)
        }
    }

    @Test
    fun `cancelled child queries retire scratch factors and preserve the parent`() {
        for (valueMode in listOf(false, true)) {
            val builder = LpBuilder()
            repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
            repeat(3) { builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 1L) }
            val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
                .ownerWorkingModel())
            var created = 0
            var closed = 0
            var probing = false
            var cancelled = false
            RevisedSimplex(model, basisSolverFactory = { matrix ->
                created++
                if (probing) cancelled = true
                val backend = KotlinBasisSolver(matrix)
                object : BasisSolver by backend {
                    private var retired = false
                    override fun close() {
                        if (!retired) {
                            retired = true
                            closed++
                        }
                        backend.close()
                    }
                }
            }).use { solver ->
                val point = assertNotNull(solver.solve())
                val beforeCreated = created
                val beforeLive = created - closed
                probing = true
                var work = 0L

                val token = ExecutionControl { cancelled }
                val observe: (LpProbeMetrics) -> Unit = { work += it.work }
                val gains = if (valueMode) {
                    solver.directionalValues(LpProbeSource(model, point.basis), intArrayOf(0, 1), longArrayOf(0, 0),
                        1_000_000L, token, observe)
                } else {
                    solver.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                        1_000_000L, token, observe = observe)
                }

                assertNull(gains)
                assertTrue(created > beforeCreated)
                assertEquals(beforeLive, created - closed)
                assertTrue(work > 0L)
                assertEquals(4.5, assertNotNull(solver.resolveBounds()).objective, 1e-7)
            }
            assertEquals(created, closed)
        }
    }

    @Test
    fun `stopped child probes keep spent work and do not publish partial gains`() {
        for (valueMode in listOf(false, true)) {
            val builder = LpBuilder()
            repeat(3) { builder.addVar(0, 1, cost = longArrayOf(3L, 2L, 4L)[it]) }
            repeat(3) { builder.addRow(intArrayOf(it, (it + 1) % 3), longArrayOf(1, 1), Relation.GE, 1L) }
            val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
                .ownerWorkingModel())
            RevisedSimplex(model).use { solver ->
                val point = assertNotNull(solver.solve())
                var work = 0L
                var completed = 0
                var decline: LpProbeDecline? = null

                val observe: (LpProbeMetrics) -> Unit = {
                    work += it.work
                    completed += it.completed
                    decline = it.decline
                }
                val gains = if (valueMode) {
                    solver.directionalValues(LpProbeSource(model, point.basis), intArrayOf(0, 1), longArrayOf(0, 0),
                        100L, ExecutionControl.Never, observe)
                } else solver.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                    100L, ExecutionControl.Never, observe = observe)

                assertNull(gains)
                assertTrue(work in 1L..100L)
                assertEquals(0, completed)
                assertEquals(LpProbeDecline.ALLOWANCE, decline)
                assertEquals(4.5, assertNotNull(solver.resolveBounds()).objective, 1e-7)
            }
        }
    }
}

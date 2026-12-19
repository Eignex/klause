package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.cut.AllDifferentSeparator
import com.eignex.klause.lp.cut.CutContext
import com.eignex.klause.lp.cut.SourceCut
import com.eignex.klause.lp.cut.orNull
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutExpression
import com.eignex.klause.lp.engine.CutInputRow
import com.eignex.klause.lp.engine.CutPremise
import com.eignex.klause.lp.engine.CutProofFact
import com.eignex.klause.lp.engine.CutProvenance
import com.eignex.klause.lp.engine.CutSource
import com.eignex.klause.lp.engine.CutSourceKind
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.TableauCutProvenance
import com.eignex.klause.lp.engine.TableauCutRequest
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.integerCertify
import com.eignex.klause.lp.relaxation.LpExplanation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class CpLpAdapterTest {
    @Test
    fun `a persistent base with stable rows admits fixed layout queries`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        ))
        LpEngine(problem, LinearObjective(),
            LpParams(lpPlan = LpPlan(bounding = true)), SolveStatsSink(backend = "fixed-layout")).use { engine ->
            val session = PropagationSession(problem)
            assertNotNull(engine.nodeRelaxation(assertNotNull(engine.lpRelaxer), session))

            assertTrue(engine.cpAdapter.hasFixedNodeLayout(session))
        }
    }

    @Test
    fun `a retired row prevents fixed node layout admission`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        ))
        LpEngine(problem, LinearObjective(),
            LpParams(lpPlan = LpPlan(bounding = true)), SolveStatsSink(backend = "source-work")).use { engine ->
            val session = PropagationSession(problem)
            assertNotNull(engine.cpAdapter.relaxation(assertNotNull(engine.lpRelaxer), session))
            assertTrue(engine.cpAdapter.hasFixedNodeLayout(session))
            val propagator = engine.propagator
            assertTrue(propagator.atLevel(1))
            val row = LpScopedRow(
                assertNotNull(propagator.state).rows.lastId + 1L,
                listOf(0 to ExactLpNumber.of(1L)),
                ExactLpNumber.of(7L),
                ExactLpColumn(ExactLpBounds()),
            )
            assertTrue(propagator.append(row, scoped = true))

            assertTrue(propagator.atLevel(0))

            assertFalse(engine.cpAdapter.hasFixedNodeLayout(session))
        }
    }

    @Test
    fun `cut source refresh should debit pending and containing work`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyList())
        LpEngine(problem, LinearObjective(intCoefficients = longArrayOf(1)),
            LpParams(lpPlan = LpPlan(bounding = true)), SolveStatsSink(backend = "source-work")).use { engine ->
            val session = PropagationSession(problem)
            val base = assertNotNull(engine.nodeRelaxation(assertNotNull(engine.lpRelaxer), session))
            val beforeTotal = engine.totalSolveWork()
            val beforePending = engine.pendingNodeSolveWork()

            assertNotNull(engine.cpAdapter.cutRelaxation(base, session))
            val charged = engine.totalSolveWork() - beforeTotal

            assertTrue(charged > 0L)
            assertEquals(charged, engine.pendingNodeSolveWork() - beforePending)
        }
    }

    @Test
    fun `LP pass should catch up skipped CP scopes and restore ancestor bounds`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 9)), emptyArray())
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "deferred-scopes"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            val relaxer = assertNotNull(engine.lpRelaxer)
            assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            shared.push(SearchDecision.IntAtLeast(0, 3))
            shared.push(SearchDecision.IntAtLeast(0, 5))

            val child = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val childValue = assertNotNull(engine.solveNode(child.model, null,
                ExecutionControl.Never)?.second).objective
            shared.popTo(1)
            val ancestor = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val ancestorValue = assertNotNull(
                engine.solveNode(ancestor.model, null, ExecutionControl.Never)?.second,
            ).objective
            shared.popTo(0)
            val root = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val rootValue = assertNotNull(engine.solveNode(root.model, null, ExecutionControl.Never)?.second).objective

            assertEquals(5.0, childValue)
            assertEquals(3.0, ancestorValue)
            assertEquals(0.0, rootValue)
        }
    }

    @Test
    fun `source nodes should reclaim discarded rows and restore fresh bounds on nested pop`() {
        val problem = Problem(
            1,
            3,
            Array(3) { IntDomain(0, 128) },
            arrayOf(
                ArrayMinMax(result = 0, xs = intArrayOf(1, 2), max = true),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 10),
            ),
        )
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1, 0, 0)),
            LpParams(lpPlan = LpPlan(bounding = true, linMaxTightFace = true)),
            SolveStatsSink(backend = "source-compaction"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            val relaxer = assertNotNull(engine.lpRelaxer)
            val root = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val rootRows = root.model.m
            val rootColumns = root.model.n
            var previousRows = rootRows
            var reclaimed = false
            for (lower in 1L..96L) {
                if (lower == 1L) {
                    shared.push(SearchDecision.IntAtLeast(1, lower))
                } else {
                    cp.session.implyIntAtLeast(1, lower)
                }
                val current = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
                reclaimed = reclaimed || current.model.m < previousRows
                if (lower <= 8L || reclaimed) {
                    val result = assertNotNull(engine.solveNode(current.model, null, ExecutionControl.Never)?.second)
                    val fresh = relaxer.build(cp.session)
                    val expected = RevisedSimplex(fresh.model).use { assertNotNull(it.solve()).objective }
                    assertEquals(expected, result.objective)
                    assertEquals(
                        lower,
                        assertNotNull(integerCertify(current.model, result.duals)).objectiveBoundCeil(0),
                    )
                }
                assertTrue(current.model.m <= previousRows + rootRows)
                previousRows = current.model.m
                assertEquals(rootColumns, current.model.n)
                assertEquals(current.model.m, current.rowFactorIds.size)
                if (reclaimed) break
            }
            assertTrue(reclaimed)
            shared.popTo(0)
            val restored = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val result = assertNotNull(engine.solveNode(restored.model, null, ExecutionControl.Never)?.second)
            assertTrue(restored.model.m <= previousRows)
            assertEquals(rootColumns, restored.model.n)
            assertEquals(0L, assertNotNull(integerCertify(restored.model, result.duals)).objectiveBoundCeil(0))
            assertEquals(rootRows, assertNotNull(restored.model.exactState).rows.activeCount)
            assertEquals(root.rowFactorIds.toList(), restored.rowFactorIds.take(rootRows))
        }
    }

    @Test
    fun `retained cut infeasibility should be certified and explained against the augmented model`() {
        val problem = Problem(
            0,
            4,
            Array(4) { IntDomain(2, 3) },
            arrayOf(AllDifferent(intArrayOf(0, 1, 2, 3), domainMin = 2, domainSize = 2)),
        )
        val sink = SolveStatsSink(backend = "retained-cut-conflict")
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1)),
            LpParams(lpPlan = LpPlan(bounding = true, cuts = true)),
            sink,
        ).use { engine ->
            val session = PropagationSession(problem)
            val relaxer = assertNotNull(engine.lpRelaxer)
            val base = assertNotNull(engine.nodeRelaxation(relaxer, session))
            val point = assertNotNull(engine.solveNode(base.model, null, ExecutionControl.Never)?.second)
            val cut = AllDifferentSeparator().separate(CutContext(problem, base, point.primal, session)).single()
            assertEquals(Relation.LE, cut.rel)
            assertTrue(engine.cutPool.add(cut, base))

            val outcome = engine.sparseSafePrune(
                relaxer,
                session,
                12.0,
                sink,
                ExecutionControl.Never,
                -1,
                true,
                learn = true,
            )

            assertTrue(outcome.prune)
            assertContentEquals(
                IntArray(4) { session.boundGeLit(it, 2, positive = false) },
                assertNotNull(outcome.explanation),
            )
            assertEquals(1, assertNotNull(engine.propagator.state).rows.activeCount)
        }
    }

    @Test
    fun `retained local cut bound reasons should cite their source interval premises`() {
        val problem = Problem(
            0,
            2,
            Array(2) { IntDomain(2, 6) },
            arrayOf(AllDifferent(intArrayOf(0, 1), domainMin = 2, domainSize = 5)),
        )
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1, 1)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "retained-cut-proof"),
        ).use { engine ->
            val session = PropagationSession(problem)
            session.pinIntAtLeast(0, 3)
            session.implyIntAtLeast(1, 3)
            val relaxer = assertNotNull(engine.lpRelaxer)
            val base = assertNotNull(engine.nodeRelaxation(relaxer, session))
            val point = assertNotNull(engine.solveNode(base.model, null, ExecutionControl.Never)?.second)
            val cut = AllDifferentSeparator().separate(CutContext(problem, base, point.primal, session)).single()
            val tightened = assertNotNull(engine.cpAdapter.cutRelaxation(base, session, listOf(cut)))
            val result = assertNotNull(engine.solveNode(tightened.model, null, ExecutionControl.Never)?.second)
            val certificate = assertNotNull(integerCertify(tightened.model, result.duals))
            val reason = assertNotNull(LpExplanation.objectiveBoundReason(tightened, certificate, session))

            assertEquals(7L, certificate.objectiveBoundCeil(0))
            assertTrue(reason.isNotEmpty())
            session.popToLevel(0)
            val sibling = assertNotNull(engine.nodeRelaxation(relaxer, session))
            val siblingResult = assertNotNull(engine.solveNode(sibling.model, null, ExecutionControl.Never)?.second)
            assertEquals(4.0, siblingResult.objective)
            assertTrue((0 until sibling.model.m).all { sibling.sourceMap?.parent(it) == null })
        }
    }

    @Test
    fun `live source rows should match fresh bounds through same level edits and nested pops`() {
        val problem = Problem(
            1,
            1,
            arrayOf(IntDomain(0, 10)),
            arrayOf(Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 8)),
        )
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1L)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "source-rows"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            val relaxer = assertNotNull(engine.lpRelaxer)
            assertFalse(relaxer.build(cp.session).persistentEligible)
            var owners = 0L
            var previousRows = 0
            for (step in 0..5) {
                when (step) {
                    1 -> shared.push(SearchDecision.IntAtLeast(0, 2L))
                    2 -> cp.session.implyIntAtLeast(0, 3L)
                    3 -> shared.push(SearchDecision.Bool(0))
                    4 -> shared.popTo(1)
                    5 -> shared.popTo(0)
                }
                val retained = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
                val result = assertNotNull(engine.solveNode(retained.model, null, ExecutionControl.Never)?.second)
                val fresh = relaxer.build(cp.session)
                val expected = RevisedSimplex(fresh.model).use { simplex ->
                    val solved = assertNotNull(simplex.solve())
                    assertNotNull(integerCertify(fresh.model, solved.duals)).objectiveBoundCeil(fresh.objectiveConstant)
                }

                assertSame(retained.model.exactState, engine.propagator.state)
                assertEquals(
                    expected,
                    assertNotNull(integerCertify(retained.model, result.duals))
                        .objectiveBoundCeil(retained.objectiveConstant),
                )
                if (step >= 4 && retained.model.m == previousRows) {
                    assertEquals(owners, engine.propagator.metrics?.createdOwners)
                    assertEquals(0, engine.propagator.lastMetrics.initialRefactorizations)
                } else if (step >= 4) {
                    assertTrue(retained.model.m < previousRows)
                    assertEquals(owners + 2, engine.propagator.metrics?.createdOwners)
                    assertEquals(1L, engine.propagator.metrics?.currentOwners)
                }
                owners = assertNotNull(engine.propagator.metrics).createdOwners
                previousRows = retained.model.m
                val before = engine.propagator.metrics
                assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
                assertEquals(before, engine.propagator.metrics)
            }
        }
    }

    @Test
    fun `real activation should extend the retained layout and keep strict sibling certificates valid`() {
        val problem = Problem(
            1,
            0,
            emptyArray(),
            arrayOf(
                Linear.reified(
                    Lit.make(0, true),
                    intArrayOf(),
                    doubleArrayOf(),
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    LinearOp.GE,
                    1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(-2.0),
            realUpper = doubleArrayOf(5.0),
        )
        LpEngine(
            problem,
            LinearObjective(),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "real-source-rows"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            val relaxer = assertNotNull(engine.lpRelaxer)
            val root = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            assertEquals(0, root.model.n)
            for (positive in listOf(true, false)) {
                shared.push(SearchDecision.Bool(if (positive) 0 else 1))
                val node = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))

                val certificate = assertNotNull(engine.propagator.solve())

                val witness = assertNotNull(certificate.witness)
                val column = node.colRealId.indexOf(0)
                val value = witness.primal[column]
                assertTrue(if (positive) value >= BigFraction.ONE else value < BigFraction.ONE)
                assertTrue(value >= BigFraction.ofLong(-2L) && value <= BigFraction.ofLong(5L))
                assertEquals(!positive, node.model.rowStrict.any { it })
                shared.popTo(0)
                val restored = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
                assertEquals(1, restored.model.n)
                assertEquals(0, assertNotNull(engine.propagator.state).rows.activeCount)
                assertNotNull(engine.propagator.solve()?.witness)
            }
        }
    }

    @Test
    fun `mixed integer real tableau route should decline both cut families`() {
        val problem = Problem(
            0,
            2,
            arrayOf(IntDomain(1, 5), IntDomain(1, 5)),
            arrayOf(
                Linear(
                    intArrayOf(0, 1),
                    doubleArrayOf(2.0, 2.0),
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    LinearOp.LE,
                    7.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(-1, -1)),
            LpParams(lpPlan = LpPlan(bounding = true, cuts = true)),
            SolveStatsSink(backend = "mixed-tableau-decline"),
        ).use { engine ->
            val session = PropagationSession(problem)
            val relaxer = assertNotNull(engine.lpRelaxer)
            val relaxation = relaxer.build(session)
            assertTrue(relaxation.model.hasContinuous)
            val simplex = engine.dualSimplex(relaxation.model, ExecutionControl.Never)
            try {
                val result = assertNotNull(simplex.solve())
                assertEquals(-3.5, result.objective)
                assertTrue(simplex.tableauCuts(TableauCutRequest(8, 0)).gomory.isEmpty())
                assertTrue(simplex.tableauCuts(TableauCutRequest(0, 8)).mir.isEmpty())
            } finally {
                simplex.close()
            }
            assertTrue(engine.harvestRootCuts(relaxer, session, emptyList(), gomory = true, mir = true).isEmpty())
        }
    }

    @Test
    fun `local tableau cut should follow its source bound through pop and sibling`() {
        val problem = Problem(
            0,
            3,
            Array(3) { IntDomain(0, 5) },
            arrayOf(Linear(intArrayOf(2, 2, 1), intArrayOf(0, 1, 2), LinearOp.LE, 9)),
        )
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(-1, -1, 0)),
            LpParams(lpPlan = LpPlan(bounding = true, cuts = true)),
            SolveStatsSink(backend = "local-tableau"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val search = SearchSession(listOf(cp, engine.propagator))
            search.initialize()
            search.push(SearchDecision.IntAtLeast(2, 2))
            val relaxer = assertNotNull(engine.lpRelaxer)
            val local = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val simplex = engine.dualSimplex(local.model, ExecutionControl.Never)
            val (baseResult, raw) = try {
                val result = assertNotNull(simplex.solve())
                result to simplex.tableauCuts(TableauCutRequest(8, 0)).gomory.single()
            } finally {
                simplex.close()
            }
            val source = assertNotNull(SourceCut.fromCut(raw, local).orNull())
            val sourceX = CutSource(CutSourceKind.INTEGER, 0)
            val sourceY = CutSource(CutSourceKind.INTEGER, 1)
            val guard = CutPremise.Bound(
                CutExpression(mapOf(CutSource(CutSourceKind.INTEGER, 2) to BigFraction.ONE)),
                false,
                BigFraction.ofLong(2),
            )
            assertEquals(
                CutPremise.Row(
                    CutExpression(mapOf(sourceX to BigFraction.MINUS_ONE, sourceY to BigFraction.MINUS_ONE)),
                    Relation.GE,
                    BigFraction.ofLong(-3),
                ),
                source.provenance.conclusion,
            )
            assertTrue(source.provenance.facts.contains(CutProofFact(guard, false)))
            assertFalse(source.provenance.global)

            engine.recordSearchCuts(listOf(raw), baseResult.primal, local, cp.session)
            val consumed = engine.cutPool.cuts().single()
            assertFalse(consumed.global)
            assertTrue(engine.cutPool.exportGlobalCuts().isEmpty())
            val applied = relaxer.build(cp.session, listOf(consumed))
            val tightened = assertNotNull(engine.solveNode(applied.model, null, ExecutionControl.Never)?.second)
            assertEquals(-3.0, tightened.objective)

            search.popTo(0)
            assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            assertTrue(engine.cutPool.cuts().isEmpty())
            search.push(SearchDecision.IntAtMost(2, 1))
            assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            assertTrue(engine.cutPool.cuts().isEmpty())
            search.popTo(0)
            search.push(SearchDecision.IntAtLeast(2, 3))
            assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val reactivated = engine.cutPool.cuts().single()
            assertTrue(assertNotNull(reactivated.provenance).facts.contains(CutProofFact(guard, false)))
            val sibling = relaxer.build(cp.session, listOf(reactivated))
            val siblingRow = sibling.model.m - 1
            assertContentEquals(longArrayOf(1, 1, 0), rowCoefficients(sibling.model, siblingRow))
            assertEquals(3L, sibling.model.rhs[siblingRow])
            assertFalse(sibling.model.rowGlobal[siblingRow])
        }
    }

    @Test
    fun `root harvest should refuse a Hall cut based on an invented upper bound`() {
        val problem = Problem(
            0,
            3,
            Array(3) { IntDomain(0, 5) },
            arrayOf(AllDifferent(intArrayOf(0, 1, 2), domainMin = 0, domainSize = 6)),
            openIntHi = booleanArrayOf(true, false, false),
        )
        assertFalse(problem.intBounds.hasUpper(0))
        val objective = LinearObjective(intCoefficients = longArrayOf(-1, -1, -1))
        LpEngine(
            problem,
            objective,
            LpParams(lpPlan = LpPlan(bounding = true, cuts = true)),
            SolveStatsSink(backend = "open-hall"),
        ).use { engine ->
            val session = PropagationSession(problem)
            val relaxer = assertNotNull(engine.lpRelaxer)
            val relaxation = relaxer.build(session)
            val emitted = AllDifferentSeparator()
                .separate(CutContext(problem, relaxation, DoubleArray(relaxation.model.numVars) { 5.0 }, session))
                .single { it.rel == Relation.LE }
            assertEquals(12L, emitted.rhs)
            assertFalse(emitted.global)
            val harvested = engine.harvestRootCuts(
                relaxer,
                session,
                listOf(AllDifferentSeparator()),
                gomory = false,
                mir = false,
            )
            engine.cutPool.addAll(harvested)
            assertTrue(harvested.none { it.global && it.rel == Relation.LE && it.rhs == emitted.rhs })
            assertTrue(engine.lpGlobalCuts.isEmpty())
            assertTrue(engine.cutPool.exportGlobalCuts().isEmpty())
        }
    }

    @Test
    fun `cancelled pruning entry should preserve authority and perform no solver work`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 5)), emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val sink = SolveStatsSink(backend = "cancelled")
        var cancelled = false
        val token = ExecutionControl { cancelled }
        LpEngine(
            problem,
            objective,
            LpParams(lpPlan = LpPlan(bounding = true), cancellation = token),
            sink,
        ).use { engine ->
            val native = PropagationSession(problem)
            val relaxer = assertNotNull(engine.lpRelaxer)
            val root = assertNotNull(engine.nodeRelaxation(relaxer, native))
            assertNotNull(engine.solveNode(root.model, null, token))
            val authority = engine.propagator.state
            val metrics = engine.propagator.metrics
            cancelled = true

            val outcome = engine.sparseSafePrune(relaxer, native, -1.0, sink, token, -1, true)

            assertFalse(outcome.prune)
            assertNull(outcome.basis)
            assertSame(authority, engine.propagator.state)
            assertEquals(metrics, engine.propagator.metrics)
            cancelled = false
            assertNotNull(engine.solveNode(root.model, null, token)?.second)
            assertEquals(0, engine.propagator.lastMetrics.initialRefactorizations)
        }
    }

    @Test
    fun `pooled local cuts should retain guards absent from their columns through siblings`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        LpEngine(
            problem,
            objective,
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "guards"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            shared.push(SearchDecision.Bool(0))
            shared.push(SearchDecision.IntAtLeast(0, 1))
            val relaxer = assertNotNull(engine.lpRelaxer)
            val relaxation = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val expression = CutExpression(
                mapOf(
                    CutSource(CutSourceKind.INTEGER, 0) to BigFraction.ONE,
                ),
            )
            val facts = listOf(
                CutProofFact(CutPremise.Literal(0), false),
                CutProofFact(
                    CutPremise.Bound(expression, false, BigFraction.ONE),
                    false,
                ),
            )
            val cut = Cut(
                intArrayOf(relaxation.intColOf[0]),
                longArrayOf(1),
                Relation.GE,
                1,
                provenance = CutProvenance(problem, 0, facts),
            )
            engine.recordSearchCuts(listOf(cut), doubleArrayOf(1.0), relaxation, cp.session)
            assertTrue(engine.cutPool.exportGlobalCuts().isEmpty())
            assertEquals(facts, assertNotNull(engine.cutPool.cuts().single().provenance).facts.filter { !it.global })
            val cutRelaxation = relaxer.build(cp.session, engine.cutPool.cuts())
            val reason = IntArrayList()
            assertTrue(
                LpExplanation.addRowPremiseLits(
                    reason,
                    IntHashSet(),
                    cutRelaxation,
                    intArrayOf(cutRelaxation.model.m - 1),
                    cp.session,
                ),
            )
            val boundLiteral = cp.session.boundGeLit(0, 1, positive = false)
            assertEquals(setOf(1, boundLiteral), reason.toIntArray().toSet())

            shared.popTo(0)
            shared.push(SearchDecision.Bool(1))
            shared.push(SearchDecision.IntAtLeast(0, 1))
            assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            assertTrue(engine.cutPool.cuts().isEmpty())
            assertEquals(1, engine.cutPool.size)
            shared.popTo(0)
            shared.push(SearchDecision.Bool(0))
            shared.push(SearchDecision.IntAtLeast(0, 1))
            assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            assertEquals(1, engine.cutPool.cuts().size)
            assertEquals(facts, engine.cutPool.cuts().single().provenance?.facts?.filter { !it.global })
        }
    }

    @Test
    fun `cancelled column should retain its live M guard through recursive cuts and siblings`() {
        val problem = Problem(
            1,
            3,
            Array(3) { IntDomain(0, 2) },
            arrayOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
                Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
                Linear.reified(Lit.make(0, true), intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 1),
            ),
        )
        val objective = LinearObjective(intCoefficients = LongArray(3))
        LpEngine(
            problem,
            objective,
            LpParams(lpPlan = LpPlan(bounding = true, learn = true)),
            SolveStatsSink(backend = "live-guard"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            for (variable in 0..2) shared.push(SearchDecision.IntAtMost(variable, 1))
            val relaxer = assertNotNull(engine.lpRelaxer)
            val live = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val authority = assertNotNull(live.model.authoritativeModel())
            val boolColumn = live.boolColOf[0]
            var row = -1
            for (entry in authority.entries(boolColumn)) {
                if (entry.number.value > BigFraction.ZERO) row = entry.row
            }
            assertTrue(row >= 0)
            assertFalse(live.model.rowGlobal[row])
            val coefficients = LongArray(live.model.n)
            for (column in coefficients.indices) {
                for (entry in authority.entries(column)) {
                    if (entry.row == row) coefficients[column] = assertNotNull(entry.number.exactLong())
                }
            }
            val rhs = assertNotNull(authority.rhs(row).exactLong()) + coefficients.indices.sumOf {
                coefficients[it] * assertNotNull(authority.column(it).origin.exactLong())
            } -
                coefficients[boolColumn]
            assertEquals(1L, rhs)
            val premises = assertNotNull(authority.row(row).premises?.toRowPremises())
            val facts = premises.vars.indices.map { index ->
                CutProofFact(
                    CutPremise.Bound(
                        CutExpression(mapOf(CutSource(CutSourceKind.INTEGER, premises.vars[index]) to BigFraction.ONE)),
                        premises.isUpper[index],
                        BigFraction.ofLong(premises.thresholds[index]),
                    ),
                    false,
                )
            } + CutProofFact(CutPremise.Literal(0), false)
            shared.push(SearchDecision.Bool(0))
            val active = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val parent = Cut(
                IntArray(3) { active.intColOf[it] },
                LongArray(3) { coefficients[live.intColOf[it]] },
                Relation.LE,
                rhs,
                provenance = CutProvenance(problem, 0, facts),
            )
            val withParent = relaxer.build(cp.session, listOf(parent))
            val parentRow = withParent.model.m - 1
            val recursive = Cut(
                parent.cols,
                parent.coeffs,
                parent.rel,
                parent.rhs,
                tableau = TableauCutProvenance(
                    withParent.model,
                    emptyList(),
                    listOf(
                        CutInputRow(
                            parentRow,
                            false,
                            1,
                            BigFraction.ofLong(parent.rhs),
                            parent.rel,
                            parent.cols,
                            parent.coeffs,
                            null,
                        ),
                    ),
                    divisor = 1,
                    mir = false,
                ),
            )
            val source = assertNotNull(SourceCut.fromCut(recursive, withParent).orNull())
            val child = assertNotNull(
                source.toCut(
                    assertNotNull(withParent.sourceMap)
                        .withCpBounds(withParent.model, cp.session),
                ).orNull(),
            )
            assertTrue(child.cols.none { withParent.colIsBool[it] })
            assertTrue(assertNotNull(child.provenance).facts.contains(CutProofFact(CutPremise.Literal(0), false)))

            engine.recordSearchCuts(listOf(child), DoubleArray(withParent.model.n), withParent, cp.session)
            assertTrue(
                engine.pruneNode(
                    cp.session,
                    effectiveBound = Double.POSITIVE_INFINITY,
                    objectiveVar = -1,
                    objectiveAscending = true,
                ),
            )
            val boundLiterals = IntArray(3) { cp.session.boundLeLit(it, 1, positive = false) }
            assertEquals(setOf(1) + boundLiterals.toSet(), assertNotNull(engine.lastBackjump()).literals.toSet())
            shared.popTo(0)
            for (variable in 0..2) shared.push(SearchDecision.IntAtMost(variable, 1))
            shared.push(SearchDecision.Bool(1))
            assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            assertTrue(engine.cutPool.cuts().isEmpty())
            shared.popTo(0)
            for (variable in 0..2) shared.push(SearchDecision.IntAtMost(variable, 1))
            shared.push(SearchDecision.Bool(0))
            assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            assertEquals(1, engine.cutPool.cuts().size)
            assertTrue(engine.cutPool.exportGlobalCuts().isEmpty())
        }
    }

    @Test
    fun `mixed integer persistent layout should reuse one owner across levels and preserve open real bounds`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 10)),
            factors = arrayOf(
                // b + x + y0 >= 4 with y0 in [0.5, +inf), using exact rational coefficients
                Linear.exact(
                    intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofIntVar(0), Term.ofRealVar(0)),
                    listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.ONE),
                    LinearOp.GE,
                    BigFraction.ofLong(4L),
                ),
                // y1 - x <= 2 with y1 in (-inf, +inf)
                Linear(
                    intArrayOf(0),
                    doubleArrayOf(-1.0),
                    intArrayOf(1),
                    doubleArrayOf(1.0),
                    LinearOp.LE,
                    2.0,
                ),
                // x - y2 >= 0.5 with y2 in (-inf, 1.5]
                Linear(
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    intArrayOf(2),
                    doubleArrayOf(-1.0),
                    LinearOp.GE,
                    0.5,
                ),
            ),
            numRealVars = 3,
            realLower = doubleArrayOf(0.5, Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, 1.5),
        )
        val objective = LinearObjective(
            intCoefficients = longArrayOf(2L),
            boolWeights = longArrayOf(3L),
            realCoefficients = doubleArrayOf(1.5, 0.0, 0.0),
        )
        val sink = SolveStatsSink(backend = "mixed-persistent")
        LpEngine(
            problem,
            objective,
            LpParams(lpPlan = LpPlan(bounding = true)),
            sink,
            projections = FactorProjectionProviders.Default.prepare(problem),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            val relaxer = assertNotNull(engine.lpRelaxer)
            assertTrue(relaxer.persistentLayoutCandidate)
            assertTrue(relaxer.build(RootDomains(problem)).persistentEligible)

            val root = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            assertTrue(engine.cpAdapter.hasFixedNodeLayout(cp.session))
            val rootObj = assertNotNull(engine.solveNode(root.model, null, ExecutionControl.Never)?.second).objective
            val ownersAfterRoot = assertNotNull(engine.propagator.metrics).createdOwners
            assertEquals(1L, ownersAfterRoot)

            // Push level 1: x >= 3
            shared.push(SearchDecision.IntAtLeast(0, 3L))
            val level1 = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val level1Obj = assertNotNull(
                engine.solveNode(level1.model, null, ExecutionControl.Never)?.second,
            ).objective

            // Push level 2: b = true and x >= 5
            shared.push(SearchDecision.Bool(Lit.make(0, true)))
            cp.session.implyIntAtLeast(0, 5L)
            val level2 = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val level2Obj = assertNotNull(
                engine.solveNode(level2.model, null, ExecutionControl.Never)?.second,
            ).objective

            // Backtrack to level 1 and then root
            shared.popTo(1)
            val restored1 = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val restored1Obj = assertNotNull(
                engine.solveNode(restored1.model, null, ExecutionControl.Never)?.second,
            ).objective
            shared.popTo(0)
            val restored0 = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val restored0Obj = assertNotNull(
                engine.solveNode(restored0.model, null, ExecutionControl.Never)?.second,
            ).objective

            assertEquals(ownersAfterRoot, assertNotNull(engine.propagator.metrics).createdOwners)
            assertTrue(engine.cpAdapter.hasFixedNodeLayout(cp.session))

            // Verify exact optima match fresh rebuilds:
            // root: x=0.5 (from x - y2 >= 0.5, y2 <= 1.5 -> x >= 0.5? No, y2 is open below so x=0, b=0, y0=4 -> 6.0)
            assertEquals(6.0, rootObj, 1e-6)
            // level1: x=3, b=0, y0=1 -> 2*3 + 1.5*1 = 7.5
            assertEquals(7.5, level1Obj, 1e-6)
            // level2: x=5, b=1, y0=0.5 -> 2*5 + 3*1 + 1.5*0.5 = 13.75
            assertEquals(13.75, level2Obj, 1e-6)
            assertEquals(level1Obj, restored1Obj, 1e-6)
            assertEquals(rootObj, restored0Obj, 1e-6)

            // Verify open and exact real bounds remained untouched across every rebind
            val exactModel = assertNotNull(restored0.model.exactState).model
            val r0Col = restored0.colRealId.indexOf(0)
            val r1Col = restored0.colRealId.indexOf(1)
            val r2Col = restored0.colRealId.indexOf(2)
            assertEquals(
                BigFraction.ofDouble(0.5),
                assertNotNull(exactModel.column(r0Col).bounds.lower).number.value,
            )
            assertNull(exactModel.column(r0Col).bounds.upper)
            assertNull(exactModel.column(r1Col).bounds.lower)
            assertNull(exactModel.column(r1Col).bounds.upper)
            assertNull(exactModel.column(r2Col).bounds.lower)
            assertEquals(
                BigFraction.ofDouble(1.5),
                assertNotNull(exactModel.column(r2Col).bounds.upper).number.value,
            )
            assertTrue(sink.snapshot().lp.phases.keys.none { it.startsWith("TEMPLATE_PREPARATION_") })
        }
    }

    @Test
    fun `split negative real columns should keep their root bounds in the fixed adapter`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 5)),
            factors = emptyArray(),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(2.0),
        )
        val builder = LpBuilder()
        val xCol = builder.addVar(0L, 5L, cost = 1L, tag = 0)
        val yPos = builder.addRealVar(lower = 0.0, upper = 2.0, cost = 0.0)
        val yNeg = builder.addRealVar(lower = 0.0, upper = null, cost = 1.0)
        // x + yPos - yNeg >= 3
        builder.addRealRow(intArrayOf(xCol, yPos, yNeg), doubleArrayOf(1.0, 1.0, -1.0), Relation.GE, 3.0)
        val base = LpRelaxation(
            model = builder.build(Sense.MINIMIZE),
            colVarId = intArrayOf(0, -1, -1),
            colIsBool = booleanArrayOf(false, false, false),
            objectiveConstant = 0L,
            intColOf = intArrayOf(0),
            boolColOf = intArrayOf(),
            persistentEligible = true,
            colRealId = intArrayOf(-1, 0, 0),
            colRealSign = intArrayOf(1, 1, -1),
        )
        val session = PropagationSession(problem)
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1L)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "split-real-fixed"),
        ).use { engine ->
            val root = assertNotNull(engine.cpAdapter.relaxation(base, session))
            session.pinIntAtLeast(0, 2L)
            val tightened = assertNotNull(engine.cpAdapter.relaxation(base, session))
            val negBounds = assertNotNull(tightened.model.exactState).model.column(yNeg).bounds

            assertEquals(BigFraction.ZERO, assertNotNull(negBounds.lower).number.value)
            assertNull(negBounds.upper)
            assertEquals(BigFraction.ofLong(2L), assertNotNull(
                assertNotNull(tightened.model.exactState).model.column(xCol).bounds.lower,
            ).number.value)
            assertEquals(1, root.colRealSign[yPos])
            assertEquals(-1, root.colRealSign[yNeg])
        }
    }

    @Test
    fun `mixed integer model with open integer side should keep root open and tighten at live nodes`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 100)),
            factors = arrayOf(
                Linear(
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    LinearOp.GE,
                    2.5,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
            openIntHi = booleanArrayOf(true),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L), realCoefficients = doubleArrayOf(0.5))
        LpEngine(
            problem,
            objective,
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "mixed-open-int"),
        ).use { engine ->
            val relaxer = assertNotNull(engine.lpRelaxer)
            val root = assertNotNull(engine.sourceRootRelaxation(relaxer, emptyList(), ExecutionControl.Never))
            val xCol = root.intColOf[0]
            val rootExact = assertNotNull(root.model.exactState).model
            assertNull(rootExact.column(xCol).bounds.upper)
            assertEquals(BigFraction.ZERO, assertNotNull(rootExact.column(xCol).bounds.lower).number.value)

            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            val node0 = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val obj0Init = assertNotNull(
                engine.solveNode(node0.model, null, ExecutionControl.Never)?.second,
            ).objective
            val owners = assertNotNull(engine.propagator.metrics).createdOwners
            shared.push(SearchDecision.IntAtLeast(0, 4L))
            val node1 = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val obj1 = assertNotNull(engine.solveNode(node1.model, null, ExecutionControl.Never)?.second).objective
            shared.popTo(0)
            val restored = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val obj0 = assertNotNull(engine.solveNode(restored.model, null, ExecutionControl.Never)?.second).objective

            assertTrue(engine.cpAdapter.hasFixedNodeLayout(cp.session))
            assertEquals(1L, owners)
            assertEquals(owners, assertNotNull(engine.propagator.metrics).createdOwners)
            assertEquals(2.0, obj0Init, 1e-6)
            assertEquals(4.0, obj1, 1e-6)
            assertEquals(2.0, obj0, 1e-6)
            assertNotNull(assertNotNull(node0.model.exactState).model.column(xCol).bounds.upper)
        }
    }

    @Test
    fun `wide exact integer rows should use the fixed persistent layout`() {
        val wide = BigFraction.ofLong(Long.MAX_VALUE) + BigFraction.ONE
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            factors = arrayOf(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                    listOf(wide, wide),
                    LinearOp.GE,
                    wide * BigFraction.ofLong(3L),
                ),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L))
        LpEngine(
            problem,
            objective,
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "wide-exact-fixed"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            val relaxer = assertNotNull(engine.lpRelaxer)

            val root = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val initObj = assertNotNull(
                engine.solveNode(root.model, null, ExecutionControl.Never)?.second,
            ).objective
            val owners = assertNotNull(engine.propagator.metrics).createdOwners
            shared.push(SearchDecision.IntAtMost(0, 1L))
            val child = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val childObj = assertNotNull(
                engine.solveNode(child.model, null, ExecutionControl.Never)?.second,
            ).objective
            shared.popTo(0)
            val restored = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val rootObj = assertNotNull(
                engine.solveNode(restored.model, null, ExecutionControl.Never)?.second,
            ).objective

            assertTrue(engine.cpAdapter.hasFixedNodeLayout(cp.session))
            assertNotNull(root.model.exactState)
            assertEquals(1L, owners)
            assertEquals(owners, assertNotNull(engine.propagator.metrics).createdOwners)
            assertEquals(3.0, initObj, 1e-6)
            assertEquals(5.0, childObj, 1e-6)
            assertEquals(3.0, rootObj, 1e-6)
        }
    }

    @Test
    fun `mixed product factors should stay off the fixed persistent layout`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 5)),
            factors = arrayOf(Product.mixed(result = 0, intOperand = 0, realOperand = 1)),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 2.0),
        )
        LpEngine(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(1.0, 0.0)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "mixed-product-nonpersistent"),
        ).use { engine ->
            val relaxer = assertNotNull(engine.lpRelaxer)
            assertFalse(relaxer.persistentLayoutCandidate)
            assertFalse(relaxer.build(RootDomains(problem)).persistentEligible)
        }
    }

    @Test
    fun `mixed integer region emission should record no template preparation declines`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 10)),
            factors = arrayOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 3),
                Linear(
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    LinearOp.GE,
                    2.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(5.0),
        )
        val sink = SolveStatsSink(backend = "mixed-no-template-decline")
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1L)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            sink,
            projections = FactorProjectionProviders.Default.prepare(problem),
        ).use { engine ->
            val session = PropagationSession(problem)
            val relaxer = assertNotNull(engine.lpRelaxer)
            assertFalse(relaxer.persistentLayoutCandidate)
            assertNotNull(engine.nodeRelaxation(relaxer, session))

            assertTrue(sink.snapshot().lp.phases.keys.none { it.startsWith("TEMPLATE_PREPARATION_") })
        }
    }

    private fun rowCoefficients(model: LpModel, row: Int): LongArray {
        val coefficients = LongArray(model.n)
        for (column in coefficients.indices) {
            model.forEachInColumn(column) { index, value ->
                if (index == row) coefficients[column] = value
            }
        }
        return coefficients
    }
}

package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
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
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.TableauCutProvenance
import com.eignex.klause.lp.engine.TableauCutRequest
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.integerCertify
import com.eignex.klause.lp.relaxation.LpExplanation
import com.eignex.klause.propagation.ConflictAnalyzer.AnalysisResult.Learned
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CpLpAdapterCutsTest {
    @Test
    fun `cut source refresh should debit pending and containing work`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyList())
        boundingEngine(
            problem, LinearObjective(intCoefficients = longArrayOf(1)), SolveStatsSink(backend = "source-work"),
        ).use { engine ->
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
    fun `retained cut infeasibility should be certified and explained against the augmented model`() {
        val problem = intProblem(
            Array(4) { IntDomain(2, 3) },
            AllDifferent(intArrayOf(0, 1, 2, 3)),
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

            val outcome = engine.safePrune(session, 12.0, sink, learn = true)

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
        val problem = intProblem(
            Array(2) { IntDomain(2, 6) },
            AllDifferent(intArrayOf(0, 1)),
        )
        boundingEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1, 1)),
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
    fun `mixed integer real tableau route should decline both cut families`() {
        val problem = realProblem(
            Linear(intArrayOf(0, 1), doubleArrayOf(2.0, 2.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 7.0),
            intDomains = arrayOf(IntDomain(1, 5), IntDomain(1, 5)),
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
        val problem = intProblem(
            Array(3) { IntDomain(0, 5) },
            Linear(intArrayOf(2, 2, 1), intArrayOf(0, 1, 2), LinearOp.LE, 9),
        )
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(-1, -1, 0)),
            LpParams(lpPlan = LpPlan(bounding = true, cuts = true)),
            SolveStatsSink(backend = "local-tableau"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            val search = engine.initializedSearch(cp)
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
            arrayOf(AllDifferent(intArrayOf(0, 1, 2))),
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
    fun `pooled local cuts should retain guards absent from their columns through siblings`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        boundingEngine(problem, objective, SolveStatsSink(backend = "guards")).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            val shared = engine.initializedSearch(cp)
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
        val problem = intProblem(
            Array(3) { IntDomain(0, 2) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
            Linear.reified(Lit.make(0, true), intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 1),
            numBoolVars = 1,
        )
        val objective = LinearObjective(intCoefficients = LongArray(3))
        LpEngine(
            problem,
            objective,
            LpParams(lpPlan = LpPlan(bounding = true, learn = true)),
            SolveStatsSink(backend = "live-guard"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            val shared = engine.initializedSearch(cp)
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
            val facts = assertNotNull(authority.row(row).premises).boundEntries().map { premise ->
                CutProofFact(
                    CutPremise.Bound(
                        CutExpression(mapOf(CutSource(CutSourceKind.INTEGER, premise.variable) to BigFraction.ONE)),
                        premise.upper,
                        premise.threshold.value,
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
            assertEquals(setOf(1) + boundLiterals.toSet(), assertIs<Learned>(engine.lastBackjump()).literals.toSet())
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

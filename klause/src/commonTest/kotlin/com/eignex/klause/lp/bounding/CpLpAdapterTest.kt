package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.integerCertify
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class CpLpAdapterTest {
    @Test
    fun `a retired row prevents fixed node layout admission`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        ))
        boundingEngine(problem, LinearObjective(), SolveStatsSink(backend = "source-work")).use { engine ->
            val session = PropagationSession(problem)
            assertNotNull(engine.cpAdapter.relaxation(assertNotNull(engine.lpRelaxer), session))
            assertTrue(engine.cpAdapter.hasFixedNodeLayout(session))
            val propagator = engine.propagator
            assertTrue(propagator.atLevel(1))
            val row = LpScopedRow(
                assertNotNull(propagator.state).rows.lastId + 1L,
                listOf(0 to ExactLpNumber.of(1L)),
                ExactLpNumber.of(7L),
                exactColumn(),
            )
            assertTrue(propagator.append(row, scoped = true))

            assertTrue(propagator.atLevel(0))

            assertFalse(engine.cpAdapter.hasFixedNodeLayout(session))
        }
    }

    @Test
    fun `LP pass should catch up skipped CP scopes and restore ancestor bounds`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 9)), emptyArray())
        boundingEngine(
            problem, LinearObjective(intCoefficients = longArrayOf(1)), SolveStatsSink(backend = "deferred-scopes"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            val shared = engine.initializedSearch(cp)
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
        val problem = intProblem(
            Array(3) { IntDomain(0, 128) },
            ArrayMinMax(result = 0, xs = intArrayOf(1, 2), max = true),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 10),
            numBoolVars = 1,
        )
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1, 0, 0)),
            LpParams(lpPlan = LpPlan(bounding = true, linMaxTightFace = true)),
            SolveStatsSink(backend = "source-compaction"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            val shared = engine.initializedSearch(cp)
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
    fun `live source rows should match fresh bounds through same level edits and nested pops`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 10)),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 8),
            numBoolVars = 1,
        )
        boundingEngine(
            problem, LinearObjective(intCoefficients = longArrayOf(1L)), SolveStatsSink(backend = "source-rows"),
        ).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            val shared = engine.initializedSearch(cp)
            val relaxer = assertNotNull(engine.lpRelaxer)
            assertFalse(relaxer.build(cp.session).persistentEligible)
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
                val before = engine.propagator.metrics
                assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
                assertEquals(before, engine.propagator.metrics)
            }
        }
    }

    @Test
    fun `real activation should extend the retained layout and keep strict sibling certificates valid`() {
        val problem = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            numBoolVars = 1,
            realLower = doubleArrayOf(-2.0),
            realUpper = doubleArrayOf(5.0),
        )
        boundingEngine(problem, LinearObjective(), SolveStatsSink(backend = "real-source-rows")).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            val shared = engine.initializedSearch(cp)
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

            val outcome = engine.safePrune(native, -1.0, sink, cancellation = token)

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
                Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(1), doubleArrayOf(1.0), LinearOp.LE, 2.0),
                // x - y2 >= 0.5 with y2 in (-inf, 1.5]
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(2), doubleArrayOf(-1.0), LinearOp.GE, 0.5),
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
            val shared = engine.initializedSearch(cp)
            val relaxer = assertNotNull(engine.lpRelaxer)
            assertTrue(relaxer.persistentLayoutCandidate)
            assertTrue(relaxer.build(RootDomains(problem)).persistentEligible)

            val root = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            assertTrue(engine.cpAdapter.hasFixedNodeLayout(cp.session))
            val rootObj = assertNotNull(engine.solveNode(root.model, null, ExecutionControl.Never)?.second).objective
            val ownersAfterRoot = assertNotNull(engine.propagator.metrics).createdOwners

            shared.push(SearchDecision.IntAtLeast(0, 3L))
            val level1 = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val level1Obj = assertNotNull(
                engine.solveNode(level1.model, null, ExecutionControl.Never)?.second,
            ).objective

            shared.push(SearchDecision.Bool(Lit.make(0, true)))
            cp.session.implyIntAtLeast(0, 5L)
            val level2 = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val level2Obj = assertNotNull(
                engine.solveNode(level2.model, null, ExecutionControl.Never)?.second,
            ).objective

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

            // root: y2 is open below, so x=0, b=0, y0=4 -> 6.0
            assertEquals(6.0, rootObj, 1e-6)
            // level1: x=3, b=0, y0=1 -> 2*3 + 1.5*1 = 7.5
            assertEquals(7.5, level1Obj, 1e-6)
            // level2: x=5, b=1, y0=0.5 -> 2*5 + 3*1 + 1.5*0.5 = 13.75
            assertEquals(13.75, level2Obj, 1e-6)
            assertEquals(level1Obj, restored1Obj, 1e-6)
            assertEquals(rootObj, restored0Obj, 1e-6)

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
        val problem = realProblem(
            intDomains = arrayOf(IntDomain(0, 5)),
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
        boundingEngine(
            problem, LinearObjective(intCoefficients = longArrayOf(1L)), SolveStatsSink(backend = "split-real-fixed"),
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
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.5),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
            openIntHi = booleanArrayOf(true),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L), realCoefficients = doubleArrayOf(0.5))
        boundingEngine(problem, objective, SolveStatsSink(backend = "mixed-open-int")).use { engine ->
            val relaxer = assertNotNull(engine.lpRelaxer)
            val root = assertNotNull(engine.sourceRootRelaxation(relaxer, emptyList(), ExecutionControl.Never))
            val xCol = root.intColOf[0]
            val rootExact = assertNotNull(root.model.exactState).model
            assertNull(rootExact.column(xCol).bounds.upper)
            assertEquals(BigFraction.ZERO, assertNotNull(rootExact.column(xCol).bounds.lower).number.value)

            val cp = CpSearchComponent(PropagationSession(problem))
            val shared = engine.initializedSearch(cp)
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
        val problem = intProblem(
            arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            Linear.exact(
                intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                listOf(wide, wide),
                LinearOp.GE,
                wide * BigFraction.ofLong(3L),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L))
        boundingEngine(problem, objective, SolveStatsSink(backend = "wide-exact-fixed")).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            val shared = engine.initializedSearch(cp)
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
            assertEquals(owners, assertNotNull(engine.propagator.metrics).createdOwners)
            assertEquals(3.0, initObj, 1e-6)
            assertEquals(5.0, childObj, 1e-6)
            assertEquals(3.0, rootObj, 1e-6)
        }
    }

    @Test
    fun `mixed product factors should stay off the fixed persistent layout`() {
        val problem = realProblem(
            Product.mixed(result = 0, intOperand = 0, realOperand = 1),
            intDomains = arrayOf(IntDomain(0, 5)),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 2.0),
        )
        boundingEngine(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(1.0, 0.0)),
            SolveStatsSink(backend = "mixed-product-nonpersistent"),
        ).use { engine ->
            val relaxer = assertNotNull(engine.lpRelaxer)
            assertFalse(relaxer.persistentLayoutCandidate)
            assertFalse(relaxer.build(RootDomains(problem)).persistentEligible)
        }
    }
}

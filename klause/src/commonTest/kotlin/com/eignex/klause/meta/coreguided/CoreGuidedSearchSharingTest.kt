package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CoreGuidedSearchSharingTest {
    @Test
    fun `projected SAT candidates should publish to improvedSolutionSink with original coordinates`() {
        val source = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        ).bake()
        val objective = LinearObjective(longArrayOf(5, 1, 1))
        val published = ArrayList<Pair<Int, Double>>()
        val search = CoreGuidedSearch(
            source,
            objective,
            BacktrackParams(randomSeed = 0L, improvedSolutionSink = { sample, value ->
                published += sample.numBoolVars to value
            }),
            LpSolveContext.Production,
            stratify = true,
        )

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(2L, objective.evaluateLong(optimal.sample))
        assertTrue(published.isNotEmpty())
        assertTrue(published.all { (vars, _) -> vars == source.numBoolVars })
        assertEquals(2.0, published.last().second)
    }

    @Test
    fun `core queries should export only original variable clauses valid for the unconditioned base model`() {
        for (conditional in listOf(false, true)) {
            for (native in listOf(false, true)) {
                val base = repeatedQueryProblem(conditional = conditional)
                val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
                val exported = ArrayList<SharedClause>()
                var sawAugmented = false
                val exchange = object : ClauseExchange {
                    private fun drain(session: PropagationSession) {
                        if (session.numBoolVars > base.numBoolVars) {
                            sawAugmented = true
                            // Inject both an auxiliary-variable clause and a permanent clause to prove the query
                            // boundary withholds both even if an unconfigured exchange asks for them.
                            val aux = base.numBoolVars
                            session.addLearnedClause(
                                Clause(intArrayOf(Lit.make(0, true), Lit.make(aux, true))),
                                lbd = 2,
                            )
                            session.addLearnedClause(
                                Clause(intArrayOf(Lit.make(0, false), Lit.make(3, false))),
                                lbd = 1,
                                permanent = true,
                            )
                        }
                        exported += checkNotNull(
                            session.exportGlueClausesBounded(
                                maxLbd = 4,
                                maxLen = 8,
                                skipPermanent = false,
                                cancelled = { false },
                            ),
                        )
                    }

                    override fun onRestart(session: PropagationSession) = drain(session)
                    override fun onSearchEnd(session: PropagationSession) = drain(session)
                    override fun onSearchClose(session: PropagationSession) = drain(session)
                    override fun publishGlobal(clause: SharedClause) {
                        exported += clause
                    }
                }
                val params = inputOrderParams().copy(nativeSat = native, clauseExchange = exchange)
                val search = CoreGuidedSearch(base, objective, params, LpSolveContext.Production, stratify = false)

                val optimal = assertIs<MinimizeResult.Optimal>(
                    search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
                )

                assertEquals(1.0, optimal.objective)
                assertTrue(sawAugmented)
                assertTrue(exported.isNotEmpty(), "conditional=$conditional native=$native")
                assertTrue(
                    exported.all { clause -> clause.boolLits.all { Lit.variable(it) < base.numBoolVars } },
                    "leaked auxiliary bool var in $exported",
                )
                assertAllExportedClausesSatisfied(
                    exported,
                    optimal.sample.bools,
                    booleanArrayOf(true, false, false, false, true, false, false, false),
                )
            }
        }
    }

    @Test
    fun `core queries should import peer clauses from the shared exchange`() {
        for (native in listOf(false, true)) {
            val base = repeatedQueryProblem(conditional = false)
            val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
            val peerClause = SharedClause(intArrayOf(Lit.make(3, true), Lit.make(4, true)), LongArray(0), lbd = 2)
            var imported = 0
            val exchange = object : ClauseExchange {
                override fun onRestart(session: PropagationSession) = Unit
                override fun onSearchStart(session: PropagationSession) {
                    if (session.tryImportClause(peerClause, origin = 7)) imported++
                }
            }
            val baseParams = inputOrderParams().copy(nativeSat = native)
            val withImport = CoreGuidedSearch(
                base, objective, baseParams.copy(clauseExchange = exchange), LpSolveContext.Production,
            )
            val control = CoreGuidedSearch(base, objective, baseParams, LpSolveContext.Production)

            val sharedResult = assertIs<MinimizeResult.Optimal>(
                withImport.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
            )
            val controlResult = assertIs<MinimizeResult.Optimal>(
                control.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
            )

            assertEquals(controlResult.objective, sharedResult.objective)
            assertTrue(imported > 0)
            assertTrue(withImport.stats.search.nodes.sum < control.stats.search.nodes.sum)
        }
    }

    @Test
    fun `hardening conditioned cores withhold clause exports that could reject valid source witnesses`() {
        // Base model allows (x0=true, x1=x2=x3=false) with cost 10. Hardening x0=false extracts core {x1, x2}
        // of weight 2, flushes `x1 OR x2`, and then tree search under `x1 OR x2` derives `x3=true` without `x0`.
        // Exported clauses must stay satisfied by the valid base witness (x0=true, x1=x2=x3=false).
        val factors = buildList<Factor> {
            add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))))
            for (signs in 0..3) {
                add(Clause(intArrayOf(
                    Lit.make(1, false), Lit.make(3, true),
                    Lit.make(4, signs and 1 == 0), Lit.make(5, signs and 2 == 0),
                )))
                add(Clause(intArrayOf(
                    Lit.make(2, false), Lit.make(3, true),
                    Lit.make(4, signs and 1 == 0), Lit.make(5, signs and 2 == 0),
                )))
            }
        }
        val base = Problem(6, 0, emptyArray(), factors).bake()
        val objective = LinearObjective(longArrayOf(10, 2, 2, 1, 0, 0))
        val exported = ArrayList<SharedClause>()
        val exchange = object : ClauseExchange {
            private fun drain(session: PropagationSession) {
                exported += checkNotNull(
                    session.exportGlueClausesBounded(
                        maxLbd = 4,
                        maxLen = 8,
                        skipPermanent = false,
                        cancelled = { false },
                    ),
                )
            }

            override fun onRestart(session: PropagationSession) = drain(session)
            override fun onSearchEnd(session: PropagationSession) = drain(session)
            override fun onSearchClose(session: PropagationSession) = drain(session)
            override fun publishGlobal(clause: SharedClause) {
                exported += clause
            }
        }
        val params = inputOrderParams().copy(clauseExchange = exchange)
        val search = CoreGuidedSearch(base, objective, params, LpSolveContext.Production)

        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
        )

        assertEquals(3L, objective.evaluateLong(optimal.sample))
        assertAllExportedClausesSatisfied(
            exported,
            optimal.sample.bools,
            booleanArrayOf(true, false, false, false, false, false),
        )
    }

    private fun assertAllExportedClausesSatisfied(exported: List<SharedClause>, vararg witnesses: BooleanArray) {
        for (witness in witnesses) {
            for (shared in exported) {
                assertTrue(
                    shared.boolLits.any { lit -> witness[Lit.variable(lit)] == Lit.isPositive(lit) },
                    "exported clause ${shared.boolLits.toList()} refuted witness ${witness.toList()}",
                )
            }
        }
    }
}

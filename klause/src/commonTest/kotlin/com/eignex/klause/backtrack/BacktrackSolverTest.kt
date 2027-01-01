package com.eignex.klause.backtrack

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.selector.DomWdeg
import com.eignex.klause.backtrack.selector.DomainMaxRegret
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.LargestDomain
import com.eignex.klause.backtrack.selector.LastConflict
import com.eignex.klause.backtrack.selector.RandomVariable
import com.eignex.klause.backtrack.selector.SmallestDomain
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.selector.Vsids
import com.eignex.klause.boolProblem
import com.eignex.klause.dyadicSlack
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchConflictResolution
import com.eignex.klause.solver.search.SearchConflictResolver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchLearnedConflict
import com.eignex.klause.solver.search.SearchLearnedConflictResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchTheoryDecision
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class BacktrackSolverTest : RuntimeInitializedTest() {
    @Test
    fun `LP free satisfaction should consume a cumulative subset conflict before deciding`() {
        val problem = Problem(0, 4, arrayOf(
            IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2), IntDomain(100, 100),
        ), arrayOf<Factor>(Cumulative(
            intArrayOf(0, 1, 2, 3), longArrayOf(2, 2, 2, 1), longArrayOf(2, 2, 2, 1), 3,
        )))

        val result = BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L, maxDecisions = 0))

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `a completed satisfaction call should release its additional peers`() {
        var closes = 0
        val solver = BacktrackSolver(Problem(2, 0, emptyArray(), emptyArray()).bake())

        val result = solver.solve(
            BacktrackParams(randomSeed = 0L, componentFactory = {
                listOf(object : SearchComponent, AutoCloseable {
                    override fun close() {
                        closes++
                    }
                })
            }),
        )

        assertIs<SolveResult.Sat>(result)
        assertEquals(1, closes)
    }

    @Test
    fun `closing an abandoned enumeration should release additional peers in reverse order`() {
        val closed = ArrayList<Int>()
        val solver = BacktrackSolver(Problem(2, 0, emptyArray(), emptyArray()).bake())
        val stream = solver.openEnumerate(
            BacktrackParams(randomSeed = 0L, componentFactory = {
                List(2) { index ->
                    object : SearchComponent, AutoCloseable {
                        override fun close() {
                            closed += index
                        }
                    }
                }
            }),
        )
        val sample = stream.next()
        val values = BooleanArray(2) { sample.boolValue(it) }

        stream.close()
        stream.close()

        assertEquals(listOf(1, 0), closed)
        assertEquals(values.toList(), List(2) { sample.boolValue(it) })
    }

    @Test
    fun `closing capped enumeration outcomes should release their search components`() {
        var closes = 0
        val solver = BacktrackSolver(Problem(2, 0, emptyArray(), emptyArray()).bake())

        solver.enumerationOutcomes(BacktrackParams(randomSeed = 0L, componentFactory = {
            listOf(object : SearchComponent, AutoCloseable {
                override fun close() {
                    closes++
                }
            })
        })).use { outcomes -> assertIs<SearchOutcome.Found>(outcomes.next()) }

        assertEquals(1, closes)
    }

    @Test
    fun `finite initialization failures should preserve multiple peer cleanup failures`() {
        val primary = IllegalArgumentException("initialization")
        val cleanups = List(2) { IllegalStateException("cleanup-$it") }
        val closed = ArrayList<Int>()
        val solver = BacktrackSolver(Problem(2, 0, emptyArray(), emptyArray()).bake())

        val failure = assertFailsWith<IllegalArgumentException> {
            solver.solve(
                BacktrackParams(randomSeed = 0L, componentFactory = {
                    List(2) { index ->
                        object : SearchComponent, AutoCloseable {
                            override fun initialize(context: SearchContext): ComponentResult = throw primary
                            override fun close() {
                                closed += index
                                throw cleanups[index]
                            }
                        }
                    }
                }),
            )
        }

        assertSame(primary, failure)
        assertEquals(listOf(1, 0), closed)
        assertEquals(cleanups.asReversed(), failure.suppressedExceptions)
    }

    @Test
    fun `learned conflicts should retain the participating assumption core`() {
        val component = object : SearchConflictResolver {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                if (decision is SearchDecision.Bool && decision.literal ushr 1 == 1) {
                    ComponentResult.Conflict()
                } else {
                    ComponentResult.Consistent
                }

            override fun resolveConflict(context: SearchContext): SearchConflictResolution =
                SearchConflictResolution.Backjump(
                    object : SearchLearnedConflict {
                        override val decisionLevel: Int = 0
                        override val asserting: Boolean = true
                        override val lbd: Int = 1
                        override val guardLiterals: IntArray = intArrayOf()
                        override val decisionLevels: IntArray = intArrayOf(1)

                        override fun apply(session: SearchSession): SearchLearnedConflictResult =
                            SearchLearnedConflictResult.Chronological
                    },
                )
        }
        val assumption = Assumptions(bools = mapOf(0 to true))
        val params = BacktrackParams(
            randomSeed = 0L,
            assumptions = assumption, componentFactory = { listOf(component) },
        )

        val result = BacktrackSolver(Problem(2, 0, emptyArray(), emptyArray()).bake()).solve(params)

        assertEquals(assumption, assertIs<SolveResult.Unsat>(result).assumptionCore)
    }

    @Test
    fun `component factory should drive theory branches through legacy DFS`() {
        val branch = SearchDecision.Theory(object : SearchTheoryDecision {})
        fun brancher() = object : SearchBrancher {
            private var selected = false

            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                selected = decision == branch
                return ComponentResult.Consistent
            }

            override fun retract(decisionLevel: Int) {
                if (decisionLevel == 0) selected = false
            }

            override fun nextBranch(context: SearchContext): List<SearchDecision>? =
                if (selected) null else listOf(branch)

            override fun check(context: SearchContext): ComponentCheck =
                if (selected) ComponentCheck.Feasible else ComponentCheck.Indeterminate
        }
        val params = BacktrackParams(randomSeed = 0L, componentFactory = { listOf(brancher()) })

        val result = BacktrackSolver(Problem(0, 0, emptyArray(), emptyArray()).bake()).solve(params)

        assertIs<SolveResult.Sat>(result)
    }

    @Test
    fun `unsat core should capture chained propagation through intermediate factors`() {
        val p = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(2, false))),
        )
        val verdict = assertIs<SolveResult.Unsat>(BacktrackSolver(p.bake()).solve(BacktrackParams(randomSeed = 0L)))
        val core = verdict.core ?: error("expected propagation-derived unsat core, got null")
        assertEquals(
            setOf(0, 1, 2, 3),
            core.factorIds.toSet(),
            "transitive core should include every link in the propagation chain, got ${core.factorIds.toList()}",
        )
    }

    @Test
    fun `unsat core should include factor that removed an interior integer value`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 9), IntDomain(0, 9)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.NE, 6),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 6),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 1),
        )
        val verdict = assertIs<SolveResult.Unsat>(
            BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        val core = verdict.core ?: error("expected propagation-derived unsat core, got null")
        assertEquals(setOf(0, 1), core.factorIds.toSet())
        val coreOnly = Problem(
            problem.numBoolVars,
            problem.numIntVars,
            arrayOf(IntDomain(0, 9), IntDomain(0, 9)),
            Array(core.size) { problem.factors[core.factorIds[it]] },
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver(coreOnly.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `unsat core should include earlier factor whose integer bound was overwritten`() {
        val domains = arrayOf(IntDomain(0, 4), IntDomain(-3, -1), IntDomain(2, 5))
        val problem = intProblem(
            domains,
            Linear(intArrayOf(-3, -3, -4), intArrayOf(2, 0, 1), LinearOp.LE, -14),
            Linear(intArrayOf(-4, 3), intArrayOf(2, 0), LinearOp.EQ, -5),
        )
        val verdict = assertIs<SolveResult.Unsat>(
            BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        val core = verdict.core ?: error("expected propagation-derived unsat core, got null")
        assertEquals(setOf(0, 1), core.factorIds.toSet())
        val coreOnly = Problem(
            problem.numBoolVars,
            problem.numIntVars,
            domains,
            Array(core.size) { problem.factors[core.factorIds[it]] },
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver(coreOnly.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `maxInstructions should cap the search when smaller than maxDecisions`() {
        val p = boolProblem(10, Cardinality(IntArray(10) { Lit.make(it, true) }, min = 0, max = 10))
        val tight = BacktrackSolver(p.bake()).solve(
            BacktrackParams(
                maxDecisions = Long.MAX_VALUE,
                maxInstructions = 2L,
                randomSeed = 0L,
            ),
        )
        assertIs<SolveResult.Unknown>(tight)
        val loose = BacktrackSolver(p.bake()).solve(
            BacktrackParams(
                maxDecisions = Long.MAX_VALUE,
                maxInstructions = 1_000_000L,
                randomSeed = 0L,
            ),
        )
        assertIs<SolveResult.Sat>(loose)
    }

    @Test
    fun `returned assumption core should retain transitive propagated premises`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(3, false))),
        ).bake()
        val params = BacktrackParams(
            randomSeed = 0L,
            assumptions = Assumptions(bools = mapOf(0 to true, 1 to true, 3 to true)),
        )
        val solver = BacktrackSolver(problem)

        val result = assertIs<SolveResult.Unsat>(solver.solve(params))
        val core = requireNotNull(result.assumptionCore)

        assertIs<SolveResult.Unsat>(solver.solve(params.copy(assumptions = core)))
    }

    @Test
    fun `a column open below should be solved under every domain-reading selector`() {
        val selectors = listOf(
            "DomWdeg" to DomWdeg(),
            "SmallestDomain" to SmallestDomain,
            "LargestDomain" to LargestDomain,
            "InputOrder" to InputOrder,
            "RandomVariable" to RandomVariable,
            "DomainMaxRegret" to DomainMaxRegret,
            "Vsids" to Vsids(),
            "LastConflict" to LastConflict(DomWdeg()),
        )
        for ((name, selector) in selectors) {
            val problem = intProblem(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, -5),
                IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
            )

            val result = BacktrackSolver(problem.bake()).solve(
                BacktrackParams(variableSelector = selector, randomSeed = 0L),
            )

            val sat = assertIs<SolveResult.Sat>(result, name)
            assertTrue(
                sat.assignment.ints[0] <= -5L,
                "$name answered ${'$'}{sat.assignment.ints[0]}, which breaks the row",
            )
        }
    }

    @Test
    fun `an equality on an unbounded column should propagate to its single value`() {
        val problem = intProblem(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 7),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
        )

        val result = BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L))

        assertEquals(7L, assertIs<SolveResult.Sat>(result).assignment.ints[0])
    }

    @Test
    fun `a global over a column no span can enumerate should answer without walking it`() {
        // A truncated span here would walk 2^31 values and answer from the wrong set.
        val problem = intProblem(
            arrayOf(IntDomain(0, Long.MAX_VALUE), IntDomain(0, Long.MAX_VALUE)),
            AllDifferent(intArrayOf(0, 1)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
        )

        val result = BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L))

        val ints = assertIs<SolveResult.Sat>(result).assignment.ints
        assertTrue(ints[0] <= 3L, "the row bounds the indexed column, got ${'$'}{ints[0]}")
        assertTrue(ints[0] != ints[1])
    }

    @Test
    fun `backtrack solve should prove a strict order cycle unsat`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, -1),
            Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.LE, -1),
            Linear(intArrayOf(1, -1), intArrayOf(2, 0), LinearOp.LE, -1),
        )
        val r = BacktrackSolver(problem.bake()).solve(BacktrackParams(variableSelector = InputOrder, randomSeed = 0L))
        assertIs<SolveResult.Unsat>(r)
    }

    @Test
    fun `branch and bound should not over-prune with negative coefficients and holes`() {
        val problem = intProblem(
            Linear(intArrayOf(1, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
            IntDomain(0, 4),
            IntDomain(0, 4).excludeValue(2),
            IntDomain(0, 4).excludeValue(0).excludeValue(4),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, 2L, -1L))

        val got = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(problem.bake()).minimize(objective, BacktrackParams(randomSeed = 3L)),
        )

        assertEquals(-6.0, got.objective)
        assertEquals(listOf(3L, 0L, 3L), got.sample.ints.toList())
    }

    @Test
    fun `improvements should strictly decrease then end with optimal`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 5)), emptyArray())
        val obj = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax)

        val seq = BacktrackSolver(problem.bake()).improvements(obj, params).toList()

        val terminal = assertIs<MinimizeResult.Optimal>(seq.last())
        val intermediate = seq.dropLast(1).map { assertIs<MinimizeResult.BestFound>(it).objective }
        assertEquals(0.0, terminal.objective)
        assertTrue(intermediate.isNotEmpty() && intermediate.zipWithNext().all { (a, b) -> b < a })
    }

    @Test
    fun `improvements should yield a single infeasible on an infeasible problem`() {
        val problem = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1), IntDomain(3, 5))
        val obj = LinearObjective(intCoefficients = longArrayOf(1L))
        val seq = BacktrackSolver(problem.bake()).improvements(obj, BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(1, seq.size)
        assertIs<MinimizeResult.Infeasible>(seq[0])
    }

    @Test
    fun `enumerate should tell models apart by columns no factor reads`() {
        val problem = intProblem(arrayOf(IntDomain(0, 3)), Clause(intArrayOf(Lit.make(0, true))), numBoolVars = 3)

        val models = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(
            randomSeed = 0L,
            minHammingDistance = 0,
        )).toList()

        assertEquals(16, models.toSet().size)
    }

    @Test
    fun `minimize should enforce a fractional row over integers`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, -1L))
        for (reification in Linear.Reification.entries) {
            for (bounding in listOf(false, true)) {
                val problem = pairWithinEight(reification)
                val params = BacktrackParams(
                    randomSeed = 0L,
                    relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = bounding)),
                )

                val result = BacktrackSolver(problem.bake()).minimize(objective, params)

                assertEquals(-2.0, assertIs<MinimizeResult.Optimal>(result, "$reification $bounding").objective)
            }
        }
    }

    @Test
    fun `enumerate should list only points that satisfy a fractional row over integers`() {
        val problem = pairWithinEight(Linear.Reification.NONE)

        val points = BacktrackSolver(problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L, minHammingDistance = 0))
            .map { it.intValue(0) to it.intValue(1) }.toSet()

        assertEquals(setOf(0L to 0L, 0L to 1L, 0L to 2L, 1L to 0L, 1L to 1L, 2L to 0L), points)
    }

    @Test
    fun `a fractional row over integers should admit the slack of the feasibility tolerance`() {
        val row = Linear(intArrayOf(0), doubleArrayOf(0.1), intArrayOf(), doubleArrayOf(), LinearOp.EQ, 0.3)
        fun solve(semantics: SourceSemantics) = BacktrackSolver(
            Problem(0, 1, arrayOf(IntDomain(0, 9)), arrayOf(row), semantics = semantics.resolve()).bake(),
        ).solve(BacktrackParams(randomSeed = 0L))

        val tolerant = solve(SourceSemantics(SourceFormat.IR, feasibilityTolerance = dyadicSlack))
        val exact = solve(SourceSemantics(SourceFormat.IR))

        assertEquals(3L, assertIs<SolveResult.Sat>(tolerant).assignment.intValue(0))
        assertIs<SolveResult.Unsat>(exact)
    }

    @Test
    fun `minimize should decide columns only the objective reads`() {
        val problem = intProblem(arrayOf(IntDomain(0, 3)), Clause(intArrayOf(Lit.make(0, true))), numBoolVars = 2)
        val objective = LinearObjective(boolWeights = longArrayOf(0L, -2L), intCoefficients = longArrayOf(-1L))

        val result = BacktrackSolver(problem.bake())
            .minimize(objective, BacktrackParams(valueSelector = IndomainMin, randomSeed = 0L))

        assertIs<MinimizeResult.Optimal>(result)
        assertEquals(-5.0, result.objective)
    }

    @Test
    fun `solve should keep assumptions on columns no factor reads`() {
        val problem = intProblem(arrayOf(IntDomain(0, 3)), Clause(intArrayOf(Lit.make(0, true))), numBoolVars = 3)
        val params = BacktrackParams(
            randomSeed = 0L,
            assumptions = Assumptions(bools = mapOf(2 to true), ints = mapOf(0 to 3L)),
        )

        val sat = assertIs<SolveResult.Sat>(BacktrackSolver(problem.bake()).solve(params))

        assertEquals(true, sat.assignment.bools[2])
        assertEquals(3L, sat.assignment.ints[0])
    }

    @Test
    fun `enumerate under an assumption should keep exact solutions when learned PB rows drop`() {
        val pb = PseudoBoolean(
            longArrayOf(3L, 2L, 1L, 4L, 4L, 4L, 2L),
            intArrayOf(
                Lit.make(0, false),
                Lit.make(4, false),
                Lit.make(6, false),
                Lit.make(3, true),
                Lit.make(5, true),
                Lit.make(2, false),
                Lit.make(1, true),
            ),
            PbOp.GE,
            10L,
        )
        val clause = Clause(intArrayOf(Lit.make(5, false), Lit.make(4, false)))
        val problem = boolProblem(7, pb, clause)
        val params = BacktrackParams(
            variableSelector = InputOrder,
            valueSelector = IndomainMin,
            lubyRestartBase = 3L,
            maxLearnedClauses = 4,
            assumptions = Assumptions(bools = mapOf(3 to true)),
            randomSeed = 0L,
        )

        val solutions = BacktrackSolver(problem.bake()).enumerate(params).toList()
        val masks = solutions.map { sample ->
            val b = sample.bools
            assertTrue(b[3])
            assertTrue(!b[5] || !b[4])
            val sum = (if (!b[0]) 3 else 0) + (if (!b[4]) 2 else 0) + (if (!b[6]) 1 else 0) +
                (if (b[3]) 4 else 0) + (if (b[5]) 4 else 0) + (if (!b[2]) 4 else 0) + (if (b[1]) 2 else 0)
            assertTrue(sum >= 10)
            var mask = 0
            for (v in 0 until 7) if (b[v]) mask = mask or (1 shl v)
            mask
        }.toSet()

        assertEquals(34, solutions.size)
        assertEquals(34, masks.size)
        // Tight boundary solutions: (b1,b2,b3,b4)=true (sum 10) and (b0,b3,b6)=true (sum 10).
        assertTrue(((1 shl 1) or (1 shl 2) or (1 shl 3) or (1 shl 4)) in masks)
        assertTrue(((1 shl 0) or (1 shl 3) or (1 shl 6)) in masks)
    }

    @Test
    fun `pure-Boolean minimize should prove the optimum with negative weights`() {
        val p = boolProblem(3, Cardinality(IntArray(3) { Lit.make(it, true) }, min = 0, max = 1))
        val obj = LinearObjective(boolWeights = longArrayOf(-1, -1, -1))
        val r = BacktrackSolver(p.bake()).minimize(obj, BacktrackParams(randomSeed = 1L))
        val opt = assertIs<MinimizeResult.Optimal>(r)
        assertEquals(-1.0, opt.objective)
    }

    private fun pbParams(seed: Long) = BacktrackParams(randomSeed = seed, pbLearning = true)

    private fun pbHolds(pb: PseudoBoolean, model: BooleanArray): Boolean {
        var sum = 0L
        for (i in pb.literals.indices) {
            val lit = pb.literals[i]
            if (model[Lit.variable(lit)] == Lit.isPositive(lit)) sum += pb.weights[i]
        }
        return when (pb.op) {
            PbOp.GE -> sum >= pb.bound
            PbOp.LE -> sum <= pb.bound
            PbOp.EQ -> sum == pb.bound
        }
    }

    private fun clauseHolds(c: Clause, model: BooleanArray): Boolean =
        c.literals.any { model[Lit.variable(it)] == Lit.isPositive(it) }

    private fun satisfies(factors: List<Factor>, model: BooleanArray): Boolean = factors.all {
        when (it) {
            is PseudoBoolean -> pbHolds(it, model)
            is Clause -> clauseHolds(it, model)
            else -> true
        }
    }

    @Test
    fun `pb learning should return a satisfying witness`() {
        val factors = listOf<Factor>(
            PseudoBoolean(
                longArrayOf(2, 1, 1),
                intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                PbOp.GE,
                2,
            ),
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(Lit.make(1, false), Lit.make(2, false)), PbOp.GE, 1),
        )
        val problem = Problem(3, 0, emptyArray(), factors.toTypedArray())
        val sat = assertIs<SolveResult.Sat>(BacktrackSolver(problem.bake()).solve(pbParams(0L)))
        assertTrue(satisfies(factors, sat.assignment.bools), "witness ${sat.assignment.bools.toList()} must satisfy")
    }

    @Test
    fun `pb learning should stay sound under aggressive forgetting`() {
        fun lits(vararg pairs: Pair<Int, Boolean>) =
            pairs.map { (v, pos) -> Lit.make(v, pos) }.toIntArray()

        val satFactors = listOf<Factor>(
            PseudoBoolean(longArrayOf(3, 2, 2), lits(0 to true, 1 to true, 2 to true), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(3, 2, 2), lits(0 to false, 3 to true, 4 to true), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(1 to true, 3 to true, 5 to true), PbOp.LE, 3),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(2 to true, 3 to true, 4 to true), PbOp.LE, 4),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(0 to true, 3 to true, 5 to false), PbOp.GE, 1),
        )
        val unsatFactors = listOf<Factor>(
            PseudoBoolean(longArrayOf(3, 2, 2), lits(0 to true, 1 to true, 2 to true), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(3, 2, 2), lits(0 to false, 3 to true, 4 to true), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(1 to true, 3 to true, 5 to true), PbOp.LE, 2),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(2 to true, 4 to true, 5 to false), PbOp.LE, 2),
        )
        val forget = BacktrackParams(
            randomSeed = 5L,
            pbLearning = true,
            maxLearnedClauses = 3,
            lubyRestartBase = 8L,
        )
        for ((name, factors, expectSat) in listOf(
            Triple("sat", satFactors, true),
            Triple("unsat", unsatFactors, false),
        )) {
            val problem = { Problem(6, 0, emptyArray(), factors.toTypedArray()) }
            val pb = BacktrackSolver(problem().bake()).solve(forget)
            val cl = BacktrackSolver(problem().bake()).solve(forget.copy(pbLearning = false))
            assertEquals(expectSat, pb is SolveResult.Sat, "pb verdict wrong on $name")
            assertEquals(expectSat, cl is SolveResult.Sat, "clause verdict wrong on $name")
            if (pb is SolveResult.Sat) {
                assertTrue(satisfies(factors, pb.assignment.bools), "PB witness invalid under forgetting on $name")
            }
        }
    }

    private fun pooledHintProblem() = boolProblem(8, Cardinality(IntArray(8) { Lit.make(it, true) }, min = 3, max = 8))

    private val pooledWeights = longArrayOf(7L, 3L, 5L, 9L, 1L, 8L, 2L, 6L)

    private val pooledOptimum = 6.0 // 1 (var4) + 2 (var6) + 3 (var1)

    private val pooledHint = Sample(BooleanArray(8) { it < 3 }, LongArray(0))

    private fun hintExchange() = IncumbentExchange.minimizing<Sample>().apply { offer(pooledHint, 15.0) }

    @Test
    fun `solution-guided optimization should retain its first descent before adopting pooled guidance`() {
        val objectives = ArrayList<Double>()
        val params = BacktrackParams(
            randomSeed = 0L,
            variableSelector = InputOrder,
            valueSelector = SolutionGuided(IndomainMin),
            pooledIncumbents = hintExchange(),
            onEvent = { if (it is SearchEvent.Incumbent) objectives += it.objective },
        )

        BacktrackSolver(pooledHintProblem().bake()).minimize(LinearObjective(boolWeights = pooledWeights), params)

        assertEquals(16.0, objectives.first())
    }

    @Test
    fun `LP value guidance should not admit an infeasible pooled point`() {
        val objective = LinearObjective(boolWeights = pooledWeights)
        val params = BacktrackParams(
            randomSeed = 0L,
            valueSelector = SolutionGuided(IndomainMin),
            phaseSaving = true,
            solutionPhasing = true,
            relaxation = LpBacktrackConfig(
                lpPlan = LpPlan(bounding = true, branching = true, rootMaxWork = 1L, rootCutHarvest = false),
            ),
            pooledIncumbents = IncumbentExchange.minimizing<Sample>().apply {
                offer(Sample(BooleanArray(8), LongArray(0)), 0.0)
            },
        )

        val result = BacktrackSolver(pooledHintProblem().bake()).minimize(objective, params)

        assertEquals(pooledOptimum, objective.evaluate(assertNotNull(result.assignment)))
    }

    @Test
    fun `a suboptimal pooled hint should not compromise the proven optimum`() {
        val objective = LinearObjective(boolWeights = pooledWeights)
        val params = BacktrackParams(
            solutionPhasing = true,
            lubyRestartBase = 1L,
            randomSeed = 1L,
            pooledIncumbents = hintExchange(),
        )
        val result = BacktrackSolver(pooledHintProblem().bake()).minimize(objective, params)
        val sample = assertNotNull(result.assignment)
        assertEquals(pooledOptimum, objective.evaluate(sample))
    }
}

// `3x + 3y <= 8` in binary64 over `x` and `y` in `[0, 9]`, stated outright or by a true literal.
private fun pairWithinEight(reification: Linear.Reification): Problem {
    val always = Lit.make(0, true)
    val row = Linear.real(
        intArrayOf(0, 1), doubleArrayOf(3.0, 3.0), intArrayOf(), doubleArrayOf(), LinearOp.LE, 8.0,
        reification = reification,
        activatorLit = if (reification == Linear.Reification.NONE) Lit.NONE else always,
    )
    return Problem(1, 2, arrayOf(IntDomain(0, 9), IntDomain(0, 9)), arrayOf<Factor>(row, Clause(intArrayOf(always))))
}

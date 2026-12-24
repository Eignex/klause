package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.SmallestDomain
import com.eignex.klause.backtrack.selector.Vsids
import com.eignex.klause.boolProblem
import com.eignex.klause.engine.satisfyUnderAssumptions
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.result.SatisfyResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BacktrackSessionTest {

    @Test
    fun `root valid learned clauses should survive pop and cut search on later queries`() {
        // Variable 0 is the gate; variables 1..12 encode PHP(4, 3); variables 13..14 are unrelated selectors.
        val problem = gatedPigeonhole(pigeons = 4, holes = 3, extraBools = 2).bake()
        val gate = 0
        val selectorA = 13
        val selectorB = 14
        val solver = BacktrackSolver(problem)
        val params = BacktrackParams(randomSeed = 0L)

        // Confirm a fresh solve under the gate requires branching decisions.
        val coldZeroBudget = solver.solve(params.copy(
            assumptions = Assumptions(bools = mapOf(gate to true, selectorB to true)),
            maxDecisions = 0L,
        ))
        assertIs<SolveResult.Unknown>(coldZeroBudget)

        solver.session().use { session ->
            session.push(Assumptions(bools = mapOf(gate to true, selectorA to true)))
            assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            // The root-valid unit `¬gate` learned during the first query refutes the second with zero decisions.
            session.push(Assumptions(bools = mapOf(gate to true, selectorB to true)))
            assertIs<SolveResult.Unsat>(session.solve(params.copy(maxDecisions = 0L)))
            session.pop()

            // Retracting the gate leaves valid models where gate is false.
            session.push(Assumptions(bools = mapOf(selectorB to true)))
            val sat = assertIs<SolveResult.Sat>(session.solve(params))
            assertFalse(sat.assignment.bools[gate])
            assertTrue(sat.assignment.bools[selectorB])
            session.pop()

            // Reset discards learned state, so zero decisions can no longer prove UNSAT.
            session.reset()
            session.push(Assumptions(bools = mapOf(gate to true, selectorB to true)))
            assertIs<SolveResult.Unknown>(session.solve(params.copy(maxDecisions = 0L)))
        }
    }

    @Test
    fun `retracted boolean and integer assumptions should never prune valid models after pop`() {
        // 4 integers in [0, 3], AllDifferent, x0 + x1 <= 2, plus a Boolean gate forcing x0 == 0 & x1 == 0.
        val problem = intProblem(
            Array(4) { IntDomain(0, 3) },
            AllDifferent(intArrayOf(0, 1, 2, 3)),
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 2),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            numBoolVars = 2,
        ).bake()
        val params = BacktrackParams(randomSeed = 0L, integerRowLearning = true)

        BacktrackSolver(problem).session().use { session ->
            // Force a contradiction via integer bounds.
            session.push(Assumptions.None.withTightenedMin(0, 2L).withTightenedMin(1, 1L))
            assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            // Force a contradiction via an interior hole on x0 and x1.
            session.push(
                Assumptions.None.withIntHole(0, 1L).withIntHole(0, 2L)
                    .withTightenedMin(0, 1L).withTightenedMax(0, 2L),
            )
            assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            // Pin x0 = 1 (previously excluded by the retracted hole) and check a valid model is found.
            session.push(Assumptions(bools = mapOf(0 to true), ints = mapOf(0 to 1L)))
            val sat = assertIs<SolveResult.Sat>(session.solve(params))
            assertEquals(1L, sat.assignment.ints[0])
            assertTrue(sat.assignment.bools[1])
            assertEquals(4, sat.assignment.ints.toSet().size)
            assertTrue(sat.assignment.ints[0] + sat.assignment.ints[1] <= 2L)
            session.pop()

            // Popping all assumptions still allows x0 = 2 with x1 = 0.
            session.push(Assumptions(ints = mapOf(0 to 2L)))
            val sat2 = assertIs<SolveResult.Sat>(session.solve(params))
            assertEquals(2L, sat2.assignment.ints[0])
            assertEquals(0L, sat2.assignment.ints[1])
            assertEquals(4, sat2.assignment.ints.toSet().size)
        }
    }

    @Test
    fun `hole restrictions should retire scoped clauses without discarding earlier root learning`() {
        // x0..x2 in [0, 2], AllDifferent; b0 gates a PHP(4,3) core over b1..b12.
        val base = gatedPigeonhole(pigeons = 4, holes = 3, extraBools = 0)
        val problem = Problem(
            numBoolVars = base.numBoolVars,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 2) },
            factors = base.factors.toList() + listOf(AllDifferent(intArrayOf(0, 1, 2))),
        ).bake()
        val params = BacktrackParams(randomSeed = 0L)

        BacktrackSolver(problem).session().use { session ->
            // Learn root-valid ¬b0 first.
            session.push(Assumptions(bools = mapOf(0 to true)))
            assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            // Run a query with interior hole restrictions excluding value 1 from both x0 and x1, plus x2 = 0.
            session.push(
                Assumptions(ints = mapOf(2 to 0L))
                    .withIntHole(0, 1L)
                    .withIntHole(1, 1L),
            )
            assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            // Earlier root-valid learning still refutes b0 = true with zero decisions.
            session.push(Assumptions(bools = mapOf(0 to true)))
            assertIs<SolveResult.Unsat>(session.solve(params.copy(maxDecisions = 0L)))
            session.pop()

            // Retracted hole restrictions never prune a solution where x0 = 1 and x2 = 0.
            session.push(Assumptions(ints = mapOf(0 to 1L, 2 to 0L)))
            val sat = assertIs<SolveResult.Sat>(session.solve(params))
            assertEquals(1L, sat.assignment.ints[0])
            assertEquals(2L, sat.assignment.ints[1])
            assertEquals(0L, sat.assignment.ints[2])
            assertFalse(sat.assignment.bools[0])
        }
    }

    @Test
    fun `branching activities should persist across assumption queries until reset`() {
        // Two disjoint gated PHP(4, 3) blocks: block A on 0..12 (gate = 0), block B on 13..25 (gate = 13).
        val core = gatedPigeonhole(pigeons = 4, holes = 3, extraBools = 0)
        val blockSize = core.numBoolVars
        val blockB = core.factors.map { factor ->
            val clause = factor as Clause
            Clause(IntArray(clause.literals.size) { i ->
                val lit = clause.literals[i]
                Lit.make(Lit.variable(lit) + blockSize, Lit.isPositive(lit))
            })
        }
        val problem = Problem(blockSize * 2, 0, emptyArray(), core.factors.toList() + blockB).bake()

        fun firstBranchVar(session: BacktrackSession, params: BacktrackParams): Int? {
            var first: Int? = null
            val observer = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    if (first == null && decision is SearchDecision.Bool) first = Lit.variable(decision.literal)
                }
            }
            assertIs<SolveResult.Sat>(session.solve(params.copy(branchObserver = observer)))
            return first
        }

        val params = BacktrackParams(randomSeed = 0L, variableSelector = Vsids())
        BacktrackSolver(problem).session().use { session ->
            val coldFirst = assertNotNull(firstBranchVar(session, params))
            // Pick the block that does not contain coldFirst so conflicts bump a disjoint variable set.
            val targetStart = if (coldFirst < blockSize) blockSize else 0
            val targetRange = targetStart until (targetStart + blockSize)

            session.push(Assumptions(bools = mapOf(targetStart to true)))
            assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            val warmFirst = assertNotNull(firstBranchVar(session, params))
            assertTrue(warmFirst in targetRange, "expected bumped variable in $targetRange, got $warmFirst")

            session.reset()
            assertEquals(coldFirst, firstBranchVar(session, params))
        }
    }

    @Test
    fun `lp feasibility queries should stay sound across push and pop`() {
        // Integer LP model: 2*x0 + 2*x1 + x2 == 3 is integer infeasible when x2 == 0 or x0 == 2.
        val intProblem = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 1)),
            Linear(longArrayOf(2, 2, 1), intArrayOf(0, 1, 2), LinearOp.EQ, 3),
            Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 1),
            Linear(longArrayOf(-1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
        ).bake()
        val lpParams = BacktrackParams(
            randomSeed = 0L,
            lpPlan = LpPlan(bounding = true, warmStart = true, learn = true, cuts = true, rootCutHarvest = true),
        )

        BacktrackSolver(intProblem).session().use { session ->
            session.push(Assumptions(ints = mapOf(2 to 0L)))
            assertIs<SolveResult.Unsat>(session.solve(lpParams))
            session.pop()

            session.push(Assumptions(ints = mapOf(2 to 1L)))
            val sat = assertIs<SolveResult.Sat>(session.solve(lpParams))
            assertEquals(3L, 2L * sat.assignment.ints[0] + 2L * sat.assignment.ints[1] + sat.assignment.ints[2])
            session.pop()

            session.push(Assumptions(ints = mapOf(0 to 2L)))
            assertIs<SolveResult.Unsat>(session.solve(lpParams))
            session.pop()

            val unconstrained = assertIs<SolveResult.Sat>(session.solve(lpParams))
            assertEquals(1L, unconstrained.assignment.ints[2])
        }
    }

    @Test
    fun `continuous real completion should stay sound across push and pop`() {
        // Mixed discrete-real model: r0 >= x0 and r0 <= 1.5, so x0 = 2 is infeasible while x0 = 1 is feasible.
        val realProblem = realProblem(
            Linear.real(
                intVars = intArrayOf(0),
                intCoeffs = doubleArrayOf(-1.0),
                realVars = intArrayOf(0),
                realCoeffs = doubleArrayOf(1.0),
                op = LinearOp.GE,
                bound = 0.0,
            ),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.5),
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(5.0),
        ).bake()

        BacktrackSolver(realProblem).session().use { session ->
            session.push(Assumptions(ints = mapOf(0 to 2L)))
            assertIs<SolveResult.Unsat>(session.solve(BacktrackParams(randomSeed = 0L)))
            session.pop()

            session.push(Assumptions(ints = mapOf(0 to 1L)))
            val sat = assertIs<SolveResult.Sat>(session.solve(BacktrackParams(randomSeed = 0L)))
            assertEquals(1L, sat.assignment.ints[0])
            assertTrue(sat.assignment.reals[0] >= 1.0 - 1e-9 && sat.assignment.reals[0] <= 1.5 + 1e-9)
            session.pop()

            session.push(Assumptions(ints = mapOf(0 to 2L)))
            assertIs<SolveResult.Unsat>(session.solve(BacktrackParams(randomSeed = 0L)))
        }
    }

    @Test
    fun `session satisfyUnderAssumptions should honor scopes and minimize cores with retained state`() {
        val problem = gatedPigeonhole(pigeons = 4, holes = 3, extraBools = 2).bake()
        val gate = 0
        val extraA = 13
        val extraB = 14
        val params = BacktrackParams(randomSeed = 0L)

        BacktrackSolver(problem).session().use { session ->
            session.push(Assumptions(bools = mapOf(extraA to true)))
            assertEquals(1, session.depth)

            val result = session.satisfyUnderAssumptions(
                Assumptions(bools = mapOf(gate to true, extraB to true)),
                params,
                minimizeCore = true,
            )
            assertEquals(1, session.depth)
            val core = assertIs<SatisfyResult.UnsatUnderAssumptions>(result).core
            assertEquals(true, core.boolValueOrNull(gate))
            assertEquals(null, core.boolValueOrNull(extraB))

            // Explicit assumptions override pushed scope pins.
            val sat = assertIs<SatisfyResult.Sat>(
                session.satisfyUnderAssumptions(Assumptions(bools = mapOf(extraA to false)), params),
            )
            assertFalse(sat.sample.bools[extraA])
            assertEquals(1, session.depth)

            // Learned unit ¬gate survives into subsequent session queries.
            session.push(Assumptions(bools = mapOf(gate to true)))
            assertIs<SolveResult.Unsat>(session.solve(params.copy(maxDecisions = 0L)))
            session.pop()
            session.pop()
            assertEquals(0, session.depth)
        }

        // Solver.satisfyUnderAssumptions with minimizeCore = true drops irrelevant pins on BacktrackSolver too.
        val direct = BacktrackSolver(problem).satisfyUnderAssumptions(
            Assumptions(bools = mapOf(extraA to true, gate to true, extraB to true)),
            params,
            minimizeCore = true,
        )
        val minimalCore = assertIs<SatisfyResult.UnsatUnderAssumptions>(direct).core
        assertEquals(1, minimalCore.numBools)
        assertEquals(true, minimalCore.boolValueOrNull(gate))
    }

    @Test
    fun `root contradiction discovered across queries should report GloballyUnsat on later queries`() {
        // Gate 0 activates PHP(4, 3) when true, and ¬gate 0 activates a second PHP(4, 3) when false;
        // not baked-UNSAT, yet globally UNSAT once both halves are refuted.
        val pos = gatedPigeonhole(pigeons = 4, holes = 3, extraBools = 0)
        val negOffset = pos.numBoolVars
        val negClauses = pos.factors.map { factor ->
            val lits = (factor as Clause).literals
            Clause(IntArray(lits.size) { i ->
                val lit = lits[i]
                if (Lit.variable(lit) == 0) {
                    Lit.make(0, true)
                } else {
                    Lit.make(Lit.variable(lit) + negOffset - 1, Lit.isPositive(lit))
                }
            })
        }
        val extra = negOffset + pos.numBoolVars - 1
        val problem = Problem(extra + 1, 0, emptyArray(), pos.factors.toList() + negClauses).bake()
        val params = BacktrackParams(randomSeed = 0L)

        BacktrackSolver(problem).session().use { session ->
            // Query 1 refutes gate = true and learns root-valid unit `¬gate`.
            session.push(Assumptions(bools = mapOf(0 to true)))
            assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            // Query 2 propagates `¬gate` at level 0 and proves the remaining problem globally UNSAT.
            assertIs<SatisfyResult.GloballyUnsat>(session.satisfyUnderAssumptions(Assumptions.None, params))

            // Later conditioned queries report GloballyUnsat immediately with zero decisions.
            val conditioned = session.satisfyUnderAssumptions(
                Assumptions(bools = mapOf(extra to true)),
                params.copy(maxDecisions = 0L),
            )
            assertIs<SatisfyResult.GloballyUnsat>(conditioned)
        }
    }

    @Test
    fun `cancelled or budget capped query should not poison later queries on the same session`() {
        val problem = gatedPigeonhole(pigeons = 4, holes = 3, extraBools = 1).bake()
        val gate = 0
        val extra = 13
        val params = BacktrackParams(randomSeed = 0L)

        BacktrackSolver(problem).session().use { session ->
            var polls = 0
            val cancelSoon = ExecutionControl { ++polls >= 3 }
            session.push(Assumptions(bools = mapOf(gate to true)))
            val interrupted = assertIs<SolveResult.Unknown>(
                session.solve(params.copy(cancellation = cancelSoon)),
            )
            assertEquals(TerminationReason.Cancelled, interrupted.reason)

            val exhaustedBudget = assertIs<SolveResult.Unknown>(
                session.solve(params.copy(nodeBudget = NodeBudget(0L))),
            )
            assertEquals(TerminationReason.BudgetExhausted, exhaustedBudget.reason)

            // Subsequent uncancelled query on the same session succeeds cleanly.
            assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            session.push(Assumptions(bools = mapOf(extra to true)))
            val sat = assertIs<SolveResult.Sat>(session.solve(params))
            assertTrue(sat.assignment.bools[extra])
            assertFalse(sat.assignment.bools[gate])
        }
    }

    @Test
    fun `cancelled lp root initialization should not poison later queries`() {
        val problem = intProblem(
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 2),
            IntDomain(0, 2), IntDomain(0, 2),
        ).bake()
        val lpParams = BacktrackParams(
            randomSeed = 0L,
            lpPlan = LpPlan(bounding = true, warmStart = true, learn = true),
        )

        BacktrackSolver(problem).session().use { session ->
            // Poll 1 passes BacktrackSession's pre-check; poll 2 fires inside SearchSession.initialize()
            // during LP initialization without tripping CP's fixpointCancelled flag.
            var polls = 0
            val cancelAtInit = ExecutionControl { ++polls >= 2 }
            val cancelled = assertIs<SolveResult.Unknown>(
                session.solve(lpParams.copy(cancellation = cancelAtInit)),
            )
            assertEquals(TerminationReason.Cancelled, cancelled.reason)

            val sat = assertIs<SolveResult.Sat>(session.solve(lpParams))
            assertEquals(2L, sat.assignment.ints[0] + sat.assignment.ints[1])
        }
    }

    @Test
    fun `retained queries should report per query propagation work instead of cumulative totals`() {
        val problem = gatedPigeonhole(pigeons = 4, holes = 3, extraBools = 1).bake()
        val gate = 0
        val params = BacktrackParams(randomSeed = 0L)

        BacktrackSolver(problem).session().use { session ->
            session.push(Assumptions(bools = mapOf(gate to true)))
            val first = assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            session.push(Assumptions(bools = mapOf(gate to true)))
            val second = assertIs<SolveResult.Unsat>(session.solve(params))
            session.pop()

            assertTrue(first.stats.search.propagationWork.sum > 0.0)
            assertTrue(
                second.stats.search.propagationWork.sum < first.stats.search.propagationWork.sum,
                "expected second query propagation work (${second.stats.search.propagationWork.sum}) < " +
                    "first (${first.stats.search.propagationWork.sum})",
            )
        }
    }

    @Test
    fun `events of a later query should reach only the listener of that query`() {
        val problem = gatedPigeonhole(pigeons = 5, holes = 4, extraBools = 0).bake()
        val params = BacktrackParams(
            randomSeed = 0L,
            nativeSat = false,
            pbLearning = false,
            maxLearnedClauses = 1,
            lbdGlueThreshold = 1,
        )
        var firstCalls = 0
        var secondCalls = 0

        BacktrackSolver(problem).session().use { session ->
            session.push(Assumptions(bools = mapOf(0 to true)))
            session.solve(params.copy(maxDecisions = 0L, onEvent = { firstCalls++ }))
            val callsInFirstQuery = firstCalls

            session.solve(params.copy(maxDecisions = 1_000L, onEvent = { secondCalls++ }))

            assertEquals(callsInFirstQuery, firstCalls)
            assertTrue(secondCalls > 0)
        }
    }

    @Test
    fun `inprocessing work of a later query should count in the statistics of that query`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
        ).bake()
        val params = BacktrackParams(randomSeed = 0L, maxDecisions = 100L)

        BacktrackSolver(problem).session().use { session ->
            // Parity recovery scans the source clauses at the first root of every query.
            val first = assertIs<SolveResult.Sat>(session.solve(params))
            val second = assertIs<SolveResult.Sat>(session.solve(params))

            assertTrue(first.stats.search.inprocessVisits.sum > 0.0)
            assertTrue(second.stats.search.inprocessVisits.sum > 0.0)
        }
    }

    @Test
    fun `structural param changes and ownership guards should behave cleanly`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))).bake()

        BacktrackSolver(problem).session().use { session ->
            assertIs<SolveResult.Sat>(session.solve(BacktrackParams(randomSeed = 0L, variableSelector = InputOrder)))
            assertIs<SolveResult.Sat>(
                session.solve(BacktrackParams(randomSeed = 0L, variableSelector = SmallestDomain)),
            )

            val handle = assertNotNull(session.resumableSolve(BacktrackParams(randomSeed = 0L)))
            assertFailsWith<IllegalStateException> { session.reset() }
            assertFailsWith<IllegalStateException> {
                session.satisfyUnderAssumptions(Assumptions.None, BacktrackParams(randomSeed = 0L))
            }
            handle.close()

            session.reset()
            assertIs<SolveResult.Sat>(session.solve(BacktrackParams(randomSeed = 0L)))
            session.close()
            assertFailsWith<IllegalStateException> { session.reset() }
            assertFailsWith<IllegalStateException> {
                session.satisfyUnderAssumptions(Assumptions.None, BacktrackParams(randomSeed = 0L))
            }
        }
    }

    // Variable 0 is the gate; variables 1..(pigeons * holes) are p_{i, j}; trailing variables are free.
    private fun gatedPigeonhole(pigeons: Int, holes: Int, extraBools: Int): Problem {
        val gate = 0
        fun pv(pigeon: Int, hole: Int): Int = 1 + pigeon * holes + hole
        val clauses = ArrayList<Factor>()
        for (p in 0 until pigeons) {
            val lits = IntArray(holes + 1)
            lits[0] = Lit.make(gate, false)
            for (h in 0 until holes) lits[h + 1] = Lit.make(pv(p, h), true)
            clauses.add(Clause(lits))
        }
        for (h in 0 until holes) {
            for (p1 in 0 until pigeons) {
                for (p2 in p1 + 1 until pigeons) {
                    clauses.add(Clause(intArrayOf(Lit.make(pv(p1, h), false), Lit.make(pv(p2, h), false))))
                }
            }
        }
        return Problem(1 + pigeons * holes + extraBools, 0, emptyArray(), clauses)
    }
}

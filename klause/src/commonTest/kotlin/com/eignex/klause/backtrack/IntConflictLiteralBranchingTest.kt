package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.IndomainRandom
import com.eignex.klause.backtrack.selector.LastConflict
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.selector.Vsids
import com.eignex.klause.backtrack.selector.asSelector
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.ConflictAnalyzer
import com.eignex.klause.propagation.CpBranching
import com.eignex.klause.propagation.CpRestrictionDecision
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.allocAtom
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.ExplainedLearnedConflict
import com.eignex.klause.solver.search.IntConflictLiteralPool
import com.eignex.klause.solver.search.IntLiteralOpenPredicate
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchSession
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import com.eignex.klause.solver.search.Vsids as NeutralVsids

class IntConflictLiteralBranchingTest {

    @Test
    fun `active conflict bound literal should be split directly instead of random or min value`() {
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 1000), IntDomain(0, 1000)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
        val geAtom = native.explanationState.allocAtom(0, AtomKind.GE, 371L)
        val learned = ConflictAnalyzer.AnalysisResult.Learned(
            literals = intArrayOf(Lit.make(geAtom, true)),
            backjumpLevel = 0,
            lbd = 1,
            decisionLevels = intArrayOf(),
            asserting = true,
        )
        val unsat = PropagationResult.Unsat(conflictInts = intArrayOf(0), learnedClause = learned)
        var pendingConflict: PropagationResult.Unsat? = unsat
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(randomSeed = 7L, variableSelector = Vsids(), valueSelector = IndomainRandom),
            sink = null,
            nativeConflict = { pendingConflict },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())

        brancher.onConflict(SearchDecision.IntAtMost(0, 10L))
        pendingConflict = null

        val alternatives = assertNotNull(brancher.nextBranch(shared))
        assertEquals(
            listOf(SearchDecision.IntAtLeast(0, 371L), SearchDecision.IntAtMost(0, 370L)),
            alternatives,
        )
    }

    @Test
    fun `active interior equality conflict literal should split into equal and exclude value`() {
        val alternatives = singleAtomConflictBranch(AtomKind.EQ, threshold = 50L, positive = true)
        assertEquals(
            listOf(
                SearchDecision.IntEqual(0, 50L),
                SearchDecision.Theory(CpRestrictionDecision.ExcludeValue(0, 50L)),
            ),
            alternatives,
        )
    }

    @Test
    fun `active minimum edge equality conflict literal should split into bound decisions`() {
        val alternatives = singleAtomConflictBranch(AtomKind.EQ, threshold = 0L, positive = false)
        assertEquals(
            listOf(SearchDecision.IntAtLeast(0, 1L), SearchDecision.IntAtMost(0, 0L)),
            alternatives,
        )
    }

    @Test
    fun `active maximum edge equality conflict literal should split into bound decisions`() {
        val alternatives = singleAtomConflictBranch(AtomKind.EQ, threshold = 100L, positive = true)
        assertEquals(
            listOf(SearchDecision.IntAtLeast(0, 100L), SearchDecision.IntAtMost(0, 99L)),
            alternatives,
        )
    }

    @Test
    fun `stale conflict literals should fall back and restore after backtracking`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 100)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
        val boundAtom = native.explanationState.allocAtom(0, AtomKind.LE, 30L)
        val eqAtom = native.explanationState.allocAtom(0, AtomKind.EQ, 40L)
        val learned = ConflictAnalyzer.AnalysisResult.Learned(
            literals = intArrayOf(Lit.make(boundAtom, true), Lit.make(eqAtom, false)),
            backjumpLevel = 0,
            lbd = 1,
            decisionLevels = intArrayOf(),
            asserting = true,
        )
        val unsat = PropagationResult.Unsat(conflictInts = intArrayOf(0), learnedClause = learned)
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(randomSeed = 1L, variableSelector = Vsids(), valueSelector = IndomainMin),
            sink = null,
            nativeConflict = { unsat },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())
        brancher.onConflict(SearchDecision.IntAtLeast(0, 31L))

        // Narrow x to [60, 100] so both [x <= 30] and [x = 40] are decided/out-of-domain.
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtLeast(0, 60L)))
        assertEquals(
            listOf(SearchDecision.IntAtMost(0, 60L), SearchDecision.IntAtLeast(0, 61L)),
            brancher.nextBranch(shared),
        )

        // Backtrack to [0, 100]: unassign listener restores the dropped conflict literals.
        shared.popTo(0)
        val restored = assertNotNull(brancher.nextBranch(shared))
        assertTrue(
            restored == listOf(SearchDecision.IntAtMost(0, 30L), SearchDecision.IntAtLeast(0, 31L)) ||
                restored == listOf(
                    SearchDecision.IntEqual(0, 40L),
                    SearchDecision.Theory(CpRestrictionDecision.ExcludeValue(0, 40L)),
                ),
            "expected restored conflict literal after backtracking, got $restored",
        )
    }

    @Test
    fun `active integer conflict literals should compete against boolean activity in vsids`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 50)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(1))
        val leAtom = native.explanationState.allocAtom(0, AtomKind.LE, 25L)
        var pendingConflict: PropagationResult.Unsat? = null
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(randomSeed = 0L, variableSelector = Vsids(), valueSelector = IndomainMin),
            sink = null,
            nativeConflict = { pendingConflict },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())

        // Bump boolean 0 once, then bump integer literal [x <= 25] twice so the integer literal leads.
        pendingConflict = PropagationResult.Unsat(conflictBools = intArrayOf(0))
        brancher.onConflict(SearchDecision.Bool(Lit.make(0, true)))
        repeat(2) {
            pendingConflict = PropagationResult.Unsat(
                conflictInts = intArrayOf(0),
                learnedClause = ConflictAnalyzer.AnalysisResult.Learned(
                    literals = intArrayOf(Lit.make(leAtom, true)),
                    backjumpLevel = 0,
                    lbd = 1,
                    decisionLevels = intArrayOf(),
                    asserting = true,
                ),
            )
            brancher.onConflict(SearchDecision.IntAtLeast(0, 26L))
        }
        assertEquals(
            listOf(SearchDecision.IntAtMost(0, 25L), SearchDecision.IntAtLeast(0, 26L)),
            brancher.nextBranch(shared),
        )

        // Bump boolean 0 repeatedly so it overtakes the integer conflict literal.
        repeat(4) {
            pendingConflict = PropagationResult.Unsat(conflictBools = intArrayOf(0))
            brancher.onConflict(SearchDecision.Bool(Lit.make(0, true)))
        }
        val boolBranch = assertNotNull(brancher.nextBranch(shared))
        assertIs<SearchDecision.Bool>(boolBranch.first())
    }

    @Test
    fun `last conflict should branch on pending integer variable active conflict literal`() {
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 100), IntDomain(0, 100)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
        val atomVar0 = native.explanationState.allocAtom(0, AtomKind.LE, 42L)
        val atomVar1 = native.explanationState.allocAtom(1, AtomKind.LE, 77L)
        var pendingConflict: PropagationResult.Unsat? = null
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = LastConflict(Vsids()),
                valueSelector = SolutionGuided(IndomainMin),
                phaseSaving = true,
            ),
            sink = null,
            nativeConflict = { pendingConflict },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())

        // Make var 1 hotter overall, then record a conflict on var 0 so LastConflict pins pending = var 0.
        repeat(4) {
            pendingConflict = PropagationResult.Unsat(
                conflictInts = intArrayOf(1),
                learnedClause = ConflictAnalyzer.AnalysisResult.Learned(
                    literals = intArrayOf(Lit.make(atomVar1, true)),
                    backjumpLevel = 0,
                    lbd = 1,
                    decisionLevels = intArrayOf(),
                    asserting = true,
                ),
            )
            brancher.onConflict(SearchDecision.IntAtLeast(1, 78L))
        }
        pendingConflict = PropagationResult.Unsat(
            conflictInts = intArrayOf(0),
            learnedClause = ConflictAnalyzer.AnalysisResult.Learned(
                literals = intArrayOf(Lit.make(atomVar0, true)),
                backjumpLevel = 0,
                lbd = 1,
                decisionLevels = intArrayOf(),
                asserting = true,
            ),
        )
        brancher.onConflict(SearchDecision.IntAtLeast(0, 43L))

        // LastConflict selects var 0 and uses var 0's active conflict literal [x0 <= 42].
        assertEquals(
            listOf(SearchDecision.IntAtMost(0, 42L), SearchDecision.IntAtLeast(0, 43L)),
            brancher.nextBranch(shared),
        )
    }

    @Test
    fun `solution guided should orient active conflict literal polarity toward incumbent value`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 100)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
        val leAtom = native.explanationState.allocAtom(0, AtomKind.LE, 40L)
        val unsat = PropagationResult.Unsat(
            conflictInts = intArrayOf(0),
            learnedClause = ConflictAnalyzer.AnalysisResult.Learned(
                literals = intArrayOf(Lit.make(leAtom, true)),
                backjumpLevel = 0,
                lbd = 1,
                decisionLevels = intArrayOf(),
                asserting = true,
            ),
        )
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = Vsids(),
                valueSelector = SolutionGuided(IndomainMin),
                phaseSaving = true,
            ),
            sink = null,
            nativeConflict = { unsat },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())
        brancher.onConflict(SearchDecision.IntAtLeast(0, 41L))

        brancher.onSolution(Sample(booleanArrayOf(), longArrayOf(80L)))
        assertEquals(
            listOf(SearchDecision.IntAtLeast(0, 41L), SearchDecision.IntAtMost(0, 40L)),
            brancher.nextBranch(shared),
        )

        brancher.onSolution(Sample(booleanArrayOf(), longArrayOf(20L)))
        assertEquals(
            listOf(SearchDecision.IntAtMost(0, 40L), SearchDecision.IntAtLeast(0, 41L)),
            brancher.nextBranch(shared),
        )
    }

    @Test
    fun `solution phasing rephase mode should orient active conflict literal polarity without solution guided`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 100)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
        val leAtom = native.explanationState.allocAtom(0, AtomKind.LE, 40L)
        val unsat = PropagationResult.Unsat(
            conflictInts = intArrayOf(0),
            learnedClause = ConflictAnalyzer.AnalysisResult.Learned(
                literals = intArrayOf(Lit.make(leAtom, true)),
                backjumpLevel = 0,
                lbd = 1,
                decisionLevels = intArrayOf(),
                asserting = true,
            ),
        )
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = Vsids(),
                valueSelector = IndomainMin,
                targetPhasing = true,
                solutionPhasing = true,
                rephaseInterval = 1L,
            ),
            sink = null,
            nativeConflict = { unsat },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())
        brancher.onSolution(Sample(booleanArrayOf(), longArrayOf(80L)))

        // With rephaseInterval = 1, the conflict advances PhaseSaving from TARGET into SOLUTION mode, flipping the
        // asserting [x <= 40] literal's preferred branch toward the saved incumbent value 80.
        brancher.onConflict(SearchDecision.IntAtLeast(0, 41L))

        assertEquals(
            listOf(SearchDecision.IntAtLeast(0, 41L), SearchDecision.IntAtMost(0, 40L)),
            brancher.nextBranch(shared),
        )
    }

    @Test
    fun `pool compaction should deterministically retain highest activity conflict literals`() {
        fun runSequence(): List<Long> {
            val pool = IntConflictLiteralPool(numIntVars = 2, maxSlots = 6)
            for (k in 1L..10L) {
                pool.beginConflict()
                pool.bump(
                    varId = (k % 2L).toInt(),
                    isEq = false,
                    threshold = k * 10L,
                    preferFirst = true,
                    amount = k.toDouble(),
                )
            }
            val open = IntLiteralOpenPredicate { _, _, _ -> true }
            val top = pool.peekBestOpen(open)
            assertTrue(top >= 0)
            assertEquals(100L, pool.thresholdAt(top))
            val surviving = ArrayList<Long>()
            val remaining = IntLiteralOpenPredicate { _, _, t -> t !in surviving }
            while (true) {
                val slot = pool.peekBestOpen(remaining)
                if (slot < 0) break
                surviving.add(pool.thresholdAt(slot))
            }
            return surviving
        }

        val first = runSequence()
        val second = runSequence()
        assertEquals(first, second)
        assertEquals(listOf(100L, 90L, 80L, 70L), first.take(4))
    }

    @Test
    fun `reproducible seeds should yield identical decision traces under conflict literal branching`() {
        val problem = constrainedCpProblem()
        val baked = problem.bake()
        for (preset in listOf("satOptimized", "conflictDriven")) {
            val traces = List(2) {
                val recorded = ArrayList<SearchDecision>()
                val observer = object : SearchBranchAttemptObserver {
                    override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                        recorded.add(decision)
                    }
                }
                val params = when (preset) {
                    "satOptimized" -> BacktrackPresets.satOptimized(randomSeed = 42L)
                    else -> BacktrackPresets.conflictDriven(randomSeed = 42L)
                }.copy(branchObserver = observer)
                val result = BacktrackSolver(baked).solve(params)
                assertIs<SolveResult.Sat>(result)
                assertConstrainedCpValid(result.assignment)
                recorded to result.assignment.ints.toList()
            }
            assertEquals(traces[0].second, traces[1].second, "solution mismatch for $preset")
            assertEquals(traces[0].first, traces[1].first, "decision trace mismatch for $preset")
        }
    }

    @Test
    fun `boolean hotter than individual integer conflict literals should win despite aggregate integer activity`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 100)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(1))
        val atoms = listOf(10L, 20L, 30L, 40L).map { native.explanationState.allocAtom(0, AtomKind.LE, it) }
        var pendingConflict: PropagationResult.Unsat? = null
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(randomSeed = 0L, variableSelector = Vsids(), valueSelector = IndomainMin),
            sink = null,
            nativeConflict = { pendingConflict },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())

        // Four conflicts on distinct thresholds give x0 higher aggregate variable activity than b0, while each
        // individual threshold remains colder than b0 after two conflicts on b0.
        for (atom in atoms) {
            pendingConflict = PropagationResult.Unsat(
                conflictInts = intArrayOf(0),
                learnedClause = ConflictAnalyzer.AnalysisResult.Learned(
                    literals = intArrayOf(Lit.make(atom, true)),
                    backjumpLevel = 0,
                    lbd = 1,
                    decisionLevels = intArrayOf(),
                    asserting = true,
                ),
            )
            brancher.onConflict(SearchDecision.IntAtLeast(0, 50L))
        }
        repeat(2) {
            pendingConflict = PropagationResult.Unsat(conflictBools = intArrayOf(0))
            brancher.onConflict(SearchDecision.Bool(Lit.make(0, true)))
        }

        val branch = assertNotNull(brancher.nextBranch(shared))
        assertIs<SearchDecision.Bool>(branch.first())
    }

    @Test
    fun `conflict literal branching should produce valid sat witnesses`() {
        val satProblem = constrainedCpProblem()
        val satBaked = satProblem.bake()
        for (params in listOf(
            BacktrackPresets.satOptimized(randomSeed = 11L),
            BacktrackPresets.conflictDriven(randomSeed = 11L),
        )) {
            val res = BacktrackSolver(satBaked).solve(params)
            assertIs<SolveResult.Sat>(res)
            assertConstrainedCpValid(res.assignment)
        }
    }

    @Test
    fun `conflict literal branching should prove unsat by splitting active threshold literals`() {
        // Complete 3-literal contradiction over threshold 5_000 on [0, 10_000]^3: root propagation prunes nothing,
        // so search must branch, learn active threshold literals, and split at 5_000 / 5_001 to prove UNSAT within
        // a tight decision budget instead of crawling or randomly splitting wide residual domains.
        val factors = List(8) { mask ->
            val ops = Array(3) { bit -> if ((mask and (1 shl bit)) == 0) LinearOp.LE else LinearOp.GE }
            val consts = LongArray(3) { bit -> if ((mask and (1 shl bit)) == 0) 5_000L else 5_001L }
            ComparisonClause(intArrayOf(0, 1, 2), ops, consts)
        }
        val unsatProblem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 10_000) },
            factors = factors,
        )
        val unsatBaked = unsatProblem.bake()
        for (base in listOf(
            BacktrackPresets.satOptimized(randomSeed = 5L),
            BacktrackPresets.conflictDriven(randomSeed = 5L),
        )) {
            val attempts = ArrayList<SearchDecision>()
            val observer = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    attempts.add(decision)
                }
            }
            val result = BacktrackSolver(unsatBaked).solve(base.copy(maxDecisions = 40L, branchObserver = observer))
            assertIs<SolveResult.Unsat>(result)
            assertTrue(
                attempts.any {
                    (it is SearchDecision.IntAtMost && it.upper == 5_000L) ||
                        (it is SearchDecision.IntAtLeast && it.lower == 5_001L)
                },
                "expected active threshold split at 5000/5001, got $attempts",
            )
        }
    }

    @Test
    fun `conflict literal branching should prove exact optimum on cp minimization models`() {
        // Optimization model: 4 distinct values in [1, 8] with sum >= 16, minimize x0 + 2*x1 + 3*x2 + 4*x3.
        // Unique optimum is (x0=8, x1=5, x2=2, x3=1) with sum 16 and objective 8 + 10 + 6 + 4 = 28.
        val optProblem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = Array(4) { IntDomain(1, 8) },
            factors = listOf(
                AllDifferent(intArrayOf(0, 1, 2, 3)),
                Linear(intArrayOf(-1, -1, -1, -1), intArrayOf(0, 1, 2, 3), LinearOp.LE, -16),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L, 4L))
        val optBaked = optProblem.bake()
        for (params in listOf(
            BacktrackPresets.satOptimized(randomSeed = 19L),
            BacktrackPresets.conflictDriven(randomSeed = 19L),
        )) {
            val res = BacktrackSolver(optBaked).minimize(objective, params)
            assertIs<MinimizeResult.Optimal>(res)
            val x = res.sample.ints
            assertEquals(4, x.toSet().size)
            assertTrue(x.all { it in 1L..8L })
            assertTrue(x.sum() >= 16L)
            assertEquals(28.0, res.objective)
        }
    }

    @Test
    fun `interior equality conflict literal should execute exclude value branch and preserve domain bounds`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 10) },
            factors = listOf(AllDifferent(intArrayOf(0, 1))),
        )
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
        val interiorEq = native.explanationState.allocAtom(0, AtomKind.EQ, 5L)
        val unsat = PropagationResult.Unsat(
            conflictInts = intArrayOf(0),
            learnedClause = ConflictAnalyzer.AnalysisResult.Learned(
                literals = intArrayOf(Lit.make(interiorEq, false)),
                backjumpLevel = 0,
                lbd = 1,
                decisionLevels = intArrayOf(),
                asserting = true,
            ),
        )
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(randomSeed = 0L, variableSelector = Vsids(), valueSelector = IndomainMin),
            sink = null,
            nativeConflict = { unsat },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())
        brancher.onConflict(SearchDecision.IntEqual(0, 5L))

        val alternatives = assertNotNull(brancher.nextBranch(shared))
        val excludeBranch = SearchDecision.Theory(CpRestrictionDecision.ExcludeValue(0, 5L))
        assertEquals(listOf(excludeBranch, SearchDecision.IntEqual(0, 5L)), alternatives)

        assertIs<ComponentResult.Consistent>(shared.push(alternatives[0]))
        val afterExclude = native.intDomain(0)
        assertFalse(5L in afterExclude)
        assertEquals(0L, afterExclude.min)
        assertEquals(10L, afterExclude.max)

        shared.popTo(0)
        assertTrue(5L in native.intDomain(0))
        assertIs<ComponentResult.Consistent>(shared.push(alternatives[1]))
        assertEquals(5L, native.intDomain(0).min)
        assertEquals(5L, native.intDomain(0).max)
        assertFalse(5L in native.intDomain(1))
    }

    @Test
    fun `tiered vsids should keep primary booleans ahead of integer conflict literals`() {
        val problem = Problem(2, 1, arrayOf(IntDomain(0, 50)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(2))
        val leAtom = native.explanationState.allocAtom(0, AtomKind.LE, 20L)
        val unsat = PropagationResult.Unsat(
            conflictInts = intArrayOf(0),
            learnedClause = ConflictAnalyzer.AnalysisResult.Learned(
                literals = intArrayOf(Lit.make(leAtom, true)),
                backjumpLevel = 0,
                lbd = 1,
                decisionLevels = intArrayOf(),
                asserting = true,
            ),
        )
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = NeutralVsids.tiered(priorityBoolCutoff = 1).asSelector(),
                valueSelector = IndomainMin,
            ),
            sink = null,
            nativeConflict = { unsat },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())
        repeat(4) { brancher.onConflict(SearchDecision.IntAtLeast(0, 21L)) }

        // Primary Boolean 0 (below priorityBoolCutoff = 1) must be decided before the hotter integer conflict literal.
        val primary = assertNotNull(brancher.nextBranch(shared))
        assertEquals(SearchDecision.Bool(Lit.make(0, false)), primary.first())

        // Once primary Boolean 0 is fixed, the integer conflict literal beats secondary Boolean 1 by activity.
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(Lit.make(0, false))))
        assertEquals(
            listOf(SearchDecision.IntAtMost(0, 20L), SearchDecision.IntAtLeast(0, 21L)),
            brancher.nextBranch(shared),
        )
    }

    @Test
    fun `shared explained learned conflict should decode bounds from search atom registry`() {
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 100), IntDomain(0, 100)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
        // Pre-allocate an unrelated native CP atom at slot 0 so native and shared atom indices diverge.
        native.explanationState.allocAtom(1, AtomKind.LE, 99L)
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(randomSeed = 0L, variableSelector = Vsids(), valueSelector = IndomainMin),
            sink = null,
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())
        // Populate sharedSession via an initial branch query and register [x0 <= 33] in SearchAtomRegistry.
        assertNotNull(brancher.nextBranch(shared))
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtMost(0, 33L)))
        val sharedLit = assertNotNull(shared.atomLiteral(SearchDecision.IntAtMost(0, 33L)))
        shared.popTo(0)

        brancher.onLearnedConflict(
            ExplainedLearnedConflict(
                explanation = SearchExplanation(intArrayOf(sharedLit)),
                decisionLevel = 0,
                decisionLevels = intArrayOf(),
            ),
        )

        assertEquals(
            listOf(SearchDecision.IntAtMost(0, 33L), SearchDecision.IntAtLeast(0, 34L)),
            brancher.nextBranch(shared),
        )
    }

    private fun singleAtomConflictBranch(kind: AtomKind, threshold: Long, positive: Boolean): List<SearchDecision> {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 100)), emptyList())
        val native = PropagationSession(problem)
        val cp = CpSearchComponent(native, branching = CpBranching.None)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
        val atom = native.explanationState.allocAtom(0, kind, threshold)
        val unsat = PropagationResult.Unsat(
            conflictInts = intArrayOf(0),
            learnedClause = ConflictAnalyzer.AnalysisResult.Learned(
                literals = intArrayOf(Lit.make(atom, positive)),
                backjumpLevel = 0,
                lbd = 1,
                decisionLevels = intArrayOf(),
                asserting = true,
            ),
        )
        val brancher = BacktrackBrancher(
            native,
            BacktrackParams(randomSeed = 3L, variableSelector = Vsids(), valueSelector = IndomainRandom),
            sink = null,
            nativeConflict = { unsat },
        )
        assertIs<ComponentResult.Consistent>(shared.initialize())
        brancher.onConflict(SearchDecision.IntAtMost(0, 10L))
        return assertNotNull(brancher.nextBranch(shared))
    }

    private fun constrainedCpProblem(): Problem = Problem(
        numBoolVars = 2,
        numIntVars = 6,
        intDomains = Array(6) { IntDomain(0, 20) },
        factors = listOf(
            AllDifferent(intArrayOf(0, 1, 2, 3, 4, 5)),
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 30),
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(2, 3, 4, 5), LinearOp.EQ, 46),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, -3),
            Linear(intArrayOf(1, -1), intArrayOf(4, 5), LinearOp.LE, -4),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
        ),
    )

    private fun assertConstrainedCpValid(sample: Sample) {
        val x = sample.ints
        val b = sample.bools
        assertEquals(6, x.toSet().size)
        assertTrue(x.all { it in 0L..20L })
        assertEquals(30L, x[0] + x[1] + x[2] + x[3])
        assertEquals(46L, x[2] + x[3] + x[4] + x[5])
        assertTrue(x[0] - x[1] <= -3L)
        assertTrue(x[4] - x[5] <= -4L)
        assertTrue(b[0] || b[1])
    }
}

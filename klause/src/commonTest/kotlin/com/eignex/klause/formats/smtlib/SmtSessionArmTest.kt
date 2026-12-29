package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.rationalSample
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.assertSatisfaction
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.linear.OpenPortfolio
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.ExecutionSetting
import com.eignex.klause.solver.source.SourceColumns
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourcePool
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SmtSessionArmTest {
    @Test
    fun `a session model should become a checked witness of the lowered problem`() {
        val problem = admitAssertions(
            "p", "(>= x 3)", "(=> p (<= x 3))", "(= y (+ (to_real x) 0.5))", bools = "p", ints = "x", reals = "y",
        )

        val witness = assertIs<OpenTheoryResult.Sat>(problem.solveBySession()).assignment

        assertTrue(witness.boolValue(problem.boolVarNames.getValue("p")))
        assertEquals("3", witness.intValue(problem.intVarNames.getValue("x")))
        assertEquals("7/2", witness.realValue(problem.realVarNames.getValue("y")))
    }

    @Test
    fun `a refutation by the session should refute the lowered problem`() {
        val problem = admitAssertions("(> x y)", "(> y z)", "(> z x)", ints = "x y z")

        assertIs<OpenTheoryResult.Unsat>(problem.solveBySession())
    }

    @Test
    fun `columns the lowering introduced should be completed around a session model`() {
        val problem = admitAssertions(
            "(not p)", "(= (mod x 7) 3)", "(= (ite p x (div x 2)) 12)", bools = "p", ints = "x",
        )
        assertTrue(problem.model.numIntVars > problem.intVarNames.size)

        val witness = assertIs<OpenTheoryResult.Sat>(problem.solveBySession()).assignment

        assertEquals("24", witness.intValue(problem.intVarNames.getValue("x")))
    }

    @Test
    fun `a script outside the session fragment should leave the arm without a verdict`() {
        assertIs<OpenTheoryResult.Unknown>(admitSmt(UNSUPPORTED_SCRIPT).solveBySession())
    }

    @Test
    fun `a solve whose session declines should still answer`() {
        val problem = admitSmt(UNSUPPORTED_SCRIPT)

        val plain = assertIs<OpenTheoryResult.Sat>(problem.solveMixed(sourceArm = false))
        val withArm = assertIs<OpenTheoryResult.Sat>(problem.solveMixed(sourceArm = true))

        assertEquals(plain.stats.portfolio.arms.size + 1, withArm.stats.portfolio.arms.size)
    }

    @Test
    fun `a script whose caller bounds its columns should seat no session`() {
        val bounds = BoundsOverride<SemanticRational>(lower = BoundOverride.Value(SemanticRational.ofLong(-1L)))
        val script = "(declare-const x Real) (assert (<= x 1.0)) (minimize x) (check-sat)"

        val bounded = admitSmt(script, semanticOverrides = SemanticOverrides(undeclaredReals = bounds))

        assertTrue(bounded.source.solveArms.isEmpty())
        assertFalse(admitSmt(script).source.solveArms.isEmpty())
    }

    @Test
    fun `a point no completion extends should be withheld`() {
        val search = sevenArm(SourceCompletion.Withheld)

        assertIs<SolveResult.Unknown>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
    }

    @Test
    fun `a stopped completion should be taken up by the next slice`() {
        val sample = rationalSample(BooleanArray(0), listOf(bigIntOf(7)), emptyList())
        val search = sevenArm(SourceCompletion.Stopped, SourceCompletion.Completed(sample))

        assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
        val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

        assertSame(sample, assertIs<SolveResult.Sat>(result).assignment)
    }

    @Test
    fun `a slice should end between the commands of a script and the next should go on from there`() {
        val problem = admitAssertions("(> x y)", "(> y z)", "(> z x)", ints = "x y z")
        val search = problem.source.solveArms.first().open(TheoryParams(), ScriptedCompletion(emptyList()))

        val slices = List(100) { search.runSlice(ExecutionControl.Never, 0L, -1L) }

        assertNull(slices.first())
        assertIs<SolveResult.Unsat>(slices.last())
    }

    @Test
    fun `a session restricted to a satisfiable block should ignore the refutation of another`() {
        val problem = admitAssertions("(> u v)", "(> v w)", "(> w u)", "(> x y)", "(>= y 5)", ints = "u v w x y")

        assertIs<OpenTheoryResult.Sat>(problem.solveBlockBySession("x"))
    }

    @Test
    fun `a session restricted to a contradictory block should refute it`() {
        val problem = admitAssertions("(> u v)", "(> v w)", "(> w u)", "(> x y)", "(>= y 5)", ints = "u v w x y")

        assertIs<OpenTheoryResult.Unsat>(problem.solveBlockBySession("u"))
    }

    @Test
    fun `the conjuncts of one conjunction should be shared out to the blocks they constrain`() {
        for (assertion in listOf(
            "(and (> x y) (and (>= y 5) (> u v)) (> v w) (> w u))",
            "(! (and (> x y) (> u v) (> v w) (> w u)) :named all)",
            "(let ((a (+ x 1)) (b v)) (and (> a y) (> u b) (let ((c (+ w 1))) (and (>= b c) (> c (+ u 1))))))",
            "(let ((both (and (> x y) (> u v)))) (and both (> v w) (> w u)))",
        )) {
            val problem = admitAssertions(assertion, ints = "u v w x y")

            assertIs<OpenTheoryResult.Unsat>(problem.solveBlockBySession("u"), assertion)
        }
    }

    @Test
    fun `a conjunction named outside a let that hides its constants should keep its meaning`() {
        val problem = admitAssertions(
            "(> u v)", "(let ((both (and (> x y) (> u v)))) (let ((u v) (v u)) both))", ints = "u v x y",
        )

        assertIs<OpenTheoryResult.Sat>(problem.solveBlockBySession("u"))
    }

    @Test
    fun `a definition parameter should not count as the constant it hides`() {
        val problem = admitSmt(
            "(declare-const u Int) (declare-const v Int) (declare-const x Int) (declare-const y Int) " +
                "(define-fun above ((x Int) (y Int)) Bool (> x y)) " +
                "(assert (above u v)) (assert (above v u)) (assert (above x y))",
        )

        assertIs<OpenTheoryResult.Unsat>(problem.solveBlockBySession("u"))
    }

    @Test
    fun `a restricted session should name columns by their place in the block`() {
        val problem = admitAssertions("(= x 7)", "(= y 9)", ints = "x y")
        val block = SourceColumns(IntArray(0), intArrayOf(problem.intVarNames.getValue("y")), IntArray(0))
        val completion = ScriptedCompletion(listOf(SourceCompletion.Withheld))

        val arm = problem.source.solveArms.first().restrictedTo(listOf(block), ExecutionControl.Never).single()
        assertNotNull(arm).decide(completion)

        assertEquals(mapOf(0 to bigIntOf(9)), completion.asked?.ints)
    }

    @Test
    fun `a slice of a session should be priced like one of the other searches`() {
        val problem = admitAssertions("(> x y)", "(> y z)", "(> z x)", ints = "x y z")
        val search = problem.source.solveArms.first().open(TheoryParams(), ScriptedCompletion(emptyList()))

        assertIs<SolveResult.Unsat>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L))
    }

    @Test
    fun `the turn of one block should not pay for the size of the others`() {
        val polls = listOf(1, 100).map { size ->
            val others = List(size) { "x$it" }
            val problem = admitAssertions(
                "(> u v)", "(> v u)", *others.map { "(>= $it 5)" }.toTypedArray(),
                ints = "u v ${others.joinToString(" ")}",
            )
            val columns = intArrayOf(problem.intVarNames.getValue("u"), problem.intVarNames.getValue("v"))
            val block = SourceColumns(IntArray(0), columns, IntArray(0))
            val arm = problem.source.solveArms.first().restrictedTo(listOf(block), ExecutionControl.Never).single()
            var count = 0
            val turn = ExecutionControl {
                count++
                false
            }

            assertIs<SolveResult.Unsat>(
                assertNotNull(arm).open(TheoryParams(), ScriptedCompletion(emptyList()))
                    .runSlice(turn, Long.MAX_VALUE, -1L),
            )
            count
        }

        assertEquals(polls.first(), polls.last())
    }

    @Test
    fun `a session model should give every bit of a bit vector constant its place in the word`() {
        val problem = admitSmt("(declare-const x (_ BitVec 4)) (assert (= x #b0011))")
        val completion = ScriptedCompletion(listOf(SourceCompletion.Withheld))

        problem.source.solveArms.first().decide(completion)

        val bits = assertNotNull(completion.asked).bools
        val model = problem.reconstructModel({ bits.getValue(it) }, { error("no integer") }, { error("no real") })
        assertEquals(SmtValue.BitVector("0011"), model.values.single().second)
    }

    @Test
    fun `a restricted session should name the bits of a word by their place in the block`() {
        val problem = admitSmt(
            "(declare-const x (_ BitVec 2)) (declare-const y (_ BitVec 2)) (assert (= x #b01)) (assert (= y #b10))",
        )
        val (low, high) = problem.bitColumns("y")
        val completion = ScriptedCompletion(listOf(SourceCompletion.Withheld))

        assertNotNull(problem.armsOf(intArrayOf(high, low)).single()).decide(completion)

        assertEquals(mapOf(0 to true, 1 to false), completion.asked?.bools)
    }

    @Test
    fun `a word shared by two blocks should not keep its conjuncts from the block of another word`() {
        val problem = admitSmt(
            "(declare-const x (_ BitVec 2)) (declare-const y (_ BitVec 1)) (declare-const z (_ BitVec 1)) " +
                "(assert (= ((_ extract 0 0) x) y)) (assert (distinct ((_ extract 0 0) x) y)) " +
                "(assert (= ((_ extract 1 1) x) z))",
        )
        val (low, high) = problem.bitColumns("x")
        val arms = problem.armsOf(problem.bitColumns("y") + low, problem.bitColumns("z") + high)

        assertIs<SolveResult.Unsat>(assertNotNull(arms.first()).decide(ScriptedCompletion(emptyList())))
    }

    @Test
    fun `each independent block of a solve should run a session of its own`() {
        val problem = admitAssertions("(> x y)", "(>= y 5)", "(> u v)", "(>= v 5)", ints = "u v x y")

        val plain = assertIs<OpenTheoryResult.Sat>(problem.solveMixed(sourceArm = false))
        val withArms = assertIs<OpenTheoryResult.Sat>(problem.solveMixed(sourceArm = true))

        assertEquals(plain.stats.portfolio.arms.size + 2, withArms.stats.portfolio.arms.size)
    }

    @Test
    fun `an arm should decline an objective its script does not state`() {
        val problem = admitSmt("(declare-const x Int) (assert (>= x 3)) (maximize (* 2 x))")
        val arm = problem.source.solveArms.first()

        val stated = assertNotNull(problem.objective).toLinearObjective()
        assertTrue(arm.asksFor(stated, quadratic = null, maximize = true))
        assertFalse(arm.asksFor(stated, quadratic = null, maximize = false))
        assertFalse(arm.asksFor(stated.copy(constant = 1L), quadratic = null, maximize = true))
    }

    @Test
    fun `an optimal assignment of the pool should end a minimization without a sample`() {
        val pooled = rationalSample(BooleanArray(0), listOf(bigIntOf(3)), emptyList())

        val (result, incumbents) = minimizeFromThree(pooled)

        assertEquals(TerminationReason.SearchExhausted, assertIs<MinimizeResult.Unknown>(result).reason)
        assertTrue(incumbents.isEmpty())
    }

    @Test
    fun `a completed model that nothing undercuts should be the optimum`() {
        val sample = rationalSample(BooleanArray(0), listOf(bigIntOf(3)), emptyList())

        val (result, incumbents) = minimizeFromThree(standing = null, SourceCompletion.Completed(sample))

        assertSame(sample, assertIs<MinimizeResult.Optimal>(result).sample)
        assertSame(sample, incumbents.single())
    }

    @Test
    fun `an optimal model without a completion should prove no optimum`() {
        val problem = admitSmt("(declare-const x Int) (assert (= x 7)) (minimize x)")
        val pool = SourcePool(standing = { null }, costOf = { null }, reportedValueOf = { 0.0 })

        val result = problem.source.solveArms.first()
            .minimize(TheoryParams(), ScriptedCompletion(listOf(SourceCompletion.Withheld)), pool)
            .runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { }

        assertNotEquals(TerminationReason.SearchExhausted, assertIs<MinimizeResult.Unknown>(result).reason)
    }

    @Test
    fun `a session alone should settle the objective of an open problem`() {
        for ((assertions, conclusion) in listOf(
            "(assert (or (>= x 5) (= x 3)))" to OpenTheoryOptimum.Optimal::class,
            "(assert (<= x 3))" to OpenTheoryOptimum.Unbounded::class,
            "(assert (> x y)) (assert (> y x))" to OpenTheoryOptimum.Infeasible::class,
        )) {
            val problem = admitSmt("(declare-const x Int) (declare-const y Int) $assertions (minimize x)")

            assertEquals(conclusion, problem.minimizeBySession().first::class, assertions)
        }
    }

    @Test
    fun `a session model should give the results of functions at its constants`() {
        for (objective in listOf("(f x)", "(* x (f x))")) {
            val problem = admitSmt(
                "(declare-fun f (Int) Int) (declare-const x Int) (assert (= x 3)) (assert (= (f x) 4)) " +
                    "(assert (= (f (f x)) 9)) (minimize $objective)",
            )
            val completion = ScriptedCompletion(listOf(SourceCompletion.Withheld))

            problem.source.solveArms.first().decide(completion)

            val point = assertNotNull(completion.asked)
            val results = problem.applicationColumns().getValue("f").map { point.ints[Term.intVar(it.result)] }
            assertEquals(setOf<BigInt?>(bigIntOf(4), bigIntOf(9)), results.toSet(), objective)
        }
    }

    @Test
    fun `a session alone should settle an objective over a function`() {
        val problem = admitSmt(
            "(declare-fun f (Int) Int) (declare-const x Int) (assert (<= 0 x 3)) (assert (<= 0 (f x) 9)) " +
                "(minimize (- (f x)))",
        )

        val optimum = assertIs<OpenTheoryOptimum.Optimal>(problem.minimizeBySession().first)
        assertEquals(BigFraction.ofLong(-9L), optimum.value)
    }

    @Test
    fun `a limit no solution reaches should be published without an optimum`() {
        val problem = admitSmt("(declare-const x Real) (assert (> x 3.0)) (minimize x)")

        val (optimum, limit) = problem.minimizeBySession()

        assertIs<OpenTheoryOptimum.Bounded>(optimum)
        assertEquals(BigFraction.ofLong(3L), limit)
    }

    @Test
    fun `an open minimization should run the session beside its engines`() {
        val problem = admitSmt("(declare-const x Int) (assert (or (>= x 5) (= x 3))) (minimize x)")
        val invocation = prepareSource(
            problem.source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, problem.objective?.toLinearObjective(),
        )

        val (plain, withArm) = listOf(false, true).map { sourceArm ->
            val options = ExecutionOptions(ExecutionOption.sourceArm(sourceArm))
            val execution = assertLinear(
                SourceSetup.execute(SourceExecutionRequest(invocation, executionOptions = options)),
            )
            assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        }

        assertEquals(BigFraction.ofLong(3L), withArm.value)
        assertEquals(plain.stats.portfolio.arms.size + 1, withArm.stats.portfolio.arms.size)
    }

    // The arm of a script whose one integer is seven, with the outcome of each attempt to complete its model.
    private fun sevenArm(vararg completions: SourceCompletion) =
        admitAssertions("(= x 7)", ints = "x").source.solveArms.first()
            .open(TheoryParams(), ScriptedCompletion(completions.asList()))

    private fun SourceSolveArm.decide(
        completion: SourcePointCompletion,
        params: TheoryParams = TheoryParams(),
    ): SolveResult? = open(params, completion).runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

    // The arms restricted to blocks of Boolean columns.
    private fun SmtLibProblem.armsOf(vararg blocks: IntArray): List<SourceSolveArm?> =
        source.solveArms.first().restrictedTo(
            blocks.map { SourceColumns(it, IntArray(0), IntArray(0)) },
            ExecutionControl.Never,
        )

    // The columns of a bit-vector constant, the least significant bit first.
    private fun SmtLibProblem.bitColumns(constant: String): IntArray {
        val binding = sourceBindings.single { it.declaration.name == constant }
        val names = assertIs<SmtReconstruction.Bits>(binding.reconstruction).names
        return IntArray(names.size) { encodingBoolVarNames.getValue(names[it]) }
    }

    private class ScriptedCompletion(outcomes: List<SourceCompletion>) : SourcePointCompletion {
        private val remaining = ArrayDeque(outcomes)
        var asked: SourcePoint? = null
            private set
        override val work: Long get() = 0L
        override fun complete(point: SourcePoint, stop: ExecutionControl): SourceCompletion {
            asked = point
            return remaining.removeFirst()
        }
        override fun close() = Unit
    }

    // A portfolio with neither the theory nor local search, so any verdict is the session's.
    private fun Problem.solveBy(arms: List<SourceSolveArm>): OpenTheoryResult = OpenPortfolio(
        this,
        request = null,
        theoryParams = TheoryParams(),
        localSearchArms = 0,
        preparedSource = OpenTheoryRequest(this).preparedPlan,
        sourceArms = arms,
    ).solve(ExecutionControl.Never)

    private fun SmtLibProblem.solveBySession(): OpenTheoryResult = model.solveBy(source.solveArms.take(1))

    // Solves the independent block that holds an integer constant by the session restricted to it.
    private fun SmtLibProblem.solveBlockBySession(constant: String): OpenTheoryResult {
        val layout = OpenTheoryRequest(model).componentPlan.factorProjections.independentLayout(ExecutionControl.Never)
        val blocks = assertNotNull(layout.selection.projectBlocks(layout.groups, ExecutionControl.Never))
        val arms = source.solveArms.first().restrictedTo(
            blocks.map { SourceColumns(it.bools, it.ints, it.reals) },
            ExecutionControl.Never,
        )
        val index = blocks.indexOfFirst { intVarNames.getValue(constant) in it.ints }
        return blocks[index].selection.problem.solveBy(listOfNotNull(arms[index]))
    }

    // Minimizes an integer of at least three from a pool that holds [standing], with the incumbents in their order.
    private fun minimizeFromThree(
        standing: Sample?,
        vararg completions: SourceCompletion,
    ): Pair<MinimizeResult?, List<Sample>> {
        val problem = admitSmt("(declare-const x Int) (assert (>= x 3)) (minimize x)")
        val pool = SourcePool(
            standing = { standing },
            costOf = { BigFraction.ofLong(it.intValue(0)) },
            reportedValueOf = { it.intValue(0).toDouble() },
        )
        val incumbents = ArrayList<Sample>()
        val result = problem.source.solveArms.first()
            .minimize(TheoryParams(), ScriptedCompletion(completions.asList()), pool)
            .runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { incumbents += it.sample }
        return result to incumbents
    }

    // The optimum a portfolio with no other arm reports, and the limit it proved.
    private fun SmtLibProblem.minimizeBySession(): Pair<OpenTheoryOptimum, BigFraction?> {
        val stated = assertNotNull(objective).toLinearObjective()
        val portfolio = OpenPortfolio(
            model,
            request = null,
            theoryParams = TheoryParams(),
            localSearchArms = 0,
            preparedSource = OpenTheoryRequest(model, stated).preparedPlan,
            sourceArms = source.solveArms,
        )
        return portfolio.minimize(stated, minimizer = null, ExecutionControl.Never) to portfolio.provedLimit
    }

    private fun SmtLibProblem.solveMixed(sourceArm: Boolean): OpenTheoryResult =
        solveMixed(ExecutionOption.sourceArm(sourceArm))

    private fun SmtLibProblem.solveMixed(vararg settings: ExecutionSetting<*>): OpenTheoryResult = assertSatisfaction(
        SourceSetup.execute(
            SourceExecutionRequest(
                prepareSource(source, engine = FiniteEngine.MIXED),
                executionOptions = ExecutionOptions(*settings),
            ),
        ),
    )
}

// The session does not instantiate sort parameters.
private const val UNSUPPORTED_SCRIPT = "(declare-sort-parameter A) (declare-const x Int) (declare-const y Int) " +
    "(assert (> x y)) (assert (>= y 5)) (check-sat)"

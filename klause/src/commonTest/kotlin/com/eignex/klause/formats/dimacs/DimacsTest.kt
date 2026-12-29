package com.eignex.klause.formats.dimacs

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.count.ExactCountConfig
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.sourceProofContext
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.execution.SourceFiniteOptions
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.execution.assertRefuted
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.objective.ScopedObjective
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.perCharSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DimacsTest {

    private fun prepareCnf(text: String): Problem {
        val ready = assertIs<DeferredSourceOutcome.Ready>(
            Dimacs.parse(text).prepare(KlauseConfig.current.problemSettings()),
        )
        return assertIs<Problem>(ready.attachment.originalSource)
    }

    private fun prepareWcnf(text: String): WeightedClauseSource {
        val ready = assertIs<DeferredSourceOutcome.Ready>(
            Dimacs.parseWcnf(text).prepare(KlauseConfig.current.problemSettings()),
        )
        return requireNotNull(ready.attachment.weightedClauses)
    }

    @Test
    fun `cnf parsing should accept multi line clauses and comments`() {
        val text = """
            c first comment
            % alt comment
            p cnf 2 2
            1 2
            0
            -1 -2 0
        """.trimIndent()
        val problem = prepareCnf(text)
        assertEquals(2, problem.numBoolVars)
        assertEquals(2, problem.factors.size)
    }

    @Test
    fun `malformed cnf input should be rejected`() {
        val malformed = listOf(
            "1 2 3 0\n",
            "p cnf 2 1\n1 2 3 0\n",
        )
        for (text in malformed) assertFails(text) { Dimacs.parse(text) }
    }

    @Test
    fun `a header whose clause count differs from the body should be rejected`() {
        assertFailsWith<DimacsFormatException> { Dimacs.parse("p cnf 2 2\n1 0\n") }
        Dimacs.parse("p cnf 2 1\n1 0\n")
    }

    @Test
    fun `cnf parsing should ignore a trailing percent block`() {
        val text = """
            p cnf 2 1
            1 -2 0
            %
            0
        """.trimIndent()
        val problem = prepareCnf(text)
        assertEquals(1, problem.factors.size)
    }

    @Test
    fun `a pre-header percent comment should not suppress a following empty cnf clause`() {
        val inputs = listOf(
            """
            % pre-header comment
            p cnf 1 1
            0
            """.trimIndent(),
            """
            % pre-header comment
            p cnf 1 1
            0
            %
            0
            """.trimIndent(),
        )
        for (text in inputs) {
            val doc = Dimacs.parse(text)

            assertTrue(doc.triviallyUnsat, text)
            assertEquals(1, doc.numBoolVars, text)
            assertTrue(doc.clauses.isEmpty(), text)
        }
    }

    @Test
    fun `a cnf trailer after percent should not close an unterminated clause`() {
        val text = """
            p cnf 1 1
            1
            %
            0
        """.trimIndent()

        assertFailsWith<DimacsFormatException> { Dimacs.parse(text) }
    }

    @Test
    fun `a late or repeated wcnf header should be rejected`() {
        val malformed = listOf(
            """
            1 2 0
            p wcnf 1 1 10
            """.trimIndent(),
            """
            h 1 0
            p wcnf 1 1 10
            """.trimIndent(),
            """
            p wcnf 1 1 10
            1 1 0
            p wcnf 1 1 10
            """.trimIndent(),
        )
        for (text in malformed) {
            assertFailsWith<DimacsFormatException>(text) { Dimacs.parseWcnf(text) }
        }
    }

    @Test
    fun `wcnf parsing should accept pre-header percent comments and a trailing percent block`() {
        val inputs = listOf(
            """
            % pre-header comment
            p wcnf 2 1 10
            10 1 2 0
            %
            0
            """.trimIndent(),
            """
            % pre-header comment
            h 1 2 0
            %
            0
            """.trimIndent(),
        )
        for (text in inputs) {
            val w = prepareWcnf(text)

            assertEquals(2, w.numOriginalBoolVars, text)
            assertEquals(1, w.problem.factors.size, text)
        }
    }

    @Test
    fun `old wcnf format with top weight should parse`() {
        val text = """
            c sample wcnf
            p wcnf 3 3 10
            10 1 2 0
            1 -1 0
            2 -2 0
        """.trimIndent()
        val w = prepareWcnf(text)
        assertEquals(3, w.numOriginalBoolVars)
        assertEquals(2, w.problem.numBoolVars)
        assertEquals(2, w.numSoftClauses)
        assertIs<PropagationResult.Unsat>(
            w.problem.propagate(Assumptions(bools = mapOf(0 to false, 1 to false))),
        )
        val assignment = com.eignex.klause.solution.Sample(booleanArrayOf(true, true, false), longArrayOf())
        assertEquals(BigFraction.of(3L, 1L), w.evaluateCost(assignment))
    }

    @Test
    fun `old wcnf without top should treat the max-weight clause as hard`() {
        val text = """
            p wcnf 3 2
            9223372036854775807 1 2 0
            1 -1 0
        """.trimIndent()
        val w = prepareWcnf(text)
        assertEquals(3, w.numOriginalBoolVars)
        assertEquals(2, w.problem.numBoolVars)
        assertEquals(1, w.problem.factors.size)
        assertEquals(1, w.numSoftClauses)
    }

    @Test
    fun `wcnf should reject malformed clause syntax`() {
        val malformed = listOf(
            "p wcnf 2 1\n1 -1 0 99\n",
            "p wcnf 2 1\n1 -1 -2\n",
        )
        for (text in malformed) assertFails(text) { Dimacs.parseWcnf(text) }
    }

    @Test
    fun `wcnf should validate the declared clause count`() {
        assertFailsWith<DimacsFormatException> { Dimacs.parseWcnf("p wcnf 1 2 10\n1 1 0\n") }
        Dimacs.parseWcnf("p wcnf 1 1 10\n1 1 0\n")
    }

    @Test
    fun `new maxsat format with h prefix should parse`() {
        val text = """
            h 1 2 0
            5 -1 0
            3 -2 0
        """.trimIndent()
        val w = prepareWcnf(text)
        assertEquals(2, w.numOriginalBoolVars)
        assertEquals(2, w.problem.numBoolVars)
        assertIs<PropagationResult.Unsat>(
            w.problem.propagate(Assumptions(bools = mapOf(0 to false, 1 to false))),
        )
        val bothTrue = com.eignex.klause.solution.Sample(booleanArrayOf(true, true), longArrayOf())
        assertEquals(BigFraction.of(8L, 1L), w.evaluateCost(bothTrue))
    }

    @Test
    fun `an empty soft clause should become a fixed objective cost`() {
        val w = prepareWcnf("h 1 0\n4 0\n2 -1 0\n")
        assertEquals(1, w.numOriginalBoolVars)
        assertEquals(4L, w.fixedCost)
        val x1True = com.eignex.klause.solution.Sample(booleanArrayOf(true), longArrayOf())
        assertEquals(BigFraction.of(6L, 1L), w.evaluateCost(x1True))
    }

    @Test
    fun `empty soft clauses should preserve the largest representable fixed cost`() {
        val w = Dimacs.parseWcnf("4611686018427387904 0\n4611686018427387903 0\n")

        assertEquals(Long.MAX_VALUE, w.fixedCost)
    }

    @Test
    fun `overflowing empty soft clause costs should be rejected`() {
        assertFailsWith<DimacsFormatException> {
            Dimacs.parseWcnf("4611686018427387904 0\n4611686018427387904 0\n")
        }
        Dimacs.parseWcnf("4611686018427387904 0\n4611686018427387903 0\n")
    }

    @Test
    fun `headerless wcnf should reject a literal whose magnitude exceeds the index range`() {
        assertFailsWith<DimacsFormatException> { Dimacs.parseWcnf("1 -2147483648 0\n") }
        Dimacs.parseWcnf("1 -1 0\n")
    }

    @Test
    fun `a zero-weight soft clause should be dropped`() {
        val w = prepareWcnf("h 1 0\n0 -1 0\n")
        assertEquals(1, w.numOriginalBoolVars)
        assertEquals(0, w.numSoftClauses)
        assertEquals(0L, w.fixedCost)
    }

    @Test
    fun `old wcnf should reject a literal beyond the declared variable count`() {
        assertFailsWith<DimacsFormatException> { Dimacs.parseWcnf("p wcnf 2 1 10\n10 1 3 0\n") }
        Dimacs.parseWcnf("p wcnf 2 1 10\n10 1 2 0\n")
    }

    @Test
    fun `a negative wcnf weight should be rejected`() {
        assertFailsWith<DimacsFormatException> { Dimacs.parseWcnf("p wcnf 1 1 10\n-1 1 0\n") }
        Dimacs.parseWcnf("p wcnf 1 1 10\n1 1 0\n")
    }

    @Test
    fun `a non-positive wcnf top should be rejected`() {
        assertFailsWith<DimacsFormatException> { Dimacs.parseWcnf("p wcnf 1 0 0\n") }
        Dimacs.parseWcnf("p wcnf 1 0 1\n")
    }

    @Test
    fun `an empty hard clause should refute during preparation without synthetic variables`() {
        val doc = Dimacs.parseWcnf("h 0\n2 -1 0\n")
        assertTrue(doc.triviallyUnsat)
        assertEquals(1, doc.numOriginalBoolVars)

        val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE)
        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertRefuted(result)
    }

    @Test
    fun `an empty cnf clause should refute during preparation without synthetic variables`() {
        val doc = Dimacs.parse(
            """
            p cnf 2 2
            1 2 0
            0
            """.trimIndent(),
        )
        assertTrue(doc.triviallyUnsat)
        assertEquals(2, doc.numBoolVars)

        val invocation = prepareSource(SourceAttachment(doc))
        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertRefuted(result)
    }

    @Test
    fun `parse should not depend on source chunk boundaries`() {
        val text = "c comment\r\np cnf 3 2\n1 -2 0\n2 3 0\n"
        fun shape(source: CharSource) = Dimacs.parse(source)
            .let { Triple(it.numBoolVars, it.clauses.size, it.triviallyUnsat) }
        assertEquals(shape(StringCharSource(text)), shape(perCharSource(text)))
    }

    @Test
    fun `parseWcnf should not depend on source chunk boundaries`() {
        val crlf = "\r" + "\n"
        val legacy = listOf(
            "c comment",
            "% pre-header",
            "p wcnf 3 4 10",
            "  10\t1 -2 0  ",
            "0 3 0",
            "4 0",
        ).joinToString(crlf) + "\n" + listOf("+5 -1 2 3 0", "%", "0", "").joinToString("\n")
        val modern = listOf(
            "c new format",
            "h 1 -2 3 0",
            "9223372036854775807 -3 0",
        ).joinToString(crlf) + "\n" + listOf("7 0", "0 2 0").joinToString("\n") + crlf + "h 2 3 0"
        for (text in listOf(legacy, modern)) {
            val whole = Dimacs.parseWcnf(StringCharSource(text))
            val chunked = Dimacs.parseWcnf(perCharSource(text))
            assertEquals(whole.numOriginalBoolVars, chunked.numOriginalBoolVars, text)
            assertEquals(whole.triviallyUnsat, chunked.triviallyUnsat, text)
            assertEquals(whole.fixedCost, chunked.fixedCost, text)
            assertEquals(whole.hardClauses.map { it.toList() }, chunked.hardClauses.map { it.toList() }, text)
            assertEquals(
                whole.softClauses.map { it.weight to it.literals.toList() },
                chunked.softClauses.map { it.weight to it.literals.toList() },
                text,
            )
        }
    }

    @Test
    fun `parseWcnf should reject overflowing weights and malformed tokens`() {
        val malformed = listOf(
            "9223372036854775808 1 0\n",
            "+ 1 0\n",
            "-abc 1 0\n",
            "1 2147483648 0\n",
            "1 -2147483649 0\n",
            "h 1 + 0\n",
            "h 1 - 0\n",
            "h 1 2a 0\n",
        )
        for (text in malformed) {
            assertFailsWith<DimacsFormatException>(text) { Dimacs.parseWcnf(text) }
        }
    }

    @Test
    fun `high Boolean variable ids should survive Clause linear row projection`() {
        val document = Dimacs.parse("p cnf 536870913 1\n536870913 0\n")
        val clause = Clause(document.clauses.single())

        val ref = clause.ref(0)
        assertTrue(Term.isBool(ref))
        assertEquals(Lit.make(536_870_912, true), Term.lit(ref))
    }

    @Test
    fun `cnf and wcnf should reject variable counts above the literal range`() {
        val overflow = (Int.MAX_VALUE ushr 1) + 2
        assertFailsWith<DimacsFormatException> { Dimacs.parse("p cnf $overflow 0\n") }
        assertFailsWith<DimacsFormatException> { Dimacs.parse("p cnf ${Int.MAX_VALUE} 1\n0\n") }
        assertFailsWith<DimacsFormatException> { Dimacs.parseWcnf("p wcnf $overflow 0 10\n") }
        assertFailsWith<DimacsFormatException> { Dimacs.parseWcnf("1 $overflow 0\n") }
    }

    @Test
    fun `an empty clause at the maximum variable count should refute without overflow`() {
        val maxVars = (Int.MAX_VALUE ushr 1) + 1
        val doc = Dimacs.parse("p cnf $maxVars 1\n0\n")

        val outcome = doc.prepare(KlauseConfig.current.problemSettings())

        assertIs<DeferredSourceOutcome.Refuted>(outcome)
    }

    @Test
    fun `a headerless weighted unit should retain its source number through optimization`() {
        val weighted = prepareWcnf("1 100000000 0\n")
        assertEquals(1, weighted.problem.numBoolVars)
        val invocation = prepareSource(SourceAttachment(weighted), ExecutionOperation.OPTIMIZE)

        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val sample = assertNotNull(assertIs<FiniteSolveOutcome.Completed>(solved.outcome).bestSample)

        assertEquals(100_000_000, sample.numBoolVars)
        assertTrue(sample.boolValue(99_999_999))
        assertEquals(BigFraction.ZERO, weighted.evaluateCost(sample))
    }

    @Test
    fun `a sparse projected count should include only distinct unpinned gaps`() {
        val problem = prepareCnf("p cnf 100000000 1\n100000000 0\n")
        assertEquals(1, problem.numBoolVars)
        val projection = ExactCountConfig(samplingSet = intArrayOf(2, 2, 3, 10, 99_999_999))

        BacktrackSolver(problem.bake()).session().use { session ->
            session.push(Assumptions.None.withBool(10, true))
            val count = session.exactCount(projection).last()

            assertTrue(count.exact)
            assertEquals(4L, count.estimate)
        }
    }

    @Test
    fun `a sparse CNF should count and enumerate the same free coordinates under pins`() {
        val problem = prepareCnf("p cnf 5 1\n1 5 0\n")
        assertEquals(2, problem.numBoolVars)
        val pins = Assumptions.None.withBool(4, false).withBool(2, true)

        BacktrackSolver(problem.bake()).session().use { session ->
            session.push(pins)
            val count = session.exactCount().last()
            val samples = session.enumerate(BacktrackParams()).toSet()

            assertTrue(count.exact)
            assertEquals(4L, count.estimate)
            assertEquals(count.estimate, samples.size.toLong())
            assertTrue(samples.all { it.boolValue(0) && it.boolValue(2) && !it.boolValue(4) })
        }
    }

    @Test
    fun `a sparse count outside the signed range should keep an unbounded interval`() {
        val problem = prepareCnf("p cnf 1073741824 1\n1073741824 0\n")
        assertEquals(1, problem.numBoolVars)

        val count = BacktrackSolver(problem.bake()).exactCount().last()

        assertEquals(false, count.exact)
        assertEquals(Long.MAX_VALUE, count.lower)
        assertEquals(Long.MAX_VALUE, count.upper)
    }

    @Test
    fun `a guarded weighted objective should charge pinned source literals and preserve a pinned gap`() {
        val document = Dimacs.parseWcnf(
            """
            p wcnf 8 2 10
            2 8 0
            3 -2 0
            """.trimIndent(),
        )
        val invocation = prepareSource(SourceAttachment(document), ExecutionOperation.OPTIMIZE)
        assertEquals(4, invocation.finiteProblem.numBoolVars)
        val pins = Assumptions.None.withBool(7, false).withBool(3, true)
        val controls = SourceFiniteControls.Backtrack(BacktrackParams(assumptions = pins))
        val request = SourceExecutionRequest(invocation, finiteRequest = { FiniteSolveRequest(it, controls) })

        val solved = assertFinite(SourceSetup.execute(request))
        val sample = assertNotNull(assertIs<FiniteSolveOutcome.Completed>(solved.outcome).bestSample)

        assertEquals(8, sample.numBoolVars)
        assertTrue(sample.boolValue(3))
        assertEquals(false, sample.boolValue(7))
        assertEquals(BigFraction.of(2L, 1L), assertNotNull(invocation.exactObjectiveValue)(sample))
    }

    @Test
    fun `a source enumeration cap should count each distinct gap assignment`() {
        val document = Dimacs.parse("p cnf 100000000 1\n100000000 0\n")
        val ready = assertIs<DeferredSourceOutcome.Ready>(document.prepare(KlauseConfig.current.problemSettings()))
        assertEquals(1, assertIs<Problem>(ready.attachment.originalSource).numBoolVars)
        val invocation = prepareSource(ready.attachment, ExecutionOperation.ENUMERATE)
        val request = SourceExecutionRequest(invocation, ExecutionOptions(), SourceFiniteOptions(solutionCap = 3))
        val samples = mutableSetOf<Sample>()
        val callbacks = SourceExecutionCallbacks(FiniteSolveCallbacks({ samples += it }, {}))

        val solved = assertFinite(SourceSetup.execute(request, callbacks))

        assertEquals(3L, assertIs<FiniteSolveOutcome.Completed>(solved.outcome).solutions)
        assertEquals(3, samples.size)
        assertTrue(samples.all { it.boolValue(99_999_999) })
    }

    @Test
    fun `copying settings should preserve the free declarations of a sparse model`() {
        val problem = prepareCnf("p cnf 5 1\n5 0\n")
        val copy = problem.withSettings(problem.settings)

        val count = BacktrackSolver(copy.bake()).exactCount().last()

        assertEquals(16L, count.estimate)
    }

    @Test
    fun `caller weights should optimize an otherwise free source variable`() {
        val problem = prepareCnf("p cnf 3 1\n3 0\n")
        val objective = LinearObjective(longArrayOf(-1))

        val result = assertIs<MinimizeResult.Optimal>(BacktrackSolver(problem.bake()).minimize(objective))

        assertTrue(result.sample.boolValue(0))
        assertTrue(result.sample.boolValue(2))
        assertEquals(-1.0, result.objective)
        assertEquals(result.objective, objective.evaluate(result.sample))
    }

    @Test
    fun `a scoped score should search only the source ids it adds to sparse constraints`() {
        val problem = prepareCnf("p cnf 100000000 1\n100000000 0\n")
        val objective = object : ScopedObjective {
            override val support = ObjectiveSupport(intArrayOf(81, 99_999_999))
            override fun evaluate(sample: Sample): Double =
                if (sample.boolValue(81) && sample.boolValue(99_999_999)) -2.0 else 0.0
        }

        val result = assertIs<MinimizeResult.Optimal>(BacktrackSolver(problem.bake()).minimize(objective))

        assertEquals(-2.0, result.objective)
        assertEquals(result.objective, objective.evaluate(result.sample))
    }

    @Test
    fun `an incumbent callback should see the original Boolean coordinates`() {
        val solver = BacktrackSolver(prepareCnf("p cnf 5 1\n1 5 0\n").bake())
        val objective = LinearObjective(longArrayOf(1, 0, 0, 0, 1))
        val points = mutableListOf<Sample>()
        val params = BacktrackParams(improvedSolutionSink = { point, _ -> points += point })

        val result = assertIs<MinimizeResult.Optimal>(solver.minimize(objective, params))

        assertEquals(result.sample, points.last())
    }

    @Test
    fun `a sparse model should not certify compact premises as source premises`() {
        val problem = prepareCnf("p cnf 5 1\n5 0\n")
        val scope = SourceScope(SourceRevision("sparse-cnf", "klause-ir-exact-v1"))

        assertNull(problem.sourceProofContext(scope))
    }

    @Test
    fun `a local search of an added objective variable should own the solver`() {
        val solver = LocalSearchSolver(prepareCnf("p cnf 3 1\n3 0\n").bake())
        val params = LocalSearchParams(maxInstructions = 10L)
        val objective = LinearObjective(longArrayOf(-1))

        solver.resumable(objective, params).use {
            assertFailsWith<IllegalStateException> { solver.resumableSolve(params).close() }
        }
        solver.resumableSolve(params).close()
    }
}

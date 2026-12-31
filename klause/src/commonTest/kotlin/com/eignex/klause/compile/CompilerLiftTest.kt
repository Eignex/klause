package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.smtlib.admitAssertions
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.formats.smtlib.solveSource
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.IntAbs
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntDomainSpec
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntMul
import com.eignex.klause.model.IntPower
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntScale
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.InverseChannel
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.model.SymmetricAllDifferent
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.IntHandle
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.abs
import com.eignex.klause.schema.div
import com.eignex.klause.schema.element
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.gt
import com.eignex.klause.schema.ifThenElse
import com.eignex.klause.schema.iff
import com.eignex.klause.schema.max
import com.eignex.klause.schema.min
import com.eignex.klause.schema.ne
import com.eignex.klause.schema.plus
import com.eignex.klause.schema.rem
import com.eignex.klause.schema.times
import com.eignex.klause.schema.unaryMinus
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.prepareSource
import com.eignex.skema.SchemaDef
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.parseBigInt
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CompilerLiftTest {
    @Test
    fun `channeling globals should preserve affine permutation operands`() {
        val terms = listOf(IntSum(listOf(IntRef("x"), IntLit(1))), IntRef("y"))
        for (relation in listOf(
            SymmetricAllDifferent(terms, indexOffset = 1),
            InverseChannel(terms, terms, fOffset = 1, gOffset = 1),
        )) {
            val schema = SchemaDef<SchemaEntry>(
                mapOf("x" to IntSpec(0, 1), "y" to IntSpec(1, 2), "relation" to NamedConstraint(relation)),
            )
            val compiled = schema.compile()

            val actual = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0))
                .map { sample -> listOf("x", "y").map { sample.intValue(compiled.intVarIdByName.getValue(it)) } }
                .toSet()

            assertEquals(setOf(listOf(0L, 2L), listOf(1L, 1L)), actual)
        }
    }

    @Test
    fun `materialized affine operands should preserve repeated terms`() {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())
        val x = lowering.bindIntName("x", lowering.newIntVar(IntDomain(-2, 2)))
        val expression = IntSum(listOf(IntRef("x"), IntRef("x"), IntLit(1)))

        val result = lowering.materializeIntVar(lowering.lift(expression))
        val samples = BacktrackSolver(lowering.buildProblem().bake())
            .enumerate(BacktrackParams(randomSeed = 0)).toList()

        assertEquals(5, samples.size)
        for (sample in samples) assertEquals(2 * sample.intValue(x) + 1, sample.intValue(result))
    }

    @Test
    fun `materialization should keep a constant at the signed 32 bit limit`() {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())

        val result = lowering.materializeIntVar(IntLit(Int.MIN_VALUE))

        assertEquals(IntDomain(Int.MIN_VALUE.toLong(), Int.MIN_VALUE.toLong()), lowering.intDomains[result])
    }

    @Test
    fun `a repeated quotient and remainder alias should reject inconsistent source roles`() {
        val parsed = parseFlatZinc(
            """
            var -7..-7: a; var -3..-3: b; var -4..4: q; var -4..4: both;
            constraint int_div(a,b,q); constraint int_div(a,b,both);
            constraint int_mod(a,b,both); solve satisfy;
            """.trimIndent(),
        )

        val session = PropagationSession(parsed.problem)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `repeated FlatZinc division outputs should preserve aliases across compilations`() {
        for ((a, q, r) in listOf(Triple(-7L, 2L, -1L), Triple(7L, -2L, 1L))) {
            val parsed = parseFlatZinc(
                """
                var $a..$a: a; var -3..-3: b; var -3..-3: c;
                var -4..4: q; var -4..4: r; var -4..4: qAlias; var -4..4: rAlias;
                constraint int_div(a,b,q); constraint int_eq(q,q);
                constraint int_mod(a,c,r); constraint int_div(a,c,qAlias);
                constraint int_mod(a,b,rAlias); solve satisfy;
                """.trimIndent(),
            )
            assertEquals(1, parsed.problem.factors.filterIsInstance<DivMod>().size)

            val session = PropagationSession(parsed.problem)

            assertFalse(session.isUnsatAtRoot)
            for ((name, expected) in listOf("q" to q, "qAlias" to q, "r" to r, "rAlias" to r)) {
                assertEquals(IntDomain(expected, expected), session.intDomain(parsed.intVarsByName.getValue(name)))
            }
        }
    }

    @Test
    fun `a product beyond 32 bits should keep its exact value`() {
        class S : VariableSchema() {
            val x by intVar(min = 99_999, max = 100_000)
            val y by intVar(min = 99_999, max = 100_000)
            val floor by constraint { (2 * (x * y)) gt 1_999_999_999 }
        }
        val compiled = S().compile()

        val product = compiled.problem.factors.filterIsInstance<Product>().single().result

        assertEquals(IntDomain(99_999L * 99_999L, 100_000L * 100_000L), compiled.problem.intDomainOrNull(product))
    }

    @Test
    fun `wide integer domain arithmetic should reject overflow before narrowing`() {
        val x = IntRef("x")
        val cases = listOf(
            (1L shl 32) to IntMul(x, x),
            (1L shl 62) to IntAbs(IntScale(4, x)),
            (1L shl 62) to IntAbs(IntSum(listOf(x, x, x, x))),
        )
        for ((value, expression) in cases) {
            val schema = SchemaDef<SchemaEntry>(
                mapOf(
                    "x" to IntDomainSpec(value, value),
                    "constraint" to NamedConstraint(expression eq 0),
                ),
            )

            assertFailsWith<ArithmeticException> { schema.compile() }
        }
    }

    @Test
    fun `wide integer sums should preserve cancellation before narrowing`() {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())
        for ((name, value) in listOf("x" to Long.MAX_VALUE, "y" to 1L, "z" to -Long.MAX_VALUE)) {
            lowering.bindIntName(name, lowering.newIntVar(IntDomain(value, value)))
        }
        val sum = IntSum(listOf(IntRef("x"), IntRef("y"), IntRef("z")))

        val domain = lowering.domainOf(affine(lowering.lift(sum)))

        assertEquals(IntDomain(1, 1), domain)
    }

    @Test
    fun `schema absolute values outside the signed word should report a materialization error`() {
        class S : VariableSchema() {
            val x by intVar(Long.MIN_VALUE, -1L)
            val relation by constraint { x.abs() ne 1 }
        }

        val error = assertFailsWith<IllegalArgumentException> { S().compile() }

        assertTrue("IntAbs" in error.message.orEmpty())
    }

    @Test
    fun `schema reification should preserve both truth values of an absolute value predicate`() {
        class S : VariableSchema() {
            val b by boolVar()
            val x by intVar(-2, 2)
            val relation by constraint { b iff (x.abs() eq 2) }
        }
        val compiled = S().compile()
        assertTrue(compiled.problem.factors.any { it is Abs })
        val x = compiled.intVarIdByName.getValue("x")
        val b = compiled.boolVarIdByName.getValue("b")

        val values = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).map {
            it.intValue(x) to it.boolValue(b)
        }.toSet()

        assertEquals(setOf(-2L to true, -1L to false, 0L to false, 1L to false, 2L to true), values)
    }

    @Test
    fun `XCSP distance expressions should retain the absolute value of their affine operand`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">-3..3</var><var id="y">1</var></variables>
                <constraints><intension>eq(dist(x,y),2)</intension></constraints></instance>""",
        )
        assertEquals(1, parsed.problem.factors.filterIsInstance<Abs>().size)
        val operand = parsed.intVarNames.getValue("x")

        val values = BacktrackSolver(parsed.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(operand) }.toSet()

        assertEquals(setOf(-1L, 3L), values)
    }

    @Test
    fun `XCSP Boolean scopes should preserve the complete absolute value predicate`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">-3..3</var></variables>
                <constraints><intension>or(eq(abs(x),2),eq(x,0))</intension></constraints></instance>""",
        )
        assertEquals(1, parsed.problem.factors.filterIsInstance<Abs>().size)
        val operand = parsed.intVarNames.getValue("x")

        val values = BacktrackSolver(parsed.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(operand) }.toSet()

        assertEquals(setOf(-2L, 0L, 2L), values)
    }

    @Test
    fun `FlatZinc absolute value predicates should solve their retained source relation`() {
        val source = parseFlatZinc("var -3..3: x; constraint int_abs(x, 2); solve satisfy;").problem
        val relation = source.factors.filterIsInstance<Abs>().single()

        val solutions = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[relation.operand] }.toSet()

        assertEquals(setOf(-2L, 2L), solutions)
    }

    @Test
    fun `bounded SMT absolute value terms should solve their retained source relation`() {
        val satValues = (-3L..3L).filter { v ->
            val literal = if (v < 0) "(- ${-v})" else "$v"
            val parsed = admitSmt(
                "(declare-const x Int) (assert (and (<= (- 3) x 3) (= (abs x) 2) (= x $literal)))",
            )
            parsed.solveSource() is OpenTheoryResult.Sat
        }.toSet()

        assertEquals(setOf(-2L, 2L), satValues)
    }

    @Test
    fun `absolute value outputs should follow moves through maintained definitions`() {
        val source = Problem(0, 2, arrayOf(IntDomain(-3, 3), IntDomain(0, 3)), arrayOf(Abs(0, 1)))
        val relation = source.factors.filterIsInstance<Abs>().single()
        val sweep = assertNotNull(DefinitionalSweep.infer(source))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.invariants = sweep.network(source.numIntVars, source.numBoolVars)
        state.assignment.setInt(relation.operand, -1L)
        state.assignment.setInt(relation.result, 1L)
        state.recompute()

        state.apply(Move.IntSet(relation.operand, -3L))

        assertEquals(3L, state.assignment.intValue(relation.result))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `truncated variable division should retain shared outputs and source solutions`() {
        val a = IntHandle("a", 0, 8)
        val b = IntHandle("b", 2, 4)
        val schema = SchemaDef<SchemaEntry>(
            mapOf(
                "a" to IntSpec(0, 8),
                "b" to IntSpec(2, 4),
                "quotient" to NamedConstraint((a / b) eq 2),
                "remainder" to NamedConstraint((a % b) eq 1),
            ),
        ).compile().problem
        val fzn = parseFlatZinc(
            """
            var 0..8: a; var 2..4: b;
            constraint int_div(a,b,2); constraint int_mod(a,b,1); solve satisfy;
            """.trimIndent(),
        ).problem
        val xcsp = Xcsp3.parse(
            """
            <instance><variables><var id="a">0..8</var><var id="b">2..4</var></variables>
            <constraints><intension>eq(div(a,b),2)</intension><intension>eq(mod(a,b),1)</intension>
            </constraints></instance>
            """.trimIndent(),
        ).problem
        for ((format, problem) in listOf("schema" to schema, "FlatZinc" to fzn, "XCSP3" to xcsp)) {
            assertEquals(1, problem.factors.filterIsInstance<DivMod>().size, format)
            assertFalse(problem.factors.any { it is Product }, format)
            val samples = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(
                randomSeed = 0L,
                maxDecisions = 100,
            ))
                .map { it.intValue(0) to it.intValue(1) }.toSet()

            assertEquals(setOf(5L to 2L, 7L to 3L), samples, format)
        }
    }

    @Test
    fun `SMT division should retain a shared Euclidean relation with a negative divisor`() {
        val parsed = admitAssertions("(<= (- 8) a 8)", "(= (div a (- 3)) 3)", "(= (mod a (- 3)) 2)", ints = "a")
        val witness = assertIs<OpenTheoryResult.Sat>(parsed.solveSource()).assignment

        assertEquals("-7", witness.intValue(parsed.intVarNames.getValue("a")))
        val other = admitAssertions(
            "(<= (- 8) a 8)", "(= (div a (- 3)) 3)", "(= (mod a (- 3)) 2)", "(distinct a (- 7))", ints = "a",
        )
        assertIs<OpenTheoryResult.Unsat>(other.solveSource())
    }

    @Test
    fun `FlatZinc output aliases should retain their source role equations`() {
        for ((operation, expected) in listOf("div" to setOf(0L), "mod" to (-2L..2L).toSet())) {
            val parsed = parseFlatZinc(
                "var -4..4: a; constraint int_$operation(a,3,a); solve satisfy;",
            )
            val assignments = BacktrackSolver(parsed.problem.bake()).enumerate(BacktrackParams(
                randomSeed = 0L,
                maxDecisions = 100,
            ))
                .map { it.intValue(parsed.intVarsByName.getValue("a")) }.toSet()

            assertEquals(expected, assignments, operation)
        }
    }

    @Test
    fun `signed FlatZinc constant division should retain truncation`() {
        val parsed =
            parseFlatZinc(
                """
            var -8..8: a; constraint int_div(a,-3,2); constraint int_mod(a,-3,-1); solve satisfy;
                """.trimIndent(),
            )
        val samples = BacktrackSolver(parsed.problem.bake()).enumerate(BacktrackParams(
            randomSeed = 0L,
            maxDecisions = 100,
        ))
            .map { it.intValue(parsed.intVarsByName.getValue("a")) }.toSet()

        assertEquals(setOf(-7L), samples)
    }

    @Test
    fun `compiled squares should grade moves against the original source equation`() {
        val x = IntHandle("x", 1, 3)
        val models = listOf(
            "schema" to SchemaDef<SchemaEntry>(
                mapOf(
                    "x" to IntSpec(1, 3),
                    "square" to NamedConstraint((x * x) eq 4),
                ),
            ).compile().problem,
            "FlatZinc" to parseFlatZinc(
                "var 1..3: x; constraint int_times(x, x, 4); solve satisfy;",
            ).problem,
            "SMT product" to admitAssertions("(and (<= 1 x 3) (= (* x x) 4))", ints = "x").model,
            "XCSP3" to Xcsp3.parse(
                """<instance><variables><var id="x">1..3</var></variables>
                    <constraints><intension>eq(mul(x,x),4)</intension></constraints></instance>""",
            ).problem,
        )
        for ((format, problem) in models) {
            val product = problem.factors.filterIsInstance<Product>().single()
            assertEquals(product.a, product.b, format)
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(1))
            state.assignMinimums(problem.numIntVars, problem.numBoolVars)
            state.assignment.setInt(product.a, 2)
            state.assignment.setInt(product.result, 4)
            state.recompute()

            val (predicted, committed) = state.gradeMove(Move.IntSet(product.a, 3))

            assertEquals(3L * 3L - 4L, predicted, format)
            assertEquals(3L * 3L - 4L, committed, format)
        }
    }

    @Test
    fun `native powers should preserve source grading with pinned outputs`() {
        for ((exponent, expected) in listOf(2 to 4L, 3 to 8L)) {
            val parsed = parseFlatZinc(
                "var 1..3: x; var 1..27: r; constraint int_pow(x, $exponent, r); solve satisfy;",
            )
            val problem = parsed.problem
            val power = problem.factors.filterIsInstance<Power>().single()
            val output = (power.result as Power.Coordinate.Integer).id.index
            val input = parsed.intVarsByName.getValue("x")
            val state = LocalSearchState(
                LocalSearchModel.open(problem),
                Random(1),
                Assumptions.None.withInt(output, expected),
            )
            state.invariants = assertNotNull(DefinitionalSweep.infer(problem)).network(
                problem.numIntVars,
                problem.numBoolVars,
            )
            state.assignMinimums(problem.numIntVars, problem.numBoolVars)
            state.assignment.setInt(input, 2)
            state.assignment.setInt(output, expected)
            state.recompute()

            val (predicted, committed) = state.gradeMove(Move.IntSet(input, 3))

            val sourceValue = if (exponent == 2) 9L else 27L
            val sourceDegree = compressViolation(sourceValue - expected, state.violationSoftCap).toLong()
            assertEquals(expected, state.assignment.intValue(output))
            assertEquals(sourceDegree, predicted, "exponent $exponent")
            assertEquals(sourceDegree, committed, "exponent $exponent")
        }
    }

    @Test
    fun `source result aliases should retain full grading after compilation`() {
        for ((left, right, result) in listOf(
            Triple("x", "x", "y"),
            Triple("x", "y", "x"),
            Triple("y", "x", "x"),
            Triple("x", "x", "x"),
        )) {
            val x = IntHandle("x", 0, 4)
            val y = IntHandle("y", 0, 4)
            fun handle(name: String) = if (name == "x") x else y
            fun value(name: String, xValue: Long) = if (name == "x") xValue else 4L
            fun residual(xValue: Long) = kotlin.math.abs(
                value(left, xValue) * value(right, xValue) - value(result, xValue),
            )
            val models = listOf(
                SchemaDef<SchemaEntry>(
                    mapOf(
                        "x" to IntSpec(0, 4),
                        "y" to IntSpec(0, 4),
                        "product" to NamedConstraint((handle(left) * handle(right)) eq handle(result)),
                    ),
                ).compile().problem,
                admitAssertions("(and (<= 0 x 4) (<= 0 y 4) (= (* $left $right) $result))", ints = "x y").model,
                parseFlatZinc(
                    "var 0..4: x; var 0..4: y; " +
                        "constraint int_times($left, $right, $result); solve satisfy;",
                ).problem,
                Xcsp3.parse(
                    """<instance><variables><var id="x">0..4</var><var id="y">0..4</var>
                    </variables><constraints><intension>eq($result,mul($left,$right))</intension>
                    </constraints></instance>""",
                ).problem,
            )
            for (problem in models) {
                val product = problem.factors.filterIsInstance<Product>().single()
                val state = LocalSearchState(LocalSearchModel.open(problem), Random(1))
                state.assignMinimums(problem.numIntVars, problem.numBoolVars)
                state.assignment.setInt(0, 2)
                state.assignment.setInt(1, 4)
                if (product.result >= 2) {
                    state.assignment.setInt(
                        product.result,
                        state.assignment.intValue(product.a) * state.assignment.intValue(product.b),
                    )
                }
                state.recompute()
                assertEquals(residual(2), state.cost)

                val (predicted, committed) = state.gradeMove(Move.IntSet(0, 3))

                assertEquals(residual(3) - residual(2), predicted)
                assertEquals(residual(3), committed)
            }
        }
    }

    @Test
    fun `integer image float squares should retain repeated source operands`() {
        for (exact in listOf(false, true)) {
            val program = parseFlatZinc(
                """var 1..3: n; var float: x; var float: z;
                    constraint int2float(n, x); constraint float_times(x, x, z);
                    constraint float_eq(z, 4.0); solve satisfy;""",
                exactFloats = exact,
            )
            val source = program.problem.factors.filterIsInstance<Product>().single()
            assertEquals(program.floatVarsByName.getValue("x").varId, source.b)
            if (source.isReal) assertEquals(source.a, source.b)
            else assertEquals(program.intVarsByName.getValue("n"), source.intOperand)
            val invocation = prepareSource(SourceAttachment(program.problem), engine = FiniteEngine.LOCAL_SEARCH)
            val route = assertIs<SourceProblemRoute.Finite>(invocation.route)
            val problem = route.problem
            val product = problem.factors.filterIsInstance<Product>().single { it.isInteger }
            assertEquals(product.a, product.b)
            val scoring = assertNotNull(route.preparedPlan.finiteFactorProjections)
            val state = LocalSearchState(LocalSearchModel.open(problem, scoring), Random(1))
            val session = PropagationSession(PropagationProblem(problem, scoring))
            session.pinInt(product.a, 2)
            session.pinInt(product.result, 4)
            state.assignMinimums(problem.numIntVars, 0)
            for (id in 0 until problem.numBoolVars) {
                state.assignment.setBool(id, session.boolValue(id) ?: false)
            }
            state.assignment.setInt(product.a, 2)
            state.assignment.setInt(product.result, 4)
            state.assignment.setReal(source.b, 2.0)
            state.assignment.setReal(source.result, 4.0)
            state.recompute()
            assertEquals(0L, state.cost)

            val (predicted, committed) = state.gradeMove(state.synthesizeChannelingMove(product.a, 3))

            assertEquals(3L * 3L - 4L, state.factorDegree[problem.factors.indexOf(product)].toLong())
            assertEquals(committed, predicted)
        }
    }

    private fun LocalSearchState.assignMinimums(numIntVars: Int, numBoolVars: Int) {
        for (id in 0 until numIntVars) assignment.setInt(id, rootDomains[id].min)
        for (id in 0 until numBoolVars) assignment.setBool(id, true)
    }

    private fun LocalSearchState.gradeMove(move: Move): Pair<Long, Long> {
        val predicted = netDelta(move)
        apply(move)
        val committed = cost
        recompute()
        assertEquals(committed, cost)
        return predicted to committed
    }

    @Test
    fun `a lifted expression should not alias a declared integer`() {
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(-3, 3),
                "__aux_int_0" to IntSpec(0, 0),
                "magnitude" to NamedConstraint(IntAbs(IntRef("x")) eq 3),
            ),
        ).compile()

        val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0L))

        val sample = assertIs<SolveResult.Sat>(result).assignment
        assertEquals(0L, compiled.decode(IntHandle("__aux_int_0", 0L, 0L), sample))
    }

    @Test
    fun `the maximum should admit a source witness above Long maximum`() = assertAboveLong(IntRef("x").max(0))

    @Test
    fun `the absolute value should admit a source witness above Long maximum`() = assertAboveLong(IntRef("x").abs())

    @Test
    fun `the quotient should admit a source witness above Long maximum`() = assertAboveLong(IntRef("x") / 1)

    @Test
    fun `the element should admit a source witness above Long maximum`() =
        assertAboveLong(element(IntLit(0), listOf(IntRef("x"), IntRef("limit"))))

    @Test
    fun `the conditional should admit a source witness above Long maximum`() =
        assertAboveLong(ifThenElse(BoolRef("b"), IntRef("x"), 0))

    private fun assertAboveLong(term: IntExpr) {
        val source = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntDomainSpec(lower = 0L),
                "limit" to IntDomainSpec(Long.MAX_VALUE, Long.MAX_VALUE),
                "b" to BoolSpec,
                "enabled" to NamedConstraint(BoolRef("b")),
                "large" to NamedConstraint(IntRef("x") gt IntRef("limit")),
                "derived" to NamedConstraint(term gt IntRef("limit")),
            ),
        ).compile().problem
        val result = BacktrackSolver.source(source).solve(BacktrackParams(randomSeed = 0L))
        val witness = assertIs<OpenTheoryResult.Sat>(result, term.toString()).assignment
        assertTrue(parseBigInt(witness.intValue(0)) > bigIntOf(Long.MAX_VALUE))
    }

    @Test
    fun `an open product should keep its finite negative corner`() {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())
        lowering.bindIntName("x", lowering.declareIntDomain(IntDomainSpec(lower = -4L)))
        lowering.bindIntName("y", lowering.declareIntDomain(IntDomainSpec(0L, 2L)))

        val product = assertIs<IntColumn>(lowering.lift(IntRef("x") * IntRef("y")))
        val bounds = lowering.buildProblem().intBounds

        assertEquals(-8L, bounds.lower(product.id))
        assertTrue(bounds.isOpenUpper(product.id))
    }

    @Test
    fun `a minimum with one lower ray should stay open below`() =
        assertOpenSides(IntRef("x").min(IntRef("y")), lower = true, upper = false)

    @Test
    fun `a maximum with one upper ray should stay open above`() =
        assertOpenSides(IntRef("x").max(IntRef("y")), lower = false, upper = true)

    @Test
    fun `an absolute value should reflect the open negative ray`() =
        assertOpenSides(IntRef("x").abs(), lower = false, upper = true)

    @Test
    fun `an odd power should preserve an open lower side`() =
        assertOpenSides(IntPower(IntRef("x"), 3), lower = true, upper = false)

    @Test
    fun `an even power should reflect an open lower side`() =
        assertOpenSides(IntPower(IntRef("x"), 2), lower = false, upper = true)

    @Test
    fun `opposite sign rays should have a product open below`() =
        assertOpenSides(IntRef("x") * IntRef("y"), lower = true, upper = false)

    @Test
    fun `a negative divisor should reflect an open lower side`() =
        assertOpenSides(IntRef("x") / -2, lower = false, upper = true)

    @Test
    fun `an unbounded divisor should allow the entire negative dividend as remainder`() =
        assertOpenSides(IntRef("x") % IntRef("y"), lower = true, upper = false)

    @Test
    fun `selecting between opposite rays should leave both sides open`() =
        assertOpenSides(element(IntLit(0), listOf(IntRef("x"), IntRef("y"))), lower = true, upper = true)

    @Test
    fun `a negative affine coefficient should reverse the selected open side`() =
        assertOpenSides(element(IntLit(0), listOf(-IntRef("x") + 1)), lower = false, upper = true)

    private fun assertOpenSides(term: IntExpr, lower: Boolean, upper: Boolean) {
        val lowering = Lowering(ProblemSettings(), schemaSemantics.resolve())
        lowering.bindIntName("x", lowering.declareIntDomain(IntDomainSpec(upper = -1L)))
        lowering.bindIntName("y", lowering.declareIntDomain(IntDomainSpec(lower = 1L)))
        val id = assertIs<IntColumn>(lowering.lift(term)).id
        val bounds = lowering.buildProblem().intBounds
        assertEquals(lower to upper, bounds.isOpenLower(id) to bounds.isOpenUpper(id), term.toString())
    }
}

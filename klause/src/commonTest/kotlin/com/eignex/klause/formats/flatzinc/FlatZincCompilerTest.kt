package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.perCharSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class FlatZincCompilerTest {
    @Test
    fun `array declarations reject inconsistent shapes and element kinds`() {
        for (declaration in listOf(
            "array [1..1] of int: bad = [0,1];",
            "array [1..2] of bool: bad = [true];",
            "array [1..1] of var int: bad = 1;",
            "array [1..1] of int: bad = [true];",
            "array [1..1] of set of {1,3}: bad = [1..3];",
            "array [1..1] of int: p = [2]; array [1..1] of 0..1: bad = p;",
            "array [1..0] of set of bool: bad = [];",
            "array [1..1] of int: p = [1]; array [1..2] of int: bad = p;",
            "array [1..0] of var float: p = []; array [1..0] of var int: bad = p;",
            "array [1..1] of var bool: p = [true]; array [1..1] of var int: bad = p;",
            "array [1..1] of int: p = [1]; int: bad = p;",
        )) {
            val error = assertFailsWith<FlatZincParseException>(declaration) {
                parseFlatZinc("$declaration solve satisfy;")
            }

            assertTrue("bad" in error.message.orEmpty(), declaration)
        }
    }

    @Test
    fun `integer arguments reject columns from other array types`() {
        for (element in listOf("float", "bool")) {
            for (call in listOf("int_eq(other[1],1)", "int_lin_eq([1],other,1)")) {
                val model = "var 0..1: i; var $element: x; array [1..1] of var $element: other = [x];"

                val error = assertFailsWith<FlatZincParseException> {
                    parseFlatZinc("$model constraint $call; solve satisfy;")
                }

                assertTrue("other" in error.message.orEmpty())
            }
        }
    }

    @Test
    fun `a named array initializer preserves repeated columns and narrows their domains`() {
        val program = parseFlatZinc(
            """
            var 0..2: x;
            array [1..2] of var int: a = [x,x];
            array [1..2] of var 1..2: b = a;
            solve satisfy;
            """.trimIndent(),
        )

        val solutions = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[program.intVarsByName.getValue("x")] }.sorted().toList()

        assertEquals(listOf(1L, 2L), solutions)
    }

    @Test
    fun `tables and constant element definitions borrow the same integer parameter`() {
        val program = parseFlatZinc(
            """
            array [1..4] of int: rows = [1,2,2,1];
            var 1..2: a; var 1..2: b; var 1..2: c; var 1..2: d;
            var 1..4: i; var 1..2: v :: is_defined_var;
            constraint klause_table_int([a,b],rows);
            constraint klause_table_int([c,d],rows);
            constraint array_int_element(i,rows,v) :: defines_var(v);
            solve satisfy;
            """.trimIndent(),
        )

        val tables = program.problem.factors.filterIsInstance<Table>()
        val element = program.problem.factors.filterIsInstance<Element>().single()
        val hint = program.definitionHints.filterIsInstance<DefinitionHint.Element>().single()

        assertSame(tables.first().tuples, tables.last().tuples)
        assertSame(tables.first().tuples, element.arr)
        assertSame(element.arr, hint.values)
    }

    @Test
    fun `Boolean tables and lookups share a converted parameter through a named alias`() {
        val program = parseFlatZinc(
            """
            array [1..4] of bool: rows = [true,false,false,true];
            array [1..4] of bool: alias = rows;
            var bool: a; var bool: b; var 1..4: i;
            constraint table_bool([a,b],rows);
            constraint array_bool_element(i,alias,a);
            solve satisfy;
            """.trimIndent(),
        )

        val table = program.problem.factors.filterIsInstance<Table>().single()
        val element = program.problem.factors.filterIsInstance<Element>().single()

        assertSame(table.tuples, element.arr)
    }

    @Test
    fun `ranged float aliases should reject excluded values of the original variable`() {
        val aliases = listOf(
            "var 0.0..1.0: y = x;",
            "var float: y = x; var 2.5..3.0: z = y;",
            "array[1..1] of var 0.0..1.0: ys = [x];",
        )
        for (alias in aliases) {
            val result = solveFlatZinc(
                "var 0.0..3.0: x; $alias constraint float_eq(x, 2.0); solve satisfy;",
                exactFloats = true,
            )

            assertIs<SolveResult.Unsat>(result, alias)
        }
    }

    @Test
    fun `a disjoint float alias should be unsatisfiable`() {
        val result = solveFlatZinc("var 0.0..1.0: x; var 2.0..3.0: y = x; solve satisfy;", exactFloats = true)

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `integer set aliases should intersect the original domain`() {
        val cases = listOf(
            "1..3" to "3, 1, 3, 4",
            "{1, 3, 5}" to "1, 2, 3",
            "1..5" to "1, 3",
        )
        for ((domain, values) in cases) {
            val program = parseFlatZinc("var $domain: x; var {$values}: y = x; solve satisfy;")

            val declared = program.problem.declaredIntDomains.finiteDomain(0).span()
            assertEquals(listOf(1L, 3L), List(declared.size) { declared.valueAt(it) })
        }
    }

    @Test
    fun `integer set aliases should reject excluded pinned values`() {
        for (declaration in listOf("var {1, 3}: y = x;", "var {1, 2}: y = x; var {1, 3}: z = y;")) {
            val result = solveFlatZinc("var 1..3: x; $declaration constraint int_eq(x, 2); solve satisfy;")

            assertIs<SolveResult.Unsat>(result)
        }
    }

    @Test
    fun `initialized integer arrays should enforce element domains on aliases and constants`() {
        val cases = listOf(
            "var 0..2: x; array [1..1] of var 0..1: a = [x]; constraint int_eq(x, 2); solve satisfy;",
            "var 0..3: x; array [1..1] of var {0, 2}: a = [x]; constraint int_eq(x, 1); solve satisfy;",
            "var {0, 5}: x; array [1..1] of var 2..3: a = [x]; solve satisfy;",
            "var 2..3: x; array [1..1] of var 0..1: a = [x]; solve satisfy;",
            "array [1..1] of var 0..1: a = [2]; solve satisfy;",
            "int: k = 2; array [1..1] of var 0..1: a = [k]; solve satisfy;",
            "array [1..1] of var {0, 2}: a = [1]; solve satisfy;",
            "var {0, 5}: x; var 2..3: y = x; solve satisfy;",
        )
        for (source in cases) {
            val result = solveFlatZinc(source)

            assertIs<SolveResult.Unsat>(result, source)
        }
    }

    @Test
    fun `initialized integer arrays should allow values inside the declared element domain`() {
        val program = parseFlatZinc(
            "var 0..2: x; int: k = 1; array [1..2] of var 0..1: a = [x, k]; constraint int_eq(x, 1); solve satisfy;",
        )

        val sat = assertIs<SolveResult.Sat>(program.solve())

        assertEquals(1L, sat.assignment.intValue(program.intVarsByName.getValue("x")))
    }

    @Test
    fun `initialized set arrays should enforce declared element universes on aliases and constants`() {
        val cases = listOf(
            "var set of 1..3: s; array [1..1] of var set of 1..2: a = [s]; constraint set_in(3, s); solve satisfy;",
            "var set of 1..3: s = {3}; array [1..1] of var set of 1..2: a = [s]; solve satisfy;",
            "var set of 1..3: s; array [1..1] of var set of {1, 3}: a = [s]; constraint set_in(2, s); solve satisfy;",
            "array [1..1] of var set of 1..2: a = [{3}]; solve satisfy;",
            "set of int: p = {3}; array [1..1] of var set of 1..2: a = [p]; solve satisfy;",
            "array [1..1] of var set of 1..2: a = [1..3]; solve satisfy;",
            "var set of 1..3: s; var set of 1..2: t = s; constraint set_in(3, s); solve satisfy;",
        )
        for (source in cases) {
            val result = solveFlatZinc(source)

            assertIs<SolveResult.Unsat>(result, source)
        }
    }

    @Test
    fun `initialized set arrays should allow members within the declared element universe`() {
        val program = parseFlatZinc(
            "var set of 1..3: s; set of int: p = {1}; array [1..2] of var set of 1..2: a = [s, p]; " +
                "constraint set_in(2, s); solve satisfy;",
        )

        val sat = assertIs<SolveResult.Sat>(program.solve())
        val layout = program.setVarsByName.getValue("s")

        assertTrue(sat.assignment.boolValue(layout.indicatorBoolIds[1]))
        assertFalse(sat.assignment.boolValue(layout.indicatorBoolIds[2]))
    }

    @Test
    fun `unconstrained var set of int aliases and arrays should preserve the source universe`() {
        val sources = listOf(
            "var set of 1..3: s; array [1..1] of var set of int: a = [s]; constraint set_in(3, s); solve satisfy;",
            "var set of 1..3: s; var set of int: t = s; constraint set_in(3, s); solve satisfy;",
            "array [1..1] of var set of int: a = [{3}]; solve satisfy;",
            "array [1..1] of var set of 0..2147483647: a = [{1}]; solve satisfy;",
            "var set of 1..3: s; array [1..1] of var set of 0..2147483647: a = [s]; " +
                "constraint set_in(3, s); solve satisfy;",
        )
        for (source in sources) {
            val program = parseFlatZinc(source)

            val sat = assertIs<SolveResult.Sat>(program.solve(), source)

            program.setVarsByName["s"]?.let { layout ->
                assertTrue(sat.assignment.boolValue(layout.indicatorBoolIds[2]), source)
            }
        }
    }

    @Test
    fun `explicit integer sets should preserve their distinct values across wide gaps`() {
        val cases = listOf(
            "32461759, 8, 0, 8" to listOf(0L, 8L, 32461759L),
            "8, -1000000000000, 0, 8" to listOf(-1000000000000L, 0L, 8L),
            "9223372036854775807" to listOf(Long.MAX_VALUE),
        )
        for ((entries, expected) in cases) {
            for (declaration in listOf("var {$entries}: x;", "array[1..2] of var {$entries}: x;")) {
                val program = parseFlatZinc("$declaration solve satisfy;")

                for (id in 0 until program.problem.numIntVars) {
                    val domain = program.problem.declaredIntDomains.finiteDomain(id)
                    val values = domain.span()
                    assertEquals(expected, List(values.size) { values.valueAt(it) })
                    assertEquals(expected.first(), domain.min)
                    assertEquals(expected.last(), domain.max)
                }
            }
        }
    }

    @Test
    fun `a fixed set variable should pin exactly its declared membership indicators`() {
        val program = parseFlatZinc("var set of {1, 2, 3}: s = {1, 3}; solve satisfy;")

        val layout = program.setVarsByName.getValue("s")
        val factors = program.problem.factors.map(::assertIsClause)
        assertEquals(listOf(1, 2, 3), layout.elements.toList())
        assertEquals(3, factors.size)
        assertEquals(
            listOf(true, false, true),
            factors.map { Lit.isPositive(it.literals.single()) },
        )
        assertEquals(layout.indicatorBoolIds.toList(), factors.map { Lit.variable(it.literals.single()) })
    }

    @Test
    fun `duplicate declarations should be rejected`() {
        val error = assertFailsWith<FlatZincParseException> {
            parseFlatZinc("var bool: x; var 0..1: x; solve satisfy;")
        }

        assertTrue("`x`" in error.message.orEmpty(), error.message)
    }

    @Test
    fun `trailing declarations after solve should be rejected`() {
        assertFailsWith<FlatZincParseException> {
            parseFlatZinc("solve satisfy; var bool: x;")
        }
    }

    @Test
    fun `an uninitialized parameter should be rejected`() {
        assertFailsWith<FlatZincParseException> {
            parseFlatZinc("par 1..2: limit; solve satisfy;")
        }
    }

    @Test
    fun `nonfinite float literals should be rejected with a located format error`() {
        val error = assertFailsWith<FlatZincParseException> {
            parseFlatZinc("var 0.0..1e999: x; solve satisfy;")
        }

        assertTrue("at 1:" in error.message.orEmpty(), error.message)
    }

    private fun assertIsClause(factor: com.eignex.klause.ir.Factor): Clause = assertIs<Clause>(factor)

    @Test
    fun `constraint emitters should surface a wrong arity as a parse error`() {
        val cases = listOf(
            "var bool: b;\nconstraint bool_eq(b);\nsolve satisfy;",
            "var 1..3: x;\nconstraint int_eq(x);\nsolve satisfy;",
            "var 1..3: x;\nconstraint all_different_int([x], [x]);\nsolve satisfy;",
            "var 0.0..1.0: f;\nconstraint float_eq(f);\nsolve satisfy;",
            "var set of 1..3: s;\nconstraint set_subset(s);\nsolve satisfy;",
            "var set of 1..3: s;\nconstraint set_card(s);\nsolve satisfy;",
        )
        for (src in cases) {
            assertFailsWith<FlatZincParseException> { parseFlatZinc(src) }
        }
    }

    @Test
    fun `an out-of-bounds parameter array access should be a parse error`() {
        val src = """
            array[1..3] of int: a = [10, 20, 30];
            var 1..9: x;
            constraint int_lin_le([1], [x], a[5]);
            solve satisfy;
        """.trimIndent()
        assertFailsWith<FlatZincParseException> { parseFlatZinc(src) }
        parseFlatZinc(src.replace("a[5]", "a[3]"))
    }

    @Test
    fun `an out-of-range array length should report a FlatZinc error`() {
        val src = "array[1..3000000000] of var int: a;\nsolve satisfy;"
        assertFailsWith<FlatZincParseException> { parseFlatZinc(src) }
        parseFlatZinc(src.replace("3000000000", "3"))
    }

    @Test
    fun `a malformed instance should be a parse error rather than unsupported`() {
        val e = assertFailsWith<FlatZincParseException> {
            parseFlatZinc(
                "var bool: b;\nconstraint bool2int(b);\nsolve satisfy;",
            )
        }

        assertFalse(e is UnsupportedFlatZincException)
    }

    @Test
    fun `float arrays should preserve references and constant values`() {
        val initializers = listOf("[x, 72.0]", "[x, c]", "[x, constants[1]]", "[source[1], 72.0]")
        for ((initializer, exact) in initializers.flatMap { listOf(it to false, it to true) }) {
            val program = parseFlatZinc(
                """
                float: c = 72.0;
                array[1..1] of float: constants = [72.0];
                var 0.0..4.0: x;
                array[1..1] of var float: source = [x];
                array[1..2] of var float: values :: output_array([1..2]) = $initializer;
                constraint float_lin_eq([1.0, 1.0], values, 74.0);
                solve satisfy;
                """.trimIndent(),
                exactFloats = exact,
            )

            val result = program.solve()

            val assignment = assertIs<SolveResult.Sat>(result, initializer).assignment
            val output = writeFlatZincSolution(program, assignment)
            assertTrue("values = [2.0, 72.0];" in output, "$initializer: $output")
        }
    }

    @Test
    fun `exact float declarations should retain open bounds`() {
        for (declaration in listOf("var float: x;", "array[1..2] of var float: x;")) {
            val program = parseFlatZinc("$declaration\nsolve satisfy;", exactFloats = true)

            assertEquals(0, program.problem.numIntVars)
            assertTrue(program.problem.realLower.all { it == Double.NEGATIVE_INFINITY })
            assertTrue(program.problem.realUpper.all { it == Double.POSITIVE_INFINITY })
        }
    }

    @Test
    fun `exact float intake should retain an unrestricted original product`() {
        val program = parseFlatZinc(
            "var -1.0..1.0: x; constraint float_times(x, x, x); solve satisfy;",
            exactFloats = true,
        ).sourceProgram

        val product = program.problem.factors.filterIsInstance<Product>().single { it.isReal }
        assertEquals(0, program.problem.numIntVars)
        assertEquals(1, program.problem.numRealVars)
        assertNull(product.finiteChoices)
        assertEquals(product.a, product.b)
        assertEquals(product.a, product.result)
    }

    @Test
    fun `unrepresentable private scaling should preserve original linear arithmetic`() {
        val program = parseFlatZinc(
            "var 0.0..1.0: x; constraint float_lin_le([1e20], [x], 1.0); solve satisfy;",
        )

        assertEquals(0, program.problem.numIntVars)
        val row = program.sourceProgram.problem.factors.filterIsInstance<Linear>().single()
        assertEquals(1e20, row.realConstants?.realCoefficients?.at(0))
    }

    @Test
    fun `a redundant annotation should mark the factor implied without setting the symmetry flag`() {
        val src = """
            var 0..10: x;
            var 0..10: y;
            constraint int_lin_le([1, 1], [x, y], 5);
            constraint int_lin_eq([1, -1], [x, y], 0) :: klause_redundant;
            solve satisfy;
        """.trimIndent()
        val problem = parseFlatZinc(src).problem
        val mask = problem.impliedFactorMask
        assertTrue(mask != null && mask.size == problem.numFactors)
        // The structural inequality stays at full weight; only the redundant equality is implied.
        assertFalse(mask[0])
        assertTrue(mask[1])
        assertFalse(problem.hasSymmetryBreaking)
    }

    @Test
    fun `a symmetry annotation should mark the factor implied and set the symmetry flag`() {
        val src = """
            var 0..10: x;
            var 0..10: y;
            constraint int_lin_le([1, 1], [x, y], 5);
            constraint int_lin_le([1, -1], [x, y], 0) :: klause_symmetry;
            solve satisfy;
        """.trimIndent()
        val problem = parseFlatZinc(src).problem
        val mask = problem.impliedFactorMask
        assertTrue(mask != null && mask.size == problem.numFactors)
        assertFalse(mask[0])
        assertTrue(mask[1])
        assertTrue(problem.hasSymmetryBreaking)
    }

    @Test
    fun `parse should not depend on source chunk boundaries`() {
        val text = "var 0..4: x;\nvar 0..4: y;\nconstraint int_lin_le([1,1],[x,y],4);\nsolve satisfy;\n"
        fun shape(source: CharSource) =
            parseFlatZinc(source).problem.let { Triple(it.numBoolVars, it.numIntVars, it.factors.size) }
        assertEquals(shape(StringCharSource(text)), shape(perCharSource(text)))
    }

    @Test
    fun `unsupported builtin should be reported as unsupported`() {
        val src = """
            var 0..5: x;
            constraint not_a_real_builtin(x);
            solve satisfy;
        """.trimIndent()
        val error = assertFailsWith<UnsupportedFlatZincException> { parseFlatZinc(src) }

        assertTrue("not_a_real_builtin" in error.message.orEmpty(), error.message)
    }

    @Test
    fun `annotation wrappers should retain source contradictions`() {
        for (name in listOf(
            "redundant_constraint", "fzn_redundant_constraint",
            "symmetry_breaking_constraint", "fzn_symmetry_breaking_constraint",
        )) {
            val program = parseFlatZinc("var bool: x = false; constraint $name(x); solve satisfy;")

            val result = BacktrackSolver(program.problem.bake()).solve(BacktrackParams(randomSeed = 0L))

            assertIs<SolveResult.Unsat>(result)
        }
    }

    @Test
    fun `symmetry wrappers should retain their source symmetry flag`() {
        for (name in listOf("symmetry_breaking_constraint", "fzn_symmetry_breaking_constraint")) {
            val program = parseFlatZinc("var bool: x; constraint $name(x); solve satisfy;")

            assertTrue(program.problem.hasSymmetryBreaking)
        }
    }

    @Test
    fun `annotation wrapper arity should be validated`() {
        for (name in listOf(
            "redundant_constraint", "fzn_redundant_constraint",
            "symmetry_breaking_constraint", "fzn_symmetry_breaking_constraint",
        )) {
            assertFailsWith<FlatZincParseException> {
                parseFlatZinc("constraint $name(); solve satisfy;")
            }
        }
    }

    @Test
    fun `generated columns should not alias declared variables`() {
        val cases = listOf(
            "var 0..0: __obj_const_1; solve minimize 1;" to "% objective=1\n",
            "var bool: __obj_const_true; constraint bool_eq(__obj_const_true, false); solve maximize true;" to
                "% objective=1\n",
            "int: n = 1; var 0..0: __obj_const_n; solve minimize n;" to "% objective=1\n",
        )
        for ((source, expected) in cases) {
            val program = parseFlatZinc(source)

            val result = program.solve()

            val assignment = assertIs<SolveResult.Sat>(result, source).assignment
            assertTrue(writeFlatZincSolution(program, assignment).startsWith(expected), source)
        }
    }

    @Test
    fun `a declaration spelled like a set indicator should stay independent of the set`() {
        val program = parseFlatZinc(
            """
            var set of 1..2: s :: output_var;
            var bool: __set_s_1 :: output_var;
            constraint set_in(1, s);
            constraint bool_eq(__set_s_1, false);
            solve satisfy;
            """.trimIndent(),
        )

        val result = program.solve()

        val output = writeFlatZincSolution(program, assertIs<SolveResult.Sat>(result).assignment)
        assertTrue("__set_s_1 = false;" in output)
        assertTrue("s = {1" in output)
    }

    @Test
    fun `bool parameters and bool parameter arrays should resolve in arrays and constraints`() {
        val program = parseFlatZinc(
            """
            bool: p = true;
            bool: q = false;
            array[1..2] of bool: bs = [p, q];
            array[1..2] of bool: cs = [bs[2], p];
            var bool: x :: output_var;
            var bool: y :: output_var;
            var bool: z :: output_var = p;
            var bool: w :: output_var = bs[2];
            constraint bool_eq(x, p);
            constraint bool_eq(y, cs[1]);
            solve satisfy;
            """.trimIndent(),
        )

        val result = program.solve()

        val output = writeFlatZincSolution(program, assertIs<SolveResult.Sat>(result).assignment)
        assertTrue("x = true;" in output, output)
        assertTrue("y = false;" in output, output)
        assertTrue("z = true;" in output, output)
        assertTrue("w = false;" in output, output)
    }

    @Test
    fun `interleaved predicate and annotation declarations should parse`() {
        val program = parseFlatZinc(
            """
            predicate custom_a(var int: x);
            annotation custom_ann_a;
            predicate custom_b(var bool: b);
            annotation custom_ann_b(int: k);
            var 1..2: x :: output_var;
            constraint int_eq(x, 2);
            solve satisfy;
            """.trimIndent(),
        )

        val result = program.solve()

        val output = writeFlatZincSolution(program, assertIs<SolveResult.Sat>(result).assignment)
        assertTrue("x = 2;" in output, output)
    }

    @Test
    fun `empty integer ranges should produce unsat int domains and empty set universes`() {
        for (unsat in listOf("var 1..0: x; solve satisfy;", "var {}: x; solve satisfy;")) {
            assertIs<SolveResult.Unsat>(solveFlatZinc(unsat), unsat)
        }
        val emptySetVar = parseFlatZinc("var set of 1..0: s :: output_var; solve satisfy;")
        val setOutput = writeFlatZincSolution(
            emptySetVar,
            assertIs<SolveResult.Sat>(emptySetVar.solve()).assignment,
        )
        assertTrue("s = {};" in setOutput, setOutput)

        val emptyArray = parseFlatZinc("array[1..0] of var 1..0: xs = []; solve satisfy;")
        assertIs<SolveResult.Sat>(emptyArray.solve())
    }

    @Test
    fun `constant float objectives should compile and render their value`() {
        val sources = listOf(
            "solve minimize 1.5;",
            "solve maximize 1.5;",
            "float: c = 1.5; solve minimize c;",
            "float: c = 1.5; solve maximize c;",
        )
        for (source in sources) {
            for (exact in listOf(false, true)) {
                val program = parseFlatZinc(source, exactFloats = exact)
                val solve = program.solve
                val kind = when (solve) {
                    is SolveDirective.Minimize -> solve.kind
                    is SolveDirective.Maximize -> solve.kind
                    SolveDirective.Satisfy -> error("expected optimization directive")
                }
                assertEquals(SolveDirective.ObjKind.Float, kind, source)

                val assignment = assertIs<SolveResult.Sat>(program.solve(), source).assignment
                val output = writeFlatZincSolution(program, assignment, outputObjective = true)

                assertEquals(1.5, assignment.reals.single(), source)
                assertTrue("_objective = 1.5;\n" in output, "$source: $output")
                if (!exact) {
                    assertTrue(output.startsWith("% objective=1.5\n"), "$source: $output")
                } else {
                    assertTrue(
                        output.startsWith("% objective=1.5\n") || output.startsWith("% objective=3/2\n"),
                        "$source: $output",
                    )
                }
            }
        }
    }

    @Test
    fun `var set of int initialized with a finite set should compile to that set`() {
        val cases = listOf(
            "var set of int: x :: output_var = {1, 2}; solve satisfy;" to "x = {1, 2};",
            "var set of int: x :: output_var = 2..4; solve satisfy;" to "x = {2, 3, 4};",
            "var set of int: x :: output_var = {}; solve satisfy;" to "x = {};",
            "set of int: p = {1, 3}; var set of int: x :: output_var = p; solve satisfy;" to "x = {1, 3};",
        )
        for ((source, expected) in cases) {
            val program = parseFlatZinc(source)

            val sat = assertIs<SolveResult.Sat>(program.solve(), source)
            val output = writeFlatZincSolution(program, sat.assignment)

            assertTrue(expected in output, "$source: $output")
        }
    }

    @Test
    fun `uninitialized var set of int should be rejected`() {
        assertFailsWith<FlatZincParseException> {
            parseFlatZinc("var set of int: x; solve satisfy;")
        }
    }
}

package com.eignex.klause.formats.minizinc

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class OznEvaluatorTest {
    private fun render(src: String, cancellation: ExecutionControl = ExecutionControl.Never): String =
        OznEvaluator(OznParser(OznLexer(src).tokenize()).parse()).render(emptyMap(), cancellation)

    private fun meteredControl(limit: Long): ExecutionControl {
        var work = 0L
        return ExecutionControl(Cancellation { work >= limit }, WorkMeter { work += it })
    }

    @Test
    fun `slash should render float division not integer division`() {
        val out = render("output [show(3 / 2)];")
        assertTrue("1.5" in out, out)
    }

    @Test
    fun `range should bind looser than arithmetic in a generator source`() {
        val out = render("output [show([i | i in 1..1+2])];")
        assertTrue("[1, 2, 3]" in out, out)
    }

    @Test
    fun `conjunction should bind tighter than disjunction`() {
        val out = render("output [show(true \\/ false /\\ false)];")
        assertTrue("true" in out, out)
    }

    @Test
    fun `a multi-name array comprehension should be a cartesian product`() {
        val out = render("output [show([i + j | i, j in [10, 20]])];")
        assertTrue("[20, 30, 30, 40]" in out, out)
    }

    @Test
    fun `set rendering should preserve signed 64 bit elements`() {
        val cases = listOf(
            "{2147483648}" to "{2147483648}",
            "{-2147483649, 2147483648, -2147483649}" to "{-2147483649, 2147483648}",
            "{9223372036854775807, -9223372036854775807 - 1}" to
                "{-9223372036854775808, 9223372036854775807}",
            "{2147483647..2147483648}" to "{2147483647, 2147483648}",
            "{9223372036854775806..9223372036854775807}" to "{9223372036854775806, 9223372036854775807}",
            "{i | i in [-2147483649, 2147483648]}" to "{-2147483649, 2147483648}",
        )
        for ((expression, expected) in cases) {
            val out = render("output [show($expression)];")
            assertEquals("$expected\n", out, expression)
        }
    }

    @Test
    fun `range comprehension should preserve values across integer boundaries`() {
        val cases = listOf(
            "2147483647..2147483648" to "[2147483647, 2147483648]",
            "-2147483649..-2147483648" to "[-2147483649, -2147483648]",
            "9223372036854775806..9223372036854775807" to "[9223372036854775806, 9223372036854775807]",
            "(-9223372036854775807 - 1)..-9223372036854775807" to "[-9223372036854775808, -9223372036854775807]",
            "2147483648..2147483647" to "[]",
        )
        for ((range, expected) in cases) {
            val out = render("output [show([i | i in $range])];")
            assertEquals("$expected\n", out, range)
        }
    }

    @Test
    fun `one dimensional constructors should preserve explicit index sets`() {
        val cases = listOf(
            "array1d(0..1, [10,20])[1]" to 20,
            "array1d(5..6, [10,20])[5]" to 10,
            "array1d({6,5}, [10,20])[6]" to 20,
            "array1d(-2147483649..-2147483648, [10,20])[-2147483649]" to 10,
            "array1d(9223372036854775806..9223372036854775807, [10,20])[9223372036854775807]" to 20,
        )
        for ((expression, expected) in cases) {
            val out = render("output [show($expression)];")
            assertEquals("$expected\n", out, expression)
        }
    }

    @Test
    fun `constructors should preserve row major coordinates through six dimensions`() {
        for (dimensions in 2..6) {
            val axes = List(dimensions) { "2147483648..2147483649" }.joinToString(", ")
            val elements = (1..(1 shl dimensions)).joinToString(", ")
            val indices = List(dimensions) { if (it == dimensions - 1) "2147483648" else "2147483649" }
                .joinToString(", ")
            val expression = "array${dimensions}d($axes, [$elements])[$indices]"

            val out = render("output [show($expression)];")

            assertEquals("${(1 shl dimensions) - 1}\n", out, expression)
        }
    }

    @Test
    fun `one argument array coercion should rebase shaped inputs in row major order`() {
        val cases = listOf(
            "array1d(array1d(0..1, [10,20]))[1]" to "10",
            "array1d(array2d(-1..0,5..6,[10,20,30,40]))[3]" to "30",
            "array2d(0..1,0..1,array3d(1..1,1..2,1..2,[10,20,30,40]))[1,0]" to "30",
            "[i | i in array2d(0..1,0..1,[10,20,30,40])]" to "[10, 20, 30, 40]",
        )
        for ((expression, expected) in cases) {
            val out = render("output [show($expression)];")
            assertEquals("$expected\n", out, expression)
        }
    }

    @Test
    fun `array concatenation should rebase explicit index sets`() {
        val out = render("output [show((array1d(5..6,[10,20]) ++ array1d(-2..-1,[30,40]))[3])];")

        assertEquals("30\n", out)
    }

    @Test
    fun `array constructors should accept empty axes with empty elements`() {
        for (dimensions in 1..6) {
            val axes = List(dimensions) { if (it == 0) "{}" else "1..2" }.joinToString(", ")
            val out = render("output [show(array1d(array${dimensions}d($axes, [])))];")
            assertEquals("[]\n", out)
        }
    }

    @Test
    fun `shaped arrays should retain rendering and numeric reductions`() {
        val cases = listOf(
            "show2d(array2d(0..1,5..6,[10,20,30,40]))" to "[|10, 20|30, 40|]",
            "show3d(array3d(1..1,1..2,1..2,[10,20,30,40]))" to "[10, 20, 30, 40]",
            "show(sum(array4d(1..1,1..1,1..1,1..2,[10,20])))" to "30",
            "show(product(array5d(1..1,1..1,1..1,1..1,1..2,[10,20])))" to "200",
            "show(min(array6d(1..1,1..1,1..1,1..1,1..1,1..2,[10,20])))" to "10",
        )
        for ((expression, expected) in cases) {
            val out = render("output [$expression];")
            assertEquals("$expected\n", out, expression)
        }
    }

    @Test
    fun `comprehension generator variables should not leak into later output`() {
        assertFailsWith<OznParseException> { render("output [show([i | i in 1..3]), show(i)];") }
    }

    @Test
    fun `division by zero should be reported as an evaluation error`() {
        for (operator in listOf("div", "mod")) {
            assertFailsWith<OznParseException> { render("output [show(4 $operator 0)];") }
        }
    }

    @Test
    fun `an over-range integer literal should be a parse error`() {
        assertFailsWith<OznParseException> { render("output [show(99999999999999999999)];") }
    }

    @Test
    fun `out of bounds subscripts should not alias valid elements`() {
        val expressions = listOf(
            "[10][4294967297]",
            "[10][-4294967295]",
            "[10][0]",
            "[10][2]",
            "[][1]",
            "array1d(5..6,[10,20])[1]",
            "array2d(1..2,1..2,[10,20,30,40])[1,3]",
            "array2d(1..2,1..2,[10,20,30,40])[2,0]",
            "array3d(1..2,1..2,1..2,[1,2,3,4,5,6,7,8])[1,1,3]",
            "array3d(1..2,1..2,1..2,[1,2,3,4,5,6,7,8])[1,3,1]",
        )
        for (expression in expressions) {
            assertFailsWith<OznParseException>(expression) { render("output [show($expression)];") }
        }
        assertEquals("20\n", render("output [show(array2d(1..2,1..2,[10,20,30,40])[1,2])];"))
    }

    @Test
    fun `array subscripts should require exactly the declared dimensions`() {
        for (dimensions in 1..6) {
            val axes = List(dimensions) { "1..1" }.joinToString(", ")
            val arities = listOf(maxOf(1, dimensions - 1), dimensions + 1).filter { it != dimensions }
            for (arity in arities) {
                val indices = List(arity) { "1" }.joinToString(", ")
                val expression = "array${dimensions}d($axes, [10])[$indices]"
                assertFailsWith<OznParseException>(expression) { render("output [show($expression)];") }
            }
            val exact = List(dimensions) { "1" }.joinToString(", ")
            assertEquals("10\n", render("output [show(array${dimensions}d($axes, [10])[$exact])];"))
        }
    }

    @Test
    fun `array constructors should require matching element cardinalities`() {
        for (dimensions in 1..6) {
            val axes = List(dimensions) { if (it == 0) "1..2" else "1..1" }.joinToString(", ")
            for (elements in listOf("[]", "[10]", "[10,20,30]")) {
                val expression = "array${dimensions}d($axes, $elements)"
                assertFailsWith<OznParseException>(expression) { render("output [show($expression)];") }
            }
            render("output [show(array${dimensions}d($axes, [10,20]))];")
        }
    }

    @Test
    fun `malformed array constructors and subscripts should report evaluation errors`() {
        val expressions = listOf(
            "array1d()",
            "array2d(1..1,[10])",
            "array3d(1..1,1..1,1..1,[10], [20])",
            "array1d(1..1,10)",
            "array1d(1,[10])",
            "array1d({1,3},[10,20])",
            "[10][true]",
            "10[1]",
        )
        for (expression in expressions) {
            assertFailsWith<OznParseException> { render("output [show($expression)];") }
        }
    }

    @Test
    fun `overflowing ranges and array shapes should fail before materialization`() {
        val expressions = listOf(
            "{(-9223372036854775807 - 1)..9223372036854775807}",
            "array1d(0..2147483647,[])",
            "array2d(1..65536,1..65536,[])",
            "array3d(1..2147483647,1..2147483647,1..2147483647,[])",
            "array6d(1..65536,1..65536,1..65536,1..65536,1..65536,1..65536,[])",
            "show2d(array2d(1..2147483647,1..0,[]))",
        )
        for (expression in expressions) {
            assertFailsWith<OznParseException>(expression) { render("output [show($expression)];") }
        }
    }

    @Test
    fun `large materializations should follow caller cancellation budgets`() {
        val expressions = listOf(
            "{0..1000000}",
            "[i | i in 0..1000000]",
            "[i+j | i,j in 1..1001]",
            "showJSON(array3d(1..1001, 1..1001, 1..0, []))",
            "show_int(1000001, 7)",
            "show_float(0, 100001, 1.5)",
        )
        for (expression in expressions) {
            assertFailsWith<CancellationException>(expression) {
                render("output [show($expression)];", meteredControl(10_000L))
            }
        }
    }

    @Test
    fun `formatting past the old fixed ceilings succeeds under an open budget`() {
        assertEquals(" ".repeat(1_000_000) + "7\n", render("output [show_int(1000001, 7)];"))
        assertEquals("0." + "0".repeat(100_001) + "\n", render("output [show_float(0, 100001, 0.0)];"))
    }

    @Test
    fun `comprehension past the old work ceiling succeeds under an open budget`() {
        assertEquals("[]\n", render("output [show([0 | i in 1..1001, j in 1..1001 where false])];"))
    }

    @Test
    fun `integer arithmetic overflow should report an evaluation error`() {
        val expressions = listOf(
            "9223372036854775807 + 1",
            "(-9223372036854775807 - 1) - 1",
            "9223372036854775807 * 2",
            "-(-9223372036854775807 - 1)",
            "abs(-9223372036854775807 - 1)",
            "(-9223372036854775807 - 1) div -1",
            "sum([9223372036854775807, 1])",
            "product([9223372036854775807, 2])",
        )
        for (expression in expressions) {
            assertFailsWith<OznParseException>(expression) { render("output [show($expression)];") }
        }
        assertEquals("9223372036854775807\n", render("output [show(sum([9223372036854775806, 1]))];"))
    }

    @Test
    fun `top level declarations should resolve lexically rather than under caller locals`() {
        val cases = listOf(
            "int: i = 7; int: a = i; output [show([a | i in 1..2])];" to "[7, 7]\n",
            "int: i = 7; int: a = i; output [show(let { int: i = 99; } in a)];" to "7\n",
            "int: i = 7; output [show([let { int: b = i + 1; } in b | i in 1..2])];" to "[2, 3]\n",
        )
        for ((source, expected) in cases) {
            assertEquals(expected, render(source), source)
        }
        assertFailsWith<OznParseException> {
            render("int: a = b; int: b = a; output [show(a)];")
        }
    }

    @Test
    fun `formatting builtins should honor width precision JSON and DZN encoding`() {
        val cases = listOf(
            """output [show_int(4, 7)];""" to "   7\n",
            """output [show_int(-4, 7)];""" to "7   \n",
            """output [show_float(6, 2, 3.5)];""" to "  3.50\n",
            """output [show_float(-6, 2, 3.5)];""" to "3.50  \n",
            """output [show_float(0, 0, 2.5)];""" to "2\n",
            """output [show_float(0, 0, 3.5)];""" to "4\n",
            """output [show_float(0, 2, -0.05)];""" to "-0.05\n",
            """output [format(5, 2, 1.5)];""" to " 1.50\n",
            """output [format(0, 2, 7)];""" to "7\n",
            """output [format(0, 0, 9007199254740993)];""" to "9007199254740993\n",
            """output [format(0, 4, true)];""" to "true\n",
            """output [format(0, 20, [1, 2])];""" to "[1, 2]\n",
            """output [format_justify_string(-4, "ab")];""" to "ab  \n",
            """output [format_justify_string(5, 2, "abcd")];""" to "   ab\n",
            """output [showJSON("a\"b\nc")];""" to '"' + """a\"b\nc""" + "\"\n",
            """output [showJSON(array2d(1..2, 1..2, [1, 2, 3, 4]))];""" to "[[1, 2], [3, 4]]\n",
            """output [showJSON({1, 2, 4})];""" to """{"set": [[1, 2], 4]}""" + "\n",
            """output [show_json(1..3)];""" to """{"set": [[1, 3]]}""" + "\n",
            """output [showDzn("a\"b")];""" to '"' + """a\"b""" + "\"\n",
            """output [showDzn(array1d(0..1, [10, 20]))];""" to "array1d(0..1, [10, 20])\n",
        )
        for ((source, expected) in cases) {
            assertEquals(expected, render(source), source)
        }
        assertFailsWith<OznParseException> { render("output [show_float(0, -1, 1.0)];") }
    }

    @Test
    fun `multi generator comprehensions should cancel when cumulative work exceeds the caller budget`() {
        val expressions = listOf(
            "[0 | i in 1..1001, j in 1..1001 where false]",
            "[0 | i in 1..1000, j in 1..1000, k in 1..1000 where false]",
            "[[0 | j in 1..1001 where false] | i in 1..1001]",
        )
        for (expression in expressions) {
            assertFailsWith<CancellationException>(expression) {
                render("output [show($expression)];", meteredControl(10_000L))
            }
        }
    }

    @Test
    fun `boolean equivalence and xor should evaluate with MiniZinc precedence`() {
        val cases = listOf(
            "true xor false" to "true",
            "true xor true" to "false",
            "true <-> true" to "true",
            "true <-> false" to "false",
            "false -> false <-> false" to "false",
            "true xor false /\\ false" to "true",
        )
        for ((expression, expected) in cases) {
            assertEquals("$expected\n", render("output [show($expression)];"), expression)
        }
    }

    @Test
    fun `set binary operators should evaluate with intersection tighter than union and diff`() {
        val cases = listOf(
            "1..3 diff {2}" to "{1, 3}",
            "1..2 union 3..4" to "{1, 2, 3, 4}",
            "{1, 2} union {2, 4}" to "{1, 2, 4}",
            "1..3 intersect 2..4" to "{2, 3}",
            "{1, 2} symdiff {2, 3}" to "{1, 3}",
            "{1} union 1..3 intersect 2..4" to "{1, 2, 3}",
        )
        for ((expression, expected) in cases) {
            assertEquals("$expected\n", render("output [show($expression)];"), expression)
        }
    }

    @Test
    fun `set relations and equality should bind with relations tighter than equality`() {
        val cases = listOf(
            "{1, 2} subset 1..3" to "true",
            "1..3 superset {1, 4}" to "false",
            "true = {1} subset {1, 2}" to "true",
            "true = 2 in 1..3" to "true",
            "1..3 diff {2} = {1, 3}" to "true",
            "1..3 diff {2} != {1, 2}" to "true",
        )
        for ((expression, expected) in cases) {
            assertEquals("$expected\n", render("output [show($expression)];"), expression)
        }
    }

    @Test
    fun `min and max should reduce sets and ranges without class cast errors`() {
        val cases = listOf(
            "min({5, 2, 4})" to "2",
            "max({5, 2, 4})" to "5",
            "min(3..9)" to "3",
            "max(3..9)" to "9",
            "min({-9223372036854775807, 42})" to "-9223372036854775807",
            "max({-9223372036854775807, 42})" to "42",
        )
        for ((expression, expected) in cases) {
            assertEquals("$expected\n", render("output [show($expression)];"), expression)
        }
        for (invalid in listOf("min({})", "max({})", "min(5..2)", "max(5..2)", "min(\"a\")")) {
            assertFailsWith<OznParseException>(invalid) { render("output [show($invalid)];") }
        }
    }

    @Test
    fun `minizinc indexed comprehension output models should render 2d and custom index arrays`() {
        val twoDim = """
            output ["a = \n", let {
                array [int] of string: r = [],
                array [int] of string: c = [],
                array [int,int] of string: g = [
                    (i, j) : showDzn(a[i, j]) | i in index_set_1of2(a), j in index_set_2of2(a)
                ]
            } in (show2d_indexed(r, c, g)), ";\n"];
            array [1..6] of int: flat;
            array [1..2,1..3] of int: a = array2d(1..2, 1..3, flat);
        """.trimIndent()
        val twoDimOut = OznEvaluator(OznParser(OznLexer(twoDim).tokenize()).parse()).render(
            mapOf("flat" to OznValue.ArrayV(listOf(1L, 2L, 3L, 4L, 5L, 1L).map(OznValue::IntV))),
        )
        assertEquals(listOf("a = ", "[| 1, 2, 3", " | 4, 5, 1", " |];", "").joinToString("\n"), twoDimOut)

        val customOneDim = """
            output ["a = ", let {
                array [int] of string: idx = [showDzn(i) | i in index_set(a)],
                array [int] of string: vals = [showDzn(a[j]) | j in index_set(a)]
            } in (show_indexed(idx, vals)), ";\n"];
            array [1..3] of int: flat;
            array [0..2] of int: a = array1d(0..2, flat);
        """.trimIndent()
        val customOneDimOut = OznEvaluator(OznParser(OznLexer(customOneDim).tokenize()).parse()).render(
            mapOf("flat" to OznValue.ArrayV(listOf(1L, 2L, 3L).map(OznValue::IntV))),
        )
        assertEquals("a = [0: 1, 1: 2, 2: 3];\n", customOneDimOut)

        val customTwoDim = """
            output ["a = \n", let {
                array [int] of string: r = [i : showDzn(i) | i in index_set_1of2(a)],
                array [int] of string: c = [j : showDzn(j) | j in index_set_2of2(a)],
                array [int,int] of string: g = [
                    (i, j) : showDzn(a[i, j]) | i in index_set_1of2(a), j in index_set_2of2(a)
                ]
            } in (show2d_indexed(r, c, g)), ";\n"];
            array [1..4] of int: flat;
            array [2..3,10..11] of int: a = array2d(2..3, 10..11, flat);
        """.trimIndent()
        val customTwoDimOut = OznEvaluator(OznParser(OznLexer(customTwoDim).tokenize()).parse()).render(
            mapOf("flat" to OznValue.ArrayV(listOf(1L, 2L, 3L, 4L).map(OznValue::IntV))),
        )
        assertEquals(
            listOf("a = ", "[|    10: 11: ", " | 2:  1,  2", " | 3:  3,  4", " |];", "").joinToString("\n"),
            customTwoDimOut,
        )
    }

    @Test
    fun `minizinc enum function items should render scalar set array and constructor outputs`() {
        val enumOzn = """
            output [
                "c = ", _toString_Color(c, true, false), ";\n",
                "s = ", _toString_Color(s, true, false), ";\n",
                "cs = ", _toString_Color(cs, true, false), ";\n"
            ];
            function string : _toString_Color(array [${"$"}U] of opt Color: a, bool: dzn, bool: json) =
                let {array [int] of opt Color: flat = array1d(a)} in
                (("[" ++ join(", ", [_toString_Color(flat[i], dzn, json) | i in index_set(flat)])) ++ "]");
            function string : _toString_Color(opt set of Color: x, bool: dzn, bool: json) =
                if absent(x) then if json then "null" else "<>" endif
                else ((("{" ++ if json then "\"set\":[" else "" endif) ++
                    join(", ", [_toString_Color(e, dzn, json) | e in deopt(x)])) ++
                    if json then "]" else "" endif) ++ "}" endif;
            function string : _toString_Color(opt int: x, bool: dzn, bool: json) =
                if occurs(x) then
                    if dzn then showDznId(_enum_to_string_0_Color[deopt(x)])
                    elseif json then ("{\"e\":" ++ show(_enum_to_string_0_Color[deopt(x)])) ++ "}"
                    else _enum_to_string_0_Color[deopt(x)] endif
                else if json then "null" else "<>" endif endif;
            set of int: Color = 1..3;
            array [1..3] of string: _enum_to_string_0_Color = ["Red", "a b", "if"];
            int: c;
            set of int: s;
            array [1..2] of int: cs;
        """.trimIndent()
        val rendered = OznEvaluator(OznParser(OznLexer(enumOzn).tokenize()).parse()).render(
            mapOf(
                "c" to OznValue.IntV(2),
                "s" to OznValue.SetV(longArrayOf(1, 3)),
                "cs" to OznValue.ArrayV(listOf(OznValue.IntV(1), OznValue.IntV(2))),
            ),
        )
        assertEquals(
            """
                c = 'a b';
                s = {Red, 'if'};
                cs = [Red, 'a b'];
            """.trimIndent() + "\n",
            rendered,
        )

        val ctorOzn = """
            output ["e = ", _toString_E(e, true, false), ";\n"];
            function string : _toString_E(opt E: x, bool: dzn, bool: json) =
                if absent(x) then "<>"
                else (showDznId("C") ++ "(" ++ '_inner'('C_inv'(x), dzn, json)) ++ ")" endif;
            function string : '_inner'(opt int: x, bool: dzn, bool: json) = show(x);
            function opt _cid : 'C_inv'(opt E: x) =
                if occurs(x) then 'C_inv'(deopt(x)) else to_enum(_cid, <>) endif;
            function _cid : 'C_inv'(E: x) = to_enum(_cid, x - 0);
            set of int: _cid = 1..3;
            set of int: E = 1..3;
            int: e;
        """.trimIndent()
        val ctorOut = OznEvaluator(OznParser(OznLexer(ctorOzn).tokenize()).parse()).render(
            mapOf("e" to OznValue.IntV(2)),
        )
        assertEquals("e = C(2);\n", ctorOut)
    }

    @Test
    fun `scalar function overloads should dispatch by scalar type and reject ambiguous matches`() {
        val overloaded = """
            output [
                f(1), " ", f(true), " ", f(1.5), " ", f("ok"), " ",
                coerce(1), " ", f(asFloat(1)), " ", showFirst([1]), " ",
                show(asFloatArray([2])), " ", pickEmpty([]), " ",
                forwardOpt(1), " ", forwardDeopt(1), " ", pickOpt(returnOpt()), " ",
                f(if true then 1 else 2.0 endif), " ", pickOpt(if true then 1 else <> endif), " ",
                f([1, 2.0][1]), " ", show(first(1, 2.0)), " ", f(first(1, 2.0)), " ",
                showInRange(1), " ", byRank(array2d(1..1, 1..1, [1]))
            ];
            float: lo = 0.0;
            float: hi = 2.0;
            function string : f(int: x) = "int";
            function string : f(bool: x) = "bool";
            function string : f(float: x) = "float";
            function string : f(string: x) = "string";
            function string : coerce(float: x) = f(x);
            function float : asFloat(int: x) = x;
            function string : showFirst(array [int] of float: xs) = show(xs[1]);
            function array [int] of float : asFloatArray(array [int] of int: xs) = xs;
            function string : pickEmpty(array [int] of int: xs) = "nonopt";
            function string : pickEmpty(array [int] of opt int: xs) = "opt";
            function string : pickOpt(int: x) = "int";
            function string : pickOpt(opt int: x) = "opt";
            function string : forwardOpt(opt int: x) = pickOpt(x);
            function string : forwardDeopt(opt int: x) = pickOpt(deopt(x));
            function opt int : returnOpt() = 1;
            function ${"$"}T : first(${"$"}T: x, ${"$"}T: y) = x;
            function string : showInRange(lo..hi: x) = show(x);
            function string : byRank(array [int] of int: x) = "one";
            function string : byRank(array [int,int] of float: x) = "two:" ++ show(x[1, 1]);
        """.trimIndent()
        assertEquals(
            "int bool float string float float 1.0 [2.0] nonopt opt int opt float opt float 1.0 float 1.0 two:1.0\n",
            render(overloaded),
        )

        val ambiguous = """
            output [g(1)];
            function string : g(int: x) = "first";
            function string : g(int: x) = "second";
        """.trimIndent()
        assertFailsWith<OznParseException> { render(ambiguous) }

        val mismatchedTypeVar = """
            output [show(first(1, "a"))];
            function ${"$"}T : first(${"$"}T: x, ${"$"}T: y) = x;
        """.trimIndent()
        assertFailsWith<OznParseException> { render(mismatchedTypeVar) }

        val unresolvedDomain = """
            output [h(1)];
            function string : h(UnknownDomain: x) = show(x);
        """.trimIndent()
        assertFailsWith<OznParseException> { render(unresolvedDomain) }
    }

    @Test
    fun `card on a large range should compute cardinality without materializing`() {
        assertEquals("3000000000\n", render("output [show(card(1..3000000000))];"))
        assertEquals("0\n", render("output [show(card(5..2))];"))
    }

    @Test
    fun `string_length should count Unicode code points rather than UTF-16 code units`() {
        val surrogatePair = "\uD83D\uDE00"
        assertEquals("1\n", render("output [show(string_length(\"$surrogatePair\"))];"))
        assertEquals("3\n", render("output [show(string_length(\"a${surrogatePair}b\"))];"))
    }

    @Test
    fun `output array comprehension should not repeat top level array binding resolution per element`() {
        fun renderCountingLookups(n: Int): Pair<Int, String> {
            val ozn = """
                array [1..$n] of int: x;
                output [show(x[i]) ++ " " | i in 1..$n];
            """.trimIndent()
            val evaluator = OznEvaluator(OznParser(OznLexer(ozn).tokenize()).parse())
            val array = OznValue.ArrayV(List(n) { OznValue.IntV((it and 1).toLong()) })
            var lookups = 0
            val rendered = evaluator.render(
                resolveBinding = { name ->
                    lookups++
                    if (name == "x") array else null
                },
            )
            return lookups to rendered
        }

        val (smallLookups, smallRendered) = renderCountingLookups(20)
        val (largeLookups, largeRendered) = renderCountingLookups(20_000)

        assertEquals(smallLookups, largeLookups)
        assertEquals("0 1 ".repeat(10) + "\n", smallRendered)
        assertEquals("0 1 ".repeat(10_000) + "\n", largeRendered)
    }

    @Test
    fun `coerced top level output array should render within a linear work budget`() {
        val n = 2_000
        val ozn = """
            array [1..$n] of opt int: x;
            output [show(x[i]) ++ " " | i in 1..$n];
        """.trimIndent()
        val evaluator = OznEvaluator(OznParser(OznLexer(ozn).tokenize()).parse())
        val array = OznValue.ArrayV(List(n) { OznValue.IntV((it and 1).toLong()) })

        val rendered = evaluator.render(mapOf("x" to array), meteredControl(20_000L))

        assertEquals("0 1 ".repeat(n / 2) + "\n", rendered)
    }
}

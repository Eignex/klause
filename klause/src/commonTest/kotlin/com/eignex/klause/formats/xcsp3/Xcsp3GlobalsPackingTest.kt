package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.global.BinPacking
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.maintainedState
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Move
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class Xcsp3GlobalsPackingTest {

    @Test
    fun `three unit cubes cannot fit in a two cell strip before branching`() {
        val parsed = parse(
            "<noOverlap><origins>(x,o,o)(y,o,o)(z,o,o)</origins>" +
                "<lengths>(1,1,1)(1,1,1)(1,1,1)</lengths></noOverlap>",
            """<var id="o">0</var><var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>""",
        )

        val result = parsed.problem.propagate()

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `strict box separation rejects an interior zero length on every rank`() {
        for (dimension in listOf(2, 3)) {
            val inner = List(dimension) { "y" }.joinToString(",")
            val outer = List(dimension) { "x" }.joinToString(",")
            val size = List(dimension) { "3" }.joinToString(",")
            val thin = List(dimension) { if (it == 0) "0" else "1" }.joinToString(",")
            val parsed = parse(
                """<noOverlap zeroIgnored="false"><origins>($outer)($inner)</origins>""" +
                    "<lengths>($size)($thin)</lengths></noOverlap>",
                """<var id="x">0</var><var id="y">1</var>""",
            )

            assertTrue(solutions(parsed, 2).isEmpty())
        }
    }

    @Test
    fun `bin packing should enforce loads and limits beyond the 32-bit index range`() {
        for (capacity in listOf("<loads>0 0</loads>", "<limits>1 1</limits>")) {
            val parsed = parse(
                """<binPacking startIndex="2147483647"><list>x</list><sizes>2</sizes>$capacity</binPacking>""",
                """<var id="x">2147483648</var>""",
            )

            assertTrue(solutions(parsed, 1).isEmpty(), capacity)
        }
    }

    @Test
    fun `strict bin packing conditions should preserve negative limits without wrapping`() {
        val parsed = parse(
            "<binPacking><list>x y</list><sizes>1 1</sizes>" +
                "<condition>(lt,-2147483648)</condition></binPacking>",
            """<var id="x">0..1</var><var id="y">0..1</var>""",
        )

        assertEquals(emptySet(), solutions(parsed, 2))
    }

    @Test
    fun `strict bin packing condition overflowing signed 64-bit bounds should be rejected`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            parse(
                "<binPacking><list>x y</list><sizes>1 1</sizes>" +
                    "<condition>(lt,-9223372036854775808)</condition></binPacking>",
                """<var id="x">0..1</var><var id="y">0..1</var>""",
            )
        }
    }

    @Test
    fun `three dimensional no overlap should ignore boxes only when a length vanishes`() {
        val parsed = parse(
            """
            <noOverlap zeroIgnored="true">
                <origins>(x,x,x)(y,y,y)</origins>
                <lengths>(3,3,3)(1,d,1)</lengths>
            </noOverlap>
            """.trimIndent(),
            """<var id="x">0</var><var id="y">1</var><var id="d">0..1</var>""",
        )

        assertEquals(setOf(listOf(0L, 1L, 0L)), solutions(parsed, 3))
    }

    @Test
    fun `cumulative with strict variable capacity should reject simultaneous load equal to capacity`() {
        val vars = """<var id="s0">0</var><var id="s1">0</var><var id="c">2</var>"""
        val strict = parse(unitCumulative("lt"), vars)
        val nonStrict = parse(unitCumulative("le"), vars)

        assertEquals(emptySet(), solutions(strict, 3))
        assertEquals(setOf(listOf(0L, 0L, 2L)), solutions(nonStrict, 3))
    }

    @Test
    fun `cumulative with strict variable capacity should preserve shifted feasible schedules`() {
        val cases = listOf(
            Triple(
                """<var id="s0">0..1</var><var id="s1">0..1</var><var id="c">2</var>""",
                setOf(listOf(0L, 1L, 2L), listOf(1L, 0L, 2L)),
                "non-overlapping under c=2",
            ),
            Triple(
                """<var id="s0">0</var><var id="s1">0</var><var id="c">0..3</var>""",
                setOf(listOf(0L, 0L, 3L)),
                "simultaneous requires c=3",
            ),
            Triple(
                """<var id="s0">0</var><var id="s1">0</var><var id="c">-1..0</var>""",
                emptySet(),
                "non-positive capacity is infeasible",
            ),
        )
        for ((vars, expected, label) in cases) {
            val parsed = parse(unitCumulative("lt"), vars)

            assertEquals(expected, solutions(parsed, 3), label)
        }
    }

    @Test
    fun `bin packing channels should follow item moves in every capacity form`() {
        for ((capacity, expectedCost, hasChannels) in listOf(
            Triple("<limits>3 3</limits>", 2L, false),
            Triple("<limits>3 4</limits>", 1L, true),
            Triple("<condition>(le,3)</condition>", 2L, false),
            Triple("<loads>l0 l1</loads>", 4L, true),
        )) {
            val parsed = parse(
                "<binPacking><list>x y</list><sizes>2 3</sizes>$capacity</binPacking>",
                """
                <var id="x">0..1</var><var id="y">0..1</var>
                <var id="l0">0..5</var><var id="l1">0..5</var>
                """.trimIndent(),
            )
            val state = if (hasChannels) {
                sweptState(parsed, mapOf("x" to 0L, "y" to 1L, "l0" to 2L, "l1" to 3L))
            } else {
                LocalSearchState(LocalSearchModel.open(parsed.problem), Random(5)).also { st ->
                    st.assignment.setInt(parsed.intVarNames.getValue("x"), 0L)
                    st.assignment.setInt(parsed.intVarNames.getValue("y"), 1L)
                    st.recompute()
                }
            }
            val move = Move.IntSet(parsed.intVarNames.getValue("x"), 1)
            val predicted = state.netDelta(move)

            state.apply(move)

            assertEquals(expectedCost, state.cost)
            assertEquals(expectedCost, predicted)
        }
    }

    @Test
    fun `bin packing loads and extremum deviations should follow item moves without violations`() {
        val parsed = parse(
            """
            <binPacking><list>x y</list><sizes>2 3</sizes><loads>l[]</loads></binPacking>
            <maximum><list>sub(l[0],2) sub(2,l[0])</list><condition>(eq,d)</condition></maximum>
            """.trimIndent(),
            """
            <var id="x">0..1</var><var id="y">0..1</var>
            <array id="l" size="[2]">0..5</array><var id="d">0..5</var>
            """.trimIndent(),
        )
        val problem = parsed.problem
        val inferred = DefinitionalSweep.infer(problem, parsed.definedVars)
        for (sweep in listOf(
            DefinitionalSweep.withSource(problem, inferred, parsed.definitionHints, ExecutionControl.Never),
            DefinitionalSweep.fromSource(problem, parsed.definitionHints),
        ).map { assertNotNull(it) }) {
            val state = sweep.maintainedState(problem, seed = 5, factors = problem.factors)
            val names = parsed.intVarNames

            for ((item, period) in listOf("x" to 1L, "y" to 1L, "x" to 0L)) {
                val move = Move.IntSet(names.getValue(item), period)
                val predicted = state.netDelta(move)

                state.apply(move)

                val load = state.assignment.intValue(names.getValue("l[0]"))
                assertEquals(5L - load, state.assignment.intValue(names.getValue("l[1]")))
                assertEquals(abs(load - 2L), state.assignment.intValue(names.getValue("d")))
                assertEquals(0L, predicted)
                assertEquals(0L, state.cost)
            }
        }
    }

    @Test
    fun `bin packing and equality terms should share one indicator per variable value`() {
        val parsed = Xcsp3.parse(
            """
            <instance><variables><var id="x">0..1</var><var id="y">0..1</var>
            <array id="a" size="[2]">0..3</array><array id="b" size="[2]">0..1</array></variables><constraints>
            <binPacking><list>x y</list><sizes>1 2</sizes><loads>a[]</loads></binPacking>
            <binPacking><list>x</list><sizes>1</sizes><loads>b[]</loads></binPacking>
            </constraints><objectives><minimize type="sum">eq(x,1) eq(1,y)</minimize></objectives></instance>
            """.trimIndent(),
        )

        assertEquals(4, parsed.problem.numBoolVars)
        assertEquals(
            setOf(listOf(0L, 0L, 3L, 0L, 1L, 0L), listOf(0L, 1L, 1L, 2L, 1L, 0L),
                listOf(1L, 0L, 2L, 1L, 0L, 1L), listOf(1L, 1L, 0L, 3L, 0L, 1L)),
            solutions(parsed, 6),
        )
    }

    @Test
    fun `an affine packing index should follow a joint coordinate move`() {
        val parsed = parse(
            """
            <intension>eq(index,add(mul(2,day),theater))</intension>
            <binPacking><list>index</list><sizes>2</sizes><limits>3 3 3 4</limits></binPacking>
            """.trimIndent(),
            """<var id="day">0..1</var><var id="theater">0..1</var><var id="index">0..3</var>""",
        )
        val state = sweptState(parsed, mapOf("day" to 0L, "theater" to 0L))
        val move = Move.Compound(
            listOf(
                Move.IntSet(parsed.intVarNames.getValue("day"), 1),
                Move.IntSet(parsed.intVarNames.getValue("theater"), 1),
            ),
        )
        val predicted = state.netDelta(move)

        state.apply(move)

        assertEquals(3L, state.assignment.intValue(parsed.intVarNames.getValue("index")))
        assertEquals(0L, predicted)
        assertEquals(0L, state.cost)
    }

    @Test
    fun `Boolean packing repairs should move source items after binary lowering`() {
        for ((size, capacity) in listOf(1 to 1, 2 to 3, 1 to 2)) {
            val limits = List(33) { if (it == 0) capacity + 1 else capacity }.joinToString(" ")
            val parsed = parse(
                "<binPacking><list>x y z</list><sizes>$size $size $size</sizes><limits>$limits</limits></binPacking>",
                """<var id="x">0..32</var><var id="y">0..32</var><var id="z">0..32</var>""",
            )
            val source = parsed.problem
            val lowered = Presolver.runInternal(
                source.bake(), PresolveConfig.parse("off,+binary-columns"), runBinarySubstitution = true,
            ).problem
            val state = LocalSearchState(lowered, Random(5))
            for (name in listOf("x", "y", "z")) state.assignment.setInt(parsed.intVarNames.getValue(name), 16)
            val sweep = assertNotNull(DefinitionalSweep.infer(source, parsed.definedVars))
            state.invariants = sweep.network(lowered.numIntVars, lowered.numBoolVars)
            sweep.sweep(state.assignment, state.rootDomains, lowered.factors)
            state.recompute()
            for (id in state.factors.indices) state.factors[id].proposeRepairMoves(state, id, state.moveSink)
            val move = state.moveSink.list.minBy { state.netDelta(it) }
            val before = state.cost
            val predicted = state.netDelta(move)

            state.apply(move)

            assertTrue(state.cost < before)
            assertEquals(before + predicted, state.cost)
        }
    }

    @Test
    fun `bin packing condition over wide bin labels should parse compactly without spanning gaps`() {
        val parsed = parse(
            "<binPacking><list>x y</list><sizes>2 3</sizes><condition>(le,3)</condition></binPacking>",
            """<var id="x">0 1000000000</var><var id="y">0 1000000000</var>""",
        )
        assertEquals(1, parsed.problem.factors.filterIsInstance<BinPacking>().size)
        assertEquals(0, parsed.problem.numBoolVars)

        val x = parsed.intVarNames.getValue("x")
        val y = parsed.intVarNames.getValue("y")
        val baked = parsed.problem.bake()
        assertIs<SolveResult.Unsat>(baked.solve(x to 0L, y to 0L))
        assertIs<SolveResult.Sat>(baked.solve(x to 0L, y to 1_000_000_000L))

        var polls = 0
        val cancelled = parsed.problem.structurallyPresolved(ExecutionControl { ++polls > 2 })
        assertEquals(1, parsed.problem.factors.filterIsInstance<BinPacking>().size)
        assertEquals(1, cancelled.factors.filterIsInstance<BinPacking>().size)

        val completed = parsed.problem.structurallyPresolved()
        assertEquals(0, completed.factors.filterIsInstance<BinPacking>().size)
        val presolvedBaked = completed.bake()
        assertIs<SolveResult.Unsat>(presolvedBaked.solve(x to 1_000_000_000L, y to 1_000_000_000L))
        assertIs<SolveResult.Sat>(presolvedBaked.solve(x to 0L, y to 1_000_000_000L))
    }

    @Test
    fun `uniform bin packing limits should emit one native BinPacking factor`() {
        val parsed = parse(
            "<binPacking><list>x y</list><sizes>2 3</sizes><limits>3 3</limits></binPacking>",
            """<var id="x">0..1</var><var id="y">0..1</var>""",
        )

        val factor = assertIs<BinPacking>(factorsOf(parsed).single())
        assertEquals(2, parsed.problem.numIntVars)
        assertEquals(0, parsed.problem.numBoolVars)
        assertEquals(3L, factor.capacity)
        assertEquals(setOf(listOf(0L, 1L), listOf(1L, 0L)), solutions(parsed, 4))
    }

    @Test
    fun `2D noOverlap with constant lengths should keep constant axes without aux vars`() {
        val parsed = parse(
            "<noOverlap><origins>(x0,y0)(x1,y1)</origins><lengths>(2,3)(1,2)</lengths></noOverlap>",
            """
            <var id="x0">0..3</var><var id="y0">0..3</var>
            <var id="x1">0..3</var><var id="y1">0..3</var>
            """.trimIndent(),
        )

        val diffn = assertIs<Diffn>(factorsOf(parsed).single())
        assertEquals(4, parsed.problem.numIntVars)
        assertNull(diffn.widthVars)
        assertNull(diffn.heightVars)
        assertContentEquals(longArrayOf(2L, 1L), diffn.widths)
        assertContentEquals(longArrayOf(3L, 2L), diffn.heights)

        val mixed = parse(
            "<noOverlap><origins>(x0,y0)(x1,y1)</origins><lengths>(2,h0)(1,h1)</lengths></noOverlap>",
            """
            <var id="x0">0..3</var><var id="y0">0..3</var>
            <var id="x1">0..3</var><var id="y1">0..3</var>
            <var id="h0">1..2</var><var id="h1">1..2</var>
            """.trimIndent(),
        )
        val mixedDiffn = assertIs<Diffn>(factorsOf(mixed).single())
        assertEquals(6, mixed.problem.numIntVars)
        assertNull(mixedDiffn.widthVars)
        assertNotNull(mixedDiffn.heightVars)
        assertContentEquals(longArrayOf(2L, 1L), mixedDiffn.widths)
    }

    @Test
    fun `cumulative with negative effective capacity should be unsatisfiable`() {
        val taskVars = """<var id="s0">0</var><var id="s1">1</var>"""
        for (condition in listOf("(lt,0)", "(le,-1)")) {
            val parsed = parse(
                """<cumulative><origins>s0 s1</origins><lengths>1 1</lengths><heights>1 1</heights>
                    <condition>$condition</condition></cumulative>""",
                taskVars,
            )

            assertEquals(emptySet(), solutions(parsed, 2), condition)
        }
        val negCapVar = parse(
            unitCumulative("le"),
            """<var id="s0">0</var><var id="s1">1</var><var id="c">-2..-1</var>""",
        )
        assertEquals(emptySet(), solutions(negCapVar, 3))

        val zeroHeight = parse(
            """<cumulative><origins>s0</origins><lengths>1</lengths><heights>0</heights>
                <condition>(le,c)</condition></cumulative>""",
            """<var id="s0">0</var><var id="c">-1..1</var>""",
        )
        assertEquals(setOf(listOf(0L, 0L), listOf(0L, 1L)), solutions(zeroHeight, 2))
    }

    @Test
    fun `cumulative should reject variable lengths and heights with negative lower bounds`() {
        val negativeHeight = """<cumulative><origins>s0</origins><lengths>1</lengths><heights>h</heights>
            <condition>(le,2)</condition></cumulative>"""
        assertFailsWith<UnsupportedXcsp3Exception> {
            parse(negativeHeight, """<var id="s0">0</var><var id="h">-1..2</var>""")
        }
        val negativeLength = """<cumulative><origins>s0</origins><lengths>d</lengths><heights>1</heights>
            <condition>(le,2)</condition></cumulative>"""
        assertFailsWith<UnsupportedXcsp3Exception> {
            parse(negativeLength, """<var id="s0">0</var><var id="d">-1..2</var>""")
        }
    }

    private fun unitCumulative(comparison: String): String = """
        <cumulative>
          <origins>s0 s1</origins>
          <lengths>1 1</lengths>
          <heights>1 1</heights>
          <condition>($comparison,c)</condition>
        </cumulative>
    """.trimIndent()
}

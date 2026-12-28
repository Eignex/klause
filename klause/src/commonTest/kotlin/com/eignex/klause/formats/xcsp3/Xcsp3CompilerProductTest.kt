package com.eignex.klause.formats.xcsp3

import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FinitePipelineRequest
import com.eignex.klause.solver.plan.FiniteEngine
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class Xcsp3CompilerProductTest {
    @Test
    fun `Boolean product terms should preserve their source truth values`() {
        for ((expression, trueInputs) in listOf(
            "eq(x,1)" to setOf(1L),
            "not(eq(x,1))" to setOf(0L, 2L),
            "or(eq(x,1),eq(x,2))" to setOf(1L, 2L),
            "eq(0,1)" to emptySet(),
            "eq(1,1)" to setOf(0L, 1L, 2L),
        )) {
            val parsed = Xcsp3.parse(
                """<instance><variables>
                    <var id="x">0..2</var><var id="y">0..2</var><var id="z">0..2</var>
                    </variables><constraints><intension>eq(mul($expression,y),z)</intension>
                    </constraints></instance>""",
            )

            val actual = parsed.problem.solutions(3)

            val expected = (0L..2L).flatMap { x ->
                (0L..2L).map { y -> listOf(x, y, if (x in trueInputs) y else 0L) }
            }.toSet()
            assertEquals(expected, actual, expression)
        }
    }

    @Test
    fun `predicate product objectives should agree with original XCSP expressions`() {
        for (relation in listOf("eq", "ne", "le", "ge")) {
            for (negated in listOf(false, true)) {
                val predicate = if (negated) "not($relation(choice,1))" else "$relation(choice,1)"
                val parsed = Xcsp3.parse(
                    """<instance><variables><var id="choice">0..2</var><var id="duration">0..3</var>
                    </variables><constraints><intension>eq(duration,mul($predicate,3))</intension>
                    </constraints><objectives><minimize>duration</minimize></objectives></instance>""",
                )
                val problem = parsed.problem
                val sweep = assertNotNull(DefinitionalSweep.infer(problem, parsed.definedVars))
                val objective = assertNotNull(sweep.functionalObjective(intArrayOf(1), longArrayOf(1), 0, true))
                val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
                state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
                for (i in 0 until problem.numIntVars) state.assignment.setInt(i, state.rootDomains[i].min)
                sweep.sweep(state.assignment, state.rootDomains, problem.factors)
                state.recompute()
                for (choice in 0L..2L) {
                    val holds = when (relation) {
                        "eq" -> choice == 1L
                        "ne" -> choice != 1L
                        "le" -> choice <= 1L
                        else -> choice >= 1L
                    }
                    val expected = if (holds != negated) 3L else 0L
                    val before = objective.evaluate(state.assignment)
                    val move = Move.IntSet(0, choice)
                    val predicted = assertNotNull(state.objectiveDelta(objective, move))

                    state.apply(move)

                    assertEquals(expected, state.assignment.intValue(1))
                    assertEquals(expected.toDouble(), objective.evaluate(state.assignment))
                    assertEquals(expected - before, predicted)
                    assertEquals(0L, state.cost)
                }
            }
        }
    }

    @Test
    fun `Boolean controlled products should preserve source truth tables and maintained moves`() {
        for (predicate in listOf("eq(room,0)", "not(eq(room,0))")) {
            for (product in listOf("mul($predicate,3)", "mul(length,$predicate)")) {
                val parsed = Xcsp3.parse(
                    """<instance><variables><var id="room">0..2</var><var id="duration">0..3</var>
                        <var id="length">3</var></variables><constraints>
                        <intension>eq(duration,$product)</intension>
                        <cumulative><origins>0</origins><lengths>duration</lengths><heights>1</heights>
                        <condition>(le,1)</condition></cumulative></constraints></instance>""",
                )
                val source = parsed.problem
                val sweep = assertNotNull(DefinitionalSweep.infer(source, parsed.definedVars))
                fun active(room: Long) = if (predicate.startsWith("not")) room != 0L else room == 0L
                val expected = (0L..2L).map { room -> listOf(room, if (active(room)) 3L else 0L, 3L) }.toSet()
                val prepared = FinitePipeline.prepare(
                    FinitePipelineRequest(
                        source,
                        FiniteEngine.LOCAL_SEARCH,
                        presolveConfig = PresolveConfig.parse("structural"),
                        explicitPresolveConfig = true,
                    ),
                )

                assertEquals(1, source.factors.filterIsInstance<Product>().single().result)
                assertFalse(prepared.problem.factors.any { it is Product })
                for (problem in listOf(source, prepared.problem)) {
                    val samples = BruteForceSolver(problem.bake())
                        .enumerate(BruteForceParams()).toList()
                    assertEquals(expected, samples.map { prepared.reconstruct(it).ints.take(3) }.toSet())
                    val sample = samples.first { it.ints[0] == 0L }
                    val state = LocalSearchState(problem.bake(), Random(3))
                    state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
                    for (i in sample.ints.indices) state.assignment.setInt(i, sample.ints[i])
                    for (i in sample.bools.indices) state.assignment.setBool(i, sample.bools[i])
                    state.recompute()
                    for (room in listOf(1L, 2L, 0L)) {
                        val move = Move.IntSet(0, room)
                        val predicted = state.netDelta(move)
                        state.apply(move)

                        assertEquals(if (active(room)) 3L else 0L, state.assignment.intValue(1))
                        assertEquals(0L, predicted)
                        assertEquals(0L, state.cost)
                    }
                }
            }
        }
    }

    @Test
    fun `positive literal boundaries should preserve exact Boolean products`() {
        for (scale in listOf(1, Int.MAX_VALUE)) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="choice">0..1</var><var id="duration">0..$scale</var>
                    </variables><constraints><intension>eq(duration,mul(eq(choice,0),$scale))</intension>
                    </constraints></instance>""",
            )
            val problem = parsed.problem
            val baked = problem.bake()
            for (choice in 0L..1L) {
                val implied = assertIs<PropagationResult.Implied>(
                    baked.propagate(Assumptions(ints = mapOf(0 to choice))),
                )
                assertEquals(if (choice == 0L) scale.toLong() else 0L, implied.intValueOrNull(1))
            }
            val state = LocalSearchState(baked, Random(3))
            val sweep = assertNotNull(DefinitionalSweep.infer(problem, parsed.definedVars))
            state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
            for (i in 0 until problem.numIntVars) state.assignment.setInt(i, state.rootDomains[i].min)
            state.assignment.setInt(0, 1L)
            sweep.sweep(state.assignment, state.rootDomains, problem.factors)
            state.recompute()
            val predicted = state.netDelta(Move.IntSet(0, 0L))

            state.apply(Move.IntSet(0, 0L))

            assertEquals(scale.toLong(), state.assignment.intValue(1))
            assertEquals(0L, predicted)
            assertEquals(0L, state.cost)
            state.recompute()
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `literal product moves should respect output domains pins and implicit owners`() {
        for (protection in listOf("domain", "pin", "owner", "channel pin", "Boolean pin")) {
            val upper = if (protection == "domain") 2 else 3
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="choice">0..2</var><var id="duration">0..$upper</var>
                    </variables><constraints><intension>eq(duration,mul(eq(choice,0),3))</intension>
                    </constraints></instance>""",
            )
            val problem = parsed.problem
            val channel = problem.factors.filterIsInstance<Product>().single().a
            val pins = when (protection) {
                "pin" -> Assumptions(ints = mapOf(1 to 1L))
                "channel pin" -> Assumptions(ints = mapOf(channel to 0L))
                "Boolean pin" -> Assumptions(bools = mapOf(0 to false))
                else -> Assumptions.None
            }
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3), pins)
            val sweep = assertNotNull(DefinitionalSweep.infer(problem, parsed.definedVars))
            state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
            for (i in 0 until problem.numIntVars) state.assignment.setInt(i, state.rootDomains[i].min)
            pins.forEachBool { id, value -> state.assignment.setBool(id, value) }
            state.assignment.setInt(0, 1L)
            if (protection == "pin") state.assignment.setInt(1, 1L)
            if (protection == "owner") {
                state.moveSink.setOwners(IntArray(problem.numIntVars) { if (it == 1) 7 else -1 })
            }
            sweep.sweepPinned(state.assignment, state.rootDomains, problem.factors, pins)
            state.recompute()
            val before = state.cost
            val move = Move.IntSet(0, 0L)
            val predicted = state.netDelta(move)

            state.apply(move)

            val expected = when (protection) {
                "domain" -> 2L
                "pin" -> 1L
                else -> 0L
            }
            assertEquals(expected, state.assignment.intValue(1))
            assertTrue(state.cost > 0L)
            assertEquals(before + predicted, state.cost)
        }
    }

    @Test
    fun `independent literal product output constraints should retain their violations`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="choice">0..2</var><var id="duration">0..3</var>
                </variables><constraints><intension>eq(duration,mul(eq(choice,0),3))</intension>
                <intension>ne(duration,3)</intension></constraints></instance>""",
        )
        val problem = parsed.problem
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        val sweep = assertNotNull(DefinitionalSweep.infer(problem, parsed.definedVars))
        state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
        for (i in 0 until problem.numIntVars) state.assignment.setInt(i, state.rootDomains[i].min)
        state.assignment.setInt(0, 1L)
        sweep.sweep(state.assignment, state.rootDomains, problem.factors)
        state.recompute()
        val predicted = state.netDelta(Move.IntSet(0, 0L))

        state.apply(Move.IntSet(0, 0L))

        assertEquals(3L, state.assignment.intValue(1))
        assertEquals(1L, predicted)
        assertEquals(1L, state.cost)
        state.recompute()
        assertEquals(1L, state.cost)
    }

    @Test
    fun `competing literal product definitions should leave the output searched`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="choice">0..2</var><var id="duration">0..3</var>
                </variables><constraints><intension>eq(duration,mul(eq(choice,0),3))</intension>
                <intension>eq(mul(3,eq(choice,1)),duration)</intension></constraints></instance>""",
        )
        val problem = parsed.problem
        val network = assertNotNull(DefinitionalSweep.infer(problem, parsed.definedVars))
            .network(problem.numIntVars, problem.numBoolVars)
        val products = problem.factors.filterIsInstance<Product>()

        assertFalse(network.isDefinedInt(1))
        assertEquals(products[0].b, products[1].a)
        assertEquals(setOf(listOf(2L, 0L)), problem.solutions(2))
    }

    @Test
    fun `other source multiplication shapes should retain ordinary arithmetic lowering`() {
        for ((product, expected) in listOf(
            "mul(eq(choice,0),0)" to listOf(0L, 0L, 0L),
            "mul(-3,eq(choice,0))" to listOf(-3L, 0L, 0L),
            "mul(choice,3)" to listOf(0L, 3L, 6L),
            "mul(eq(choice,0),3,2)" to listOf(6L, 0L, 0L),
            "mul(eq(choice,0),add(choice,1))" to listOf(1L, 0L, 0L),
        )) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="choice">0..2</var><var id="duration">-3..6</var>
                    </variables><constraints><intension>eq(duration,$product)</intension>
                    </constraints></instance>""",
            )
            val problem = parsed.problem

            assertFalse(problem.factors.any { it is Product && it.result == 1 })
            assertEquals(
                expected.mapIndexed { choice, duration -> listOf(choice.toLong(), duration) }.toSet(),
                problem.solutions(2),
            )
        }
    }

    @Test
    fun `out of range literal products should decline without wrapping`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse(
                """<instance><variables><var id="choice">0..1</var><var id="duration">0..3</var>
                    </variables><constraints><intension>eq(duration,mul(eq(choice,0),2147483648))</intension>
                    </constraints></instance>""",
            )
        }
    }
}

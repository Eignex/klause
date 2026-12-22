package com.eignex.klause.formats.xcsp3

import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FinitePipeline
import com.eignex.klause.solver.pipeline.FinitePipelineRequest
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

private const val SIGNED_MIN = "mul(-2147483648,-2147483648,-2)"
private const val SIGNED_MAX = "sub(neg($SIGNED_MIN),1)"
private const val NE = "<intension>ne(%0,%1)</intension>"

class Xcsp3CompilerTest {
    @Test
    fun `negated endpoint comparisons should preserve the other disjunct`() {
        for (comparison in listOf("not(ge(x,$SIGNED_MIN))", "not(le(x,$SIGNED_MAX))",
            "lt(x,$SIGNED_MIN)", "gt(x,$SIGNED_MAX)")) {
            val parsed = endpointDisjunction(comparison)

            val witnesses = BruteForceSolver(parsed.problem.bake())
                .enumerate(BruteForceParams(randomSeed = 0L)).map { it.ints.take(2) }.toSet()

            assertEquals(setOf(listOf(0L, 1L), listOf(1L, 1L)), witnesses, comparison)
        }
    }

    @Test
    fun `sign flipped comparisons should preserve out of range bounds`() {
        for ((comparison, alwaysTrue) in listOf(
            "ne(neg(x),$SIGNED_MIN)" to true,
            "eq(neg(x),$SIGNED_MIN)" to false,
            "ge(neg(x),$SIGNED_MIN)" to true,
            "le(neg(x),$SIGNED_MIN)" to false,
            "not(ge(neg(x),$SIGNED_MIN))" to false,
        )) {
            val parsed = endpointDisjunction(comparison)

            val witnesses = BruteForceSolver(parsed.problem.bake())
                .enumerate(BruteForceParams(randomSeed = 0L)).map { it.ints.take(2) }.toSet()

            val expected = (0L..1L).flatMap { x ->
                (0L..1L).filter { y -> alwaysTrue || y == 1L }.map { y -> listOf(x, y) }
            }.toSet()
            assertEquals(expected, witnesses, comparison)
        }
    }

    @Test
    fun `wide bounds should retain a signed endpoint after sign reversal`() {
        val comparison = "ge(neg(x),neg($SIGNED_MIN))"
        val parsed = endpointDisjunction(comparison, "${Long.MIN_VALUE}..${Long.MIN_VALUE + 1}")

        val witnesses = BruteForceSolver(parsed.problem.bake())
            .enumerate(BruteForceParams(randomSeed = 0L)).map { it.ints.take(2) }.toSet()

        assertEquals(setOf(listOf(Long.MIN_VALUE, 0L), listOf(Long.MIN_VALUE, 1L),
            listOf(Long.MIN_VALUE + 1, 1L)), witnesses)
    }

    private fun endpointDisjunction(comparison: String, domain: String = "0..1"): Xcsp3Problem = Xcsp3.parse(
        """<instance><variables><var id="x">$domain</var><var id="y">0..1</var></variables>
            <constraints><intension>or($comparison,eq(y,1))</intension></constraints></instance>""",
    )

    @Test
    fun `constant distance disequalities should preserve every source pair`() {
        for (constant in listOf(-1, 0, 1, 2)) {
            for (expression in listOf("ne(dist(x,y),$constant)", "ne($constant,dist(y,x))")) {
                val parsed = Xcsp3.parse(
                    """<instance><variables><var id="x">-1..1</var><var id="y">-1..1</var>
                        </variables><constraints><intension>$expression</intension></constraints></instance>""",
                )

                val actual = BruteForceSolver(parsed.problem.bake()).enumerate(BruteForceParams(randomSeed = 0L))
                    .map { it.ints.toList() }.toSet()
                val expected = (-1L..1L).flatMap { x ->
                    (-1L..1L).filter { y -> kotlin.math.abs(x - y) != constant.toLong() }.map { y -> listOf(x, y) }
                }.toSet()

                assertEquals(expected, actual, expression)
            }
        }
    }

    @Test
    fun `top level distance disequalities should retain only exact linear rows`() {
        for ((constant, rows) in listOf(-1 to 0, 0 to 1, 1 to 2)) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..56</var><var id="y">0..56</var>
                    </variables><constraints><intension>ne(dist(x,y),$constant)</intension>
                    </constraints></instance>""",
            )

            assertEquals(2, parsed.problem.numIntVars)
            assertEquals(0, parsed.problem.numBoolVars)
            assertEquals(rows, parsed.problem.factors.size)
            assertTrue(parsed.problem.factors.all { it is Linear && it.op == LinearOp.NE })
        }
    }

    @Test
    fun `negative distance disequalities should still validate arithmetic operands`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse(
                """<instance><variables><var id="x">0..1</var><var id="y">0..1</var>
                    </variables><constraints><intension>ne(dist(div(x,0),y),-1)</intension>
                    </constraints></instance>""",
            )
        }
    }

    @Test
    fun `distance disequalities should preserve exact signed word boundary comparisons`() {
        for ((input, expectedCount) in listOf(
            Triple(Long.MIN_VALUE, Long.MAX_VALUE, 1L) to 1,
            Triple(Long.MIN_VALUE, Long.MIN_VALUE + 1, 1L) to 0,
            Triple(Long.MAX_VALUE, Long.MAX_VALUE, 0L) to 0,
            Triple(Long.MAX_VALUE, Long.MIN_VALUE, Int.MAX_VALUE.toLong()) to 1,
        )) {
            val (x, y, constant) = input
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">$x</var><var id="y">$y</var>
                    </variables><constraints><intension>ne(dist(x,y),$constant)</intension>
                    </constraints></instance>""",
            )

            val actual = BruteForceSolver(parsed.problem.bake()).enumerate(BruteForceParams(randomSeed = 0L)).toList()

            assertEquals(expectedCount, actual.size)
        }
    }

    @Test
    fun `n-ary equality implications should preserve every source truth value`() {
        for ((constraint, roles) in listOf(
            "<intension>imp(eq(x[0],x[1],x[2]),ne(x[0],x[3]))</intension>" to listOf(0, 1, 2, 3),
            """<group><intension>imp(eq(%0,%1,%2),ne(%0,%3))</intension>
                <args>x[0..3]</args></group>""" to listOf(0, 1, 2, 3),
            """<group><intension>imp(eq(%0,%1,%2),ne(%0,%3))</intension>
                <args>x[3] x[0..2]</args></group>""" to listOf(3, 0, 1, 2),
        )) {
            val baked = Xcsp3.parse(
                """<instance><variables><array id="x" size="[4]">0..3</array></variables>
                    <constraints>$constraint</constraints></instance>""",
            ).problem.bake()

            for (nonzero in listOf(1L, 3L)) {
                for (mask in 0 until 16) {
                    val values = List(4) { if (mask and (1 shl it) == 0) 0L else nonzero }
                    val antecedent = roles.take(3).map { values[it] }.distinct().size == 1
                    val consequent = values[roles[0]] != values[roles[3]]

                    val result = baked.propagate(Assumptions(ints = values.indices.associateWith { values[it] }))

                    assertEquals(!antecedent || consequent, result is PropagationResult.Implied, "$constraint: $values")
                }
            }
        }
    }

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

            val actual = BruteForceSolver(parsed.problem.bake())
                .enumerate(BruteForceParams(randomSeed = 0L))
                .map { s -> (0 until 3).map { s.ints[it] } }.toSet()

            val expected = (0L..2L).flatMap { x ->
                (0L..2L).map { y -> listOf(x, y, if (x in trueInputs) y else 0L) }
            }.toSet()
            assertEquals(expected, actual, expression)
        }
    }

    @Test
    fun `zero one variables should act as their own truth values under logical operators`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">0..1</var><var id="y">0..1</var>
                </variables><constraints><intension>or(not(x),y)</intension>
                </constraints></instance>""",
        )

        val actual = BruteForceSolver(parsed.problem.bake())
            .enumerate(BruteForceParams(randomSeed = 0L))
            .map { s -> listOf(s.ints[0], s.ints[1]) }.toSet()

        assertEquals(setOf(listOf(0L, 0L), listOf(0L, 1L), listOf(1L, 1L)), actual)
    }

    @Test
    fun `logical operands outside zero and one should be rejected`() {
        for (constraint in listOf("or(x,b)", "not(x)", "imp(b,x)", "and(b,2)", "eq(if(x,1,0),b)")) {
            assertFailsWith<UnsupportedXcsp3Exception>(constraint) {
                Xcsp3.parse(
                    """<instance><variables><var id="x">-1..2</var><var id="b">0..1</var>
                        </variables><constraints><intension>$constraint</intension>
                        </constraints></instance>""",
                )
            }
        }
    }

    @Test
    fun `a sum condition should construct its declared variables and normalized row`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">1..3</var><var id="y">2..4</var></variables>
                <constraints><sum><list>x y</list><coeffs>2 -1</coeffs><condition>(eq, 1)</condition></sum></constraints>
                </instance>""",
        )

        assertEquals(mapOf("x" to 0, "y" to 1), parsed.intVarNames)
        assertEquals(1L, parsed.problem.intDomainOrNull(0)!!.min)
        assertEquals(4L, parsed.problem.intDomainOrNull(1)!!.max)
        val row = parsed.problem.factors.single() as Linear
        assertContentEquals(intArrayOf(0, 1), row.vars)
        assertContentEquals(longArrayOf(2, -1), row.integerConstants!!.coeffs)
        assertEquals(LinearOp.EQ, row.op)
        assertEquals(1L, row.integerConstants!!.bound)
    }

    @Test
    fun `a malformed streamed closing tag should report an XCSP3 error`() {
        val error = assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse("<instance><variables></constraints></instance>")
        }

        assertTrue(error.message.orEmpty().contains("mismatched closing tag"))
    }

    @Test
    fun `a processing instruction between streamed children should be ignored`() {
        val parsed = Xcsp3.parse(
            "<instance><variables><?tool ignore?><var id=\"x\">0..1</var></variables></instance>",
        )

        assertEquals(mapOf("x" to 0), parsed.intVarNames)
    }

    @Test
    fun `each domain child of a mixed array should type only the cells it lists`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[2][2]">
                <domain for="x[0][] x[1][1]"> 0 1 </domain><domain for="x[1][0..0]"> 5..9 </domain>
                </array></variables></instance>""",
        )

        val bounds = parsed.intVarNames.mapValues { (_, v) ->
            parsed.problem.intDomainOrNull(v)!!.let { it.min to it.max }
        }

        assertEquals(
            mapOf(
                "x[0][0]" to (0L to 1L),
                "x[0][1]" to (0L to 1L),
                "x[1][0]" to (5L to 9L),
                "x[1][1]" to (0L to 1L),
            ),
            bounds,
        )
    }

    @Test
    fun `others should type every mixed array cell no other domain child lists`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]">
                <domain for="others"> 4 </domain><domain for="x[1]"> 0..2 </domain>
                </array></variables></instance>""",
        )

        val bounds = parsed.intVarNames.mapValues { (_, v) ->
            parsed.problem.intDomainOrNull(v)!!.let { it.min to it.max }
        }

        assertEquals(mapOf("x[0]" to (4L to 4L), "x[1]" to (0L to 2L), "x[2]" to (4L to 4L)), bounds)
    }

    @Test
    fun `a mixed array cell no domain child lists should not be declared`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]"><domain for="x[0] x[2]"> 0..1 </domain></array>
                </variables><constraints><sum><list>x[]</list><condition>(ge, 2)</condition></sum></constraints>
                </instance>""",
        )

        assertEquals(setOf("x[0]", "x[2]"), parsed.intVarNames.keys)
        assertContentEquals(intArrayOf(0, 1), (parsed.problem.factors.single() as Linear).vars)
    }

    @Test
    fun `intension extrema should retain declared outputs in either equality orientation`() {
        for (function in listOf("min", "max")) {
            for (expression in listOf("eq(r,$function(x,y))", "eq($function(x,y),r)")) {
                val parsed = Xcsp3.parse(
                    """<instance><variables><var id="x">0..2</var><var id="y">0..2</var><var id="r">0..2</var>
                        </variables><constraints><intension>$expression</intension></constraints></instance>""",
                )

                assertEquals(3, parsed.problem.numIntVars)
                assertEquals(2, assertIs<ArrayMinMax>(parsed.problem.factors.single()).result)
                assertEquals(2, assertIs<DefinitionHint.Extreme>(parsed.definitionHints.single()).output)
            }
        }
    }

    @Test
    fun `declared extrema should preserve clipped output solutions`() {
        for (function in listOf("min", "max")) {
            for (expression in listOf("eq(r,$function(x,y))", "eq($function(x,y),r)")) {
                val parsed = Xcsp3.parse(
                    """<instance><variables><var id="x">0..2</var><var id="y">0..2</var><var id="r">1</var>
                        </variables><constraints><intension>$expression</intension></constraints></instance>""",
                )
                val expected = (0L..2L).flatMap { x ->
                    (0L..2L).filter { y -> (if (function == "max") maxOf(x, y) else minOf(x, y)) == 1L }
                        .map { y -> listOf(x, y, 1L) }
                }.toSet()

                val actual = BruteForceSolver(parsed.problem.bake()).enumerate(BruteForceParams(randomSeed = 0L))
                    .map { it.ints.toList() }.toSet()

                assertEquals(expected, actual, expression)
            }
        }
    }

    @Test
    fun `self referential extrema should preserve direct and affine source constraints`() {
        for ((expression, expected) in listOf(
            "eq(x,max(x,y))" to setOf(listOf(0L, 0L), listOf(1L, 0L), listOf(1L, 1L)),
            "eq(min(x,y),x)" to setOf(listOf(0L, 0L), listOf(0L, 1L), listOf(1L, 1L)),
            "eq(x,max(sub(x,1),y))" to setOf(listOf(0L, 0L), listOf(1L, 1L)),
            "eq(min(add(x,1),y),x)" to setOf(listOf(0L, 0L), listOf(1L, 1L)),
        )) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..1</var><var id="y">0..1</var>
                    </variables><constraints><intension>$expression</intension></constraints></instance>""",
            )

            val actual = BruteForceSolver(parsed.problem.bake()).enumerate(BruteForceParams(randomSeed = 0L))
                .map { it.ints.take(2) }.toSet()

            assertEquals(expected, actual, expression)
        }
    }

    @Test
    fun `typed intension extrema should maintain outputs after source moves`() {
        for (function in listOf("min", "max")) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..2</var><var id="y">0..2</var><var id="r">0..2</var>
                    </variables><constraints><intension>eq($function(x,y),r)</intension></constraints></instance>""",
            )
            val problem = parsed.problem
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            val sweep = assertNotNull(DefinitionalSweep.fromSource(problem, parsed.definitionHints))
            state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
            state.assignment.setInt(0, 0L)
            state.assignment.setInt(1, 0L)
            sweep.sweep(state.assignment, state.rootDomains, problem.factors)
            state.recompute()

            for ((variable, value) in listOf(0 to 2L, 1 to 1L, 0 to 0L)) {
                val move = Move.IntSet(variable, value)
                val predicted = state.netDelta(move)

                state.apply(move)

                val x = state.assignment.intValue(0)
                val y = state.assignment.intValue(1)
                assertEquals(if (function == "max") maxOf(x, y) else minOf(x, y), state.assignment.intValue(2))
                assertEquals(0L, predicted)
                assertEquals(0L, state.cost)
            }
        }
    }

    @Test
    fun `typed extrema should retain violations when the output domain clips a source move`() {
        for (function in listOf("min", "max")) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..2</var><var id="y">0..2</var><var id="r">1</var>
                    </variables><constraints><intension>eq(r,$function(x,y))</intension></constraints></instance>""",
            )
            val problem = parsed.problem
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            val sweep = assertNotNull(DefinitionalSweep.fromSource(problem, parsed.definitionHints))
            state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
            state.assignment.setInt(0, 1L)
            state.assignment.setInt(1, 1L)
            sweep.sweep(state.assignment, state.rootDomains, problem.factors)
            state.recompute()
            val move = Move.IntSet(0, if (function == "max") 2L else 0L)
            val predicted = state.netDelta(move)

            state.apply(move)

            assertEquals(1L, state.assignment.intValue(2))
            assertTrue(state.cost > 0L)
            assertEquals(predicted, state.cost)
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
                        .enumerate(BruteForceParams(randomSeed = 0L)).toList()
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
        assertEquals(
            setOf(listOf(2L, 0L)),
            BruteForceSolver(problem.bake()).enumerate(BruteForceParams(randomSeed = 0L))
                .map { it.ints.take(2) }.toSet(),
        )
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
                BruteForceSolver(problem.bake()).enumerate(BruteForceParams(randomSeed = 0L))
                    .map { it.ints.take(2) }.toSet(),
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

    @Test
    fun `min and max chains should retain aliases and exact source solutions`() {
        for (extreme in listOf("min", "max")) {
            val parsed = Xcsp3.parse(
                """
                <instance><variables>
                <var id="x">0..1</var><var id="y">0..1</var>
                <var id="r">0..2</var><var id="s">0..2</var>
                </variables><constraints>
                <intension>eq(r,$extreme(add(x,1),$extreme(y,1)))</intension>
                <intension>eq(s,r)</intension>
                </constraints></instance>
                """.trimIndent(),
            )
            val problem = parsed.problem
            val sweep = assertNotNull(DefinitionalSweep.infer(problem.factors, problem.numIntVars, parsed.definedVars))
            val state = LocalSearchState(problem.bake(), Random(0))
            state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
            fun r(x: Long, y: Long) = if (extreme == "min") minOf(x + 1, minOf(y, 1)) else maxOf(x + 1, maxOf(y, 1))
            val expected = (0L..1L).flatMap { x -> (0L..1L).map { y -> listOf(x, y, r(x, y), r(x, y)) } }.toSet()

            assertEquals(
                expected,
                BruteForceSolver(problem.bake()).enumerate(BruteForceParams(randomSeed = 0L))
                    .map { it.ints.take(4) }.toSet(),
            )
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()
            for (x in 0L..1L) {
                for (y in 0L..1L) {
                    state.apply(Move.Compound(listOf(Move.IntSet(0, x), Move.IntSet(1, y))))
                    assertEquals(r(x, y), state.assignment.intValue(2))
                    assertEquals(r(x, y), state.assignment.intValue(3))
                    assertEquals(0L, state.cost)
                }
            }
        }
    }

    @Test
    fun `clipped min and max outputs should remain violated and repair searched inputs`() {
        for (extreme in listOf("min", "max")) {
            val parsed = Xcsp3.parse(
                """
                <instance><variables><var id="x">0..4</var><var id="y">0..4</var>
                <var id="r">1..3</var></variables><constraints>
                <intension>eq(r,$extreme(x,y))</intension>
                <intension>ne(r,x)</intension>
                </constraints></instance>
                """.trimIndent(),
            )
            val problem = parsed.problem
            val sweep = assertNotNull(DefinitionalSweep.infer(problem.factors, problem.numIntVars, parsed.definedVars))
            val fixed = if (extreme == "min") 3L else 1L
            val state = LocalSearchState(problem.bake(), Random(0), Assumptions(ints = mapOf(0 to fixed)))
            state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
            val initial = if (extreme == "min") 0L else 4L
            state.assignment.setInt(0, fixed)
            state.assignment.setInt(1, initial)
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()
            assertEquals(if (extreme == "min") 1L else 3L, state.assignment.intValue(2))
            assertTrue(state.cost > 0)
            state.moveSink.addChannelingIntSet(state, 2, 2L)
            val repair = state.moveSink.list.single()
            state.apply(repair)
            assertEquals(2L, state.assignment.intValue(2))
            assertEquals(0L, state.cost)
            state.recompute()
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `pinned outputs should survive sweep and per move updates`() {
        val parsed = Xcsp3.parse(
            """
            <instance><variables><var id="x">0..3</var><var id="y">0..3</var>
            <var id="r">0..3</var></variables><constraints>
            <intension>eq(r,min(x,y))</intension></constraints></instance>
            """.trimIndent(),
        )
        val problem = parsed.problem
        val sweep = assertNotNull(DefinitionalSweep.infer(problem.factors, problem.numIntVars, parsed.definedVars))
        val pins = Assumptions(ints = mapOf(2 to 2L, 0 to 3L))
        val state = LocalSearchState(problem.bake(), Random(0), pins)
        state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
        state.assignment.setInt(0, 3L)
        state.assignment.setInt(1, 0L)
        state.assignment.setInt(2, 2L)
        sweep.sweepPinned(state.assignment, state.rootDomains, problem.factors, pins)
        state.recompute()
        assertEquals(2L, state.assignment.intValue(2))
        state.apply(Move.IntSet(1, 1L))
        assertEquals(2L, state.assignment.intValue(2))
        assertTrue(state.cost > 0L)
        state.moveSink.addChannelingIntSet(state, 2, 2L)
        state.apply(state.moveSink.list.single())
        assertEquals(3L, state.assignment.intValue(0))
        assertEquals(2L, state.assignment.intValue(1))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `independent output constraints should repair through maintained extrema`() {
        for (extreme in listOf("min", "max")) {
            val parsed = Xcsp3.parse(
                """
                <instance><variables><var id="x">0..4</var><var id="y">0..4</var>
                <var id="r">1..3</var></variables><constraints>
                <intension>eq(r,$extreme(x,y))</intension>
                <intension>ne(r,x)</intension></constraints></instance>
                """.trimIndent(),
            )
            val problem = parsed.problem
            val sweep = assertNotNull(DefinitionalSweep.infer(problem.factors, problem.numIntVars, parsed.definedVars))
            val fixed = if (extreme == "min") 3L else 1L
            val pins = Assumptions(ints = mapOf(0 to fixed))
            val state = LocalSearchState(problem.bake(), Random(0), pins)
            state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
            state.assignment.setInt(0, fixed)
            state.assignment.setInt(1, fixed)
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()
            assertTrue(state.cost > 0L)

            val factorId = problem.factors.lastIndex
            state.factors[factorId].proposeRepairMoves(state, factorId, state.moveSink)
            state.apply(state.moveSink.list.single())

            assertEquals(fixed, state.assignment.intValue(0))
            assertEquals(2L, state.assignment.intValue(2))
            assertEquals(0L, state.cost)
            state.recompute()
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `slide should enforce exactly the windows its attributes select`() {
        for ((slide, values, accepted) in listOf(
            Triple("""<slide circular="true"><list>x[]</list>$NE</slide>""", "0 1 0", false),
            Triple("""<slide circular="true"><list>x[]</list>$NE</slide>""", "0 1 2", true),
            Triple("""<slide circular="false"><list>x[]</list>$NE</slide>""", "0 1 0", true),
            Triple("""<slide><list offset="2">x[]</list>$NE</slide>""", "0 1 1 0", true),
            Triple("""<slide><list offset="2">x[]</list>$NE</slide>""", "0 1 2 2", false),
            Triple("""<slide circular="true"><list offset="2">x[]</list>$NE</slide>""", "0 1 1 2 0", false),
        )) {
            val size = values.split(" ").size

            val parsed = Xcsp3.parse(
                """<instance type="CSP"><variables><array id="x" size="[$size]">0..2</array></variables>
                    <constraints><instantiation><list>x[]</list><values>$values</values></instantiation>$slide
                    </constraints></instance>""",
            )

            val witnesses = BruteForceSolver(parsed.problem.bake()).enumerate(BruteForceParams(randomSeed = 0L))

            assertEquals(accepted, witnesses.any(),
                "$slide over $values")
        }
    }

    @Test
    fun `slide should reject circular windows whose published readings differ`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse(
                """<instance type="CSP"><variables><array id="x" size="[4]">0..2</array></variables><constraints>
                    <slide circular="true"><list>x[]</list><intension>eq(add(%0,%1),%2)</intension></slide>
                    </constraints></instance>""",
            )
        }
    }
}

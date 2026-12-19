package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.table.Element
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class DefinitionalSweepNetworkTest {
    @Test
    fun `changed outputs should reach distant descendants in a sparse cone`() {
        val problem = Problem(2, 129, Array(129) { IntDomain(0, 200) }, emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = InvariantNetwork(
            List(129) { i ->
                if (i == 128) DefinitionalSweep.SweepNode.IntDef(
                    FunctionalObjective.Plus(128, FunctionalObjective.Operand.v(0), FunctionalObjective.Operand.c(1)),
                    intArrayOf(0),
                )
                else DefinitionalSweep.SweepNode.Bool2Int(i, if (i == 0) 0 else 1)
            },
            129,
            2,
        )
        state.apply(Move.BoolFlip(0))

        state.apply(Move.BoolFlip(0))

        assertEquals(1L, state.assignment.intValue(128))
    }

    @Test
    fun `a changed output should propagate through later definitions across packed words`() {
        val problem = Problem(1, 71, Array(71) { IntDomain(0, 100) }, emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = InvariantNetwork(
            List(71) { i ->
                if (i == 0) DefinitionalSweep.SweepNode.Bool2Int(0, 0)
                else DefinitionalSweep.SweepNode.IntDef(
                    FunctionalObjective.Plus(i, FunctionalObjective.Operand.v(i - 1), FunctionalObjective.Operand.c(1)),
                    intArrayOf(i - 1),
                )
            },
            71,
            1,
        )
        state.apply(Move.BoolFlip(0))

        state.apply(Move.BoolFlip(0))

        assertEquals(70L, state.assignment.intValue(70))
    }

    @Test
    fun `a rolled back Element selection should not change the next committed evaluation`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 10) }, emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = InvariantNetwork(
            listOf(ElementResultDefinition(Element(0, 3, longArrayOf(1, 2), true, 0))),
            4,
            0,
        )
        state.assignment.setInt(1, 4)
        state.assignment.setInt(2, 9)
        state.recompute()
        state.apply(Move.IntSet(0, 0))

        state.netDelta(Move.IntSet(0, 1))
        state.apply(Move.IntSet(0, 0))

        assertEquals(4L, state.assignment.intValue(3))
    }

    @Test
    fun `variable array ElementDef should prune reads of unselected entries`() {
        val network = InvariantNetwork(
            listOf(DefinitionalSweep.SweepNode.ElementDef(3, 0, intArrayOf(1, 2), null, 0)),
            4,
            0,
        )
        val assignment = Assignment(0, 4)
        assignment.setInt(0, 0)
        assignment.setInt(1, 4)
        assignment.setInt(2, 9)

        assertTrue(network.hasDynamicReaders)
        assertTrue(network.affectedNodes(intArrayOf(2), intArrayOf(), assignment).isEmpty())
        assertEquals(listOf(0), network.affectedNodes(intArrayOf(1), intArrayOf(), assignment).toList())
    }

    @Test
    fun `definition evaluations should follow external writes after recompute`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 20) }, emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = InvariantNetwork(
            listOf(
                DefinitionalSweep.SweepNode.IntDef(
                    FunctionalObjective.Plus(2, FunctionalObjective.Operand.v(0), FunctionalObjective.Operand.v(1)),
                    intArrayOf(0, 1),
                ),
            ),
            3,
            0,
        )
        state.apply(Move.IntSet(0, 2))
        state.assignment.setInt(1, 7)
        state.recompute()

        state.apply(Move.IntSet(0, 2))

        assertEquals(9L, state.assignment.intValue(2))
    }

    @Test
    fun `unblocked definitions should propagate current inputs through an unchanged seed`() {
        for (block in listOf("pin", "owner")) {
            val problem = Problem(0, 3, Array(3) { IntDomain(0, 20) }, emptyArray())
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.invariants = InvariantNetwork(
                listOf(
                    DefinitionalSweep.SweepNode.IntDef(
                        FunctionalObjective.Plus(1, FunctionalObjective.Operand.v(0), FunctionalObjective.Operand.c(1)),
                        intArrayOf(0),
                    ),
                    DefinitionalSweep.SweepNode.IntDef(
                        FunctionalObjective.Plus(2, FunctionalObjective.Operand.v(1), FunctionalObjective.Operand.c(1)),
                        intArrayOf(1),
                    ),
                ),
                3,
                0,
            )
            state.apply(Move.IntSet(0, 2))
            if (block == "pin") state.moveSink.setAssumptions(Assumptions(ints = mapOf(1 to 3L)))
            else state.moveSink.setOwners(intArrayOf(-1, 7, -1))
            state.apply(Move.IntSet(0, 5))
            assertEquals(3L, state.assignment.intValue(1))
            assertEquals(4L, state.assignment.intValue(2))
            state.moveSink.setAssumptions(Assumptions.None)
            state.moveSink.setOwners(null)

            state.apply(Move.IntSet(0, 5))

            assertEquals(6L, state.assignment.intValue(1))
            assertEquals(7L, state.assignment.intValue(2))
        }
    }

    @Test
    fun `an unchanged intermediate should still repair its affected descendants`() {
        val problem = Problem(1, 2, Array(2) { IntDomain(0, 20) }, emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = InvariantNetwork(
            listOf(
                DefinitionalSweep.SweepNode.Bool2Int(0, 0),
                DefinitionalSweep.SweepNode.IntDef(
                    FunctionalObjective.Plus(1, FunctionalObjective.Operand.v(0), FunctionalObjective.Operand.c(10)),
                    intArrayOf(0),
                ),
            ),
            2,
            1,
        )
        state.apply(Move.BoolFlip(0))
        state.apply(Move.IntSet(1, 7))

        state.apply(Move.Compound(listOf(Move.BoolFlip(0), Move.BoolFlip(0))))

        assertEquals(1L, state.assignment.intValue(0))
        assertEquals(11L, state.assignment.intValue(1))
    }

    @Test
    fun `shared definition preparation should resume without exposing unfinished readers`() {
        val problem = Problem(
            0,
            515,
            Array(515) { IntDomain(0, 9) },
            Array<Factor>(513) { Product(it, 514, it + 1) },
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem))
        val direct = sweep.network(515, 0)
        val preparation = InvariantNetworkPreparation(sweep, 515, 0)
        var polls = 0

        assertFalse(preparation.get(ExecutionControl { ++polls >= 12 }))
        assertFailsWith<IllegalStateException> { preparation.value }
        assertFalse(preparation.get(ExecutionControl { true }))
        assertTrue(preparation.get(ExecutionControl.Never))
        val network = assertNotNull(preparation.value)
        assertTrue(preparation.get(ExecutionControl { true }))

        assertSame(network, preparation.value)
        assertContentEquals(
            direct.affectedNodes(intArrayOf(0), intArrayOf()),
            network.affectedNodes(intArrayOf(0), intArrayOf()),
        )
        assertEquals(direct.size, network.size)
        assertTrue(network.isDefinedInt(513))
    }

    @Test
    fun `native Element cones should follow selected cells and every index write`() {
        for (offset in listOf(2, Int.MAX_VALUE)) {
            val domains = Array(7) { IntDomain(0, 18) }
            domains[0] = IntDomain(offset.toLong(), offset.toLong() + 3)
            domains[6] = IntDomain(2, 2)
            val problem = Problem(
                0,
                7,
                domains,
                arrayOf<Factor>(
                    Element(0, 4, longArrayOf(1, 2, 3), true, offset),
                    Product(4, 6, 5),
                ),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            val network = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(4))).network(7, 0)

            val traversal = DefinitionTraversal(network)
            val ints = IntArrayList()
            val bools = IntArrayList()
            for (position in 0..3) {
                state.assignment.setInt(0, offset.toLong() + position)

                val cellCone = network.affectedNodes(intArrayOf(1), intArrayOf(), state.assignment)
                val indexCone = network.affectedNodes(intArrayOf(0), intArrayOf(), state.assignment)
                val structuralCone = network.affectedNodes(intArrayOf(1), intArrayOf())

                ints.clear()
                ints.add(1)
                ints.add(1)
                val liveCellCone = network.affectedNodes(ints, bools, state.assignment, traversal).toIntArray()
                ints.clear()
                ints.add(0)
                val liveIndexCone = network.affectedNodes(ints, bools, state.assignment, traversal).toIntArray()

                assertContentEquals(cellCone, liveCellCone)
                assertContentEquals(indexCone, liveIndexCone)
                assertEquals(if (position == 0) listOf(4, 5) else emptyList(), cellCone.map { network.node(it).out })
                assertEquals(listOf(4, 5), indexCone.map { network.node(it).out })
                assertEquals(listOf(4, 5), structuralCone.map { network.node(it).out })
            }
        }
    }

    @Test
    fun `definition propagation should preserve implicitly owned outputs`() {
        val problem = Problem(
            0,
            3,
            arrayOf(IntDomain(0, 1), IntDomain(3, 3), IntDomain(0, 3)),
            arrayOf<Factor>(Product(0, 1, 2)),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = assertNotNull(DefinitionalSweep.infer(problem.factors, 3)).network(3, 0)
        state.moveSink.setOwners(intArrayOf(-1, -1, 7))
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 3)
        state.assignment.setInt(2, 0)
        state.recompute()

        val predicted = state.netDelta(Move.IntSet(0, 1))
        state.apply(Move.IntSet(0, 1))

        assertEquals(0L, state.assignment.intValue(2))
        assertTrue(state.cost > 0L)
        assertEquals(state.cost, predicted)
        val cost = state.cost
        state.recompute()
        assertEquals(cost, state.cost)
    }

    @Test
    fun `definition traversal should clear a larger cone before visiting an empty cone`() {
        val network = InvariantNetwork(
            List(40) { DefinitionalSweep.SweepNode.Bool2Int(it, 0) },
            41,
            1,
        )
        val problem = Problem(1, 41, Array(41) { IntDomain(0, 1) }, emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        val ints = IntArrayList()
        val bools = IntArrayList().also { it.add(0) }
        val traversal = DefinitionTraversal(network)
        val snapshot = network.affectedNodes(intArrayOf(), intArrayOf(0))

        assertContentEquals(snapshot, network.affectedNodes(ints, bools, state.assignment, traversal).toIntArray())
        bools.clear()
        ints.add(40)
        assertEquals(0, network.affectedNodes(ints, bools, state.assignment, traversal).size)
        bools.add(0)
        assertContentEquals(
            IntArray(40) { it },
            network.affectedNodes(ints, bools, state.assignment, traversal).toIntArray(),
        )
        assertContentEquals(IntArray(40) { it }, snapshot)
    }

    @Test
    fun `a replacement network should use its own definition cone`() {
        val problem = Problem(1, 2, Array(2) { IntDomain(0, 1) }, emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        val first = InvariantNetwork(listOf(DefinitionalSweep.SweepNode.Bool2Int(0, 0)), 2, 1)
        val second = InvariantNetwork(listOf(DefinitionalSweep.SweepNode.Bool2Int(1, 0)), 2, 1)
        state.invariants = first
        state.recompute()
        state.apply(Move.BoolFlip(0))

        state.invariants = second
        state.netDelta(Move.BoolFlip(0))
        state.apply(Move.BoolFlip(0))

        assertEquals(1L, state.assignment.intValue(0))
        assertEquals(0L, state.assignment.intValue(1))
    }

    private val src = """
        var 0..10: x;
        var 0..10: y;
        var -10..10: dx;
        var -10..10: dy;
        var 0..10: a;
        var 0..10: b;
        var 0..10: m;
        var 0..20: s;
        constraint int_lin_eq([1, -1], [x, dx], 7) :: defines_var(dx);
        constraint int_lin_eq([1, -1], [y, dy], 2) :: defines_var(dy);
        constraint int_abs(dx, a) :: defines_var(a);
        constraint int_abs(dy, b) :: defines_var(b);
        constraint int_min(a, b, m) :: defines_var(m);
        constraint int_lin_eq([1, 1, -1], [a, b, s], 0) :: defines_var(s);
        constraint int_le(s, 6);
        solve satisfy;
    """.trimIndent()

    @Test
    fun `propagated moves after probes should agree with complete definition sweeps`() {
        val execution = parseFlatZinc(src)
        val problem = execution.problem.bake()
        val sweep = assertNotNull(DefinitionalSweep.fromSource(execution.problem, execution.definitionHints))
        val state = LocalSearchState(problem, Random(5))
        state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        val x = execution.intVarsByName.getValue("x")
        val y = execution.intVarsByName.getValue("y")
        val expected = Assignment(problem.numBoolVars, problem.numIntVars)

        for (i in 0 until 20) {
            val move = Move.IntSet(if (i % 2 == 0) x else y, (i % 11).toLong())
            state.netDelta(move)
            state.apply(move)
            for (v in 0 until problem.numIntVars) expected.setInt(v, state.assignment.intValue(v))
            sweep.sweep(expected, state.rootDomains)

            assertContentEquals(
                LongArray(problem.numIntVars) { expected.intValue(it) },
                LongArray(problem.numIntVars) { state.assignment.intValue(it) },
            )
        }
    }

    @Test
    fun `states sharing a definition network should propagate their own assignments`() {
        val execution = parseFlatZinc(src)
        val program = execution
        val network = assertNotNull(DefinitionalSweep.fromSource(execution.problem, execution.definitionHints))
            .network(program.problem.numIntVars, program.problem.numBoolVars)
        val problem = program.problem.bake()
        val first = LocalSearchState(problem, Random(5))
        val second = LocalSearchState(problem, Random(7))
        val iv = program.intVarsByName
        for (state in listOf(first, second)) {
            state.recompute()
            state.invariants = network
            state.apply(Move.IntSet(iv.getValue("x"), 7))
            state.apply(Move.IntSet(iv.getValue("y"), 0))
        }

        first.apply(Move.IntSet(iv.getValue("x"), 10))
        second.apply(Move.IntSet(iv.getValue("y"), 2))

        assertEquals(5, first.assignment.intValue(iv.getValue("s")))
        assertEquals(0, second.assignment.intValue(iv.getValue("s")))
    }

    @Test
    fun `nested definition scores should agree with committed moves`() {
        val execution = parseFlatZinc(src)
        val problem = execution.problem.bake()
        val state = LocalSearchState(problem, Random(5))
        state.invariants = assertNotNull(DefinitionalSweep.fromSource(execution.problem, execution.definitionHints))
            .network(problem.numIntVars, problem.numBoolVars)
        val x = execution.intVarsByName.getValue("x")
        val y = execution.intVarsByName.getValue("y")
        state.recompute()
        state.apply(Move.IntSet(x, 7))
        state.apply(Move.IntSet(y, 0))
        val before = LongArray(problem.numIntVars) { state.assignment.intValue(it) }
        val beforeCost = state.cost
        val beforeDegrees = state.factorDegree.copyOf()
        val weights = state.weights.factorWeights
        for (i in weights.indices) weights[i] = (i + 1).toDouble()

        for (move in listOf(
            Move.IntSet(x, 10),
            Move.IntSet(y, 7),
            Move.Compound(listOf(Move.IntSet(x, 10), Move.IntSet(y, 7))),
        )) {
            val predicted = state.netDelta(move)
            val weighted = state.weightedNetDelta(move)
            assertEquals(weighted, state.weightedNetDelta(move))
            assertContentEquals(before, LongArray(problem.numIntVars) { state.assignment.intValue(it) })
            assertContentEquals(beforeDegrees, state.factorDegree)
            assertEquals(beforeCost, state.cost)
            state.apply(move)
            state.recompute()

            assertEquals(state.cost - beforeCost, predicted)
            assertEquals(weights.indices.sumOf { weights[it] * (state.factorDegree[it] - beforeDegrees[it]) }, weighted)

            state.apply(Move.IntSet(x, 7))
            state.apply(Move.IntSet(y, 0))
        }
    }

    @Test
    fun `defined vars should track their inputs across applied moves`() {
        val execution = parseFlatZinc(src)
        val program = execution
        val sweep = assertNotNull(DefinitionalSweep.fromSource(execution.problem, execution.definitionHints))
        val net = sweep.network(program.problem.numIntVars, program.problem.numBoolVars)
        val iv = program.intVarsByName
        val state = LocalSearchState(program.problem.bake(), Random(5))
        state.recompute()
        state.invariants = net
        state.apply(Move.IntSet(iv.getValue("x"), 10)) // dx = 3, a = 3
        state.apply(Move.IntSet(iv.getValue("y"), 0)) // dy = -2, b = 2, m = 2, s = 5
        assertEquals(3, state.assignment.intValue(iv.getValue("a")))
        assertEquals(2, state.assignment.intValue(iv.getValue("b")))
        assertEquals(2, state.assignment.intValue(iv.getValue("m")))
        assertEquals(5, state.assignment.intValue(iv.getValue("s")))
        state.apply(Move.IntSet(iv.getValue("x"), 7)) // dx = 0, a = 0, m = 0, s = 2
        assertEquals(0, state.assignment.intValue(iv.getValue("a")))
        assertEquals(0, state.assignment.intValue(iv.getValue("m")))
        assertEquals(2, state.assignment.intValue(iv.getValue("s")))
        val incCost = state.cost
        state.recompute()
        assertEquals(state.cost, incCost)
    }

    @Test
    fun `defined vars should be excluded from move generation`() {
        val execution = parseFlatZinc(src)
        val program = execution
        val sweep = assertNotNull(DefinitionalSweep.fromSource(execution.problem, execution.definitionHints))
        val net = sweep.network(program.problem.numIntVars, program.problem.numBoolVars)
        val iv = program.intVarsByName
        assertTrue(net.isDefinedInt(iv.getValue("s")))
        assertFalse(net.isDefinedInt(iv.getValue("x")))
        val state = LocalSearchState(program.problem.bake(), Random(5))
        state.invariants = net
        val sink = state.moveSink
        sink.clear()
        sink.addIntSet(iv.getValue("s"), 3) // defined: dropped
        sink.addIntSet(iv.getValue("x"), 3) // free: kept
        assertEquals(1, sink.list.size)
        sink.clear()
        // Compound: the defined part drops; the lone survivor demotes to a primitive move.
        sink.addCompound(listOf(Move.IntSet(iv.getValue("s"), 3), Move.IntSet(iv.getValue("x"), 4)))
        val kept = sink.list.single() as Move.IntSet
        assertEquals(iv.getValue("x"), kept.varId)
    }

    @Test
    fun `dynamic element traversal should reuse within a committed state and refresh after index moves`() {
        val problem = Problem(
            0,
            4,
            arrayOf(IntDomain(0, 1), IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10)),
            arrayOf<Factor>(
                Element(0, 3, longArrayOf(1, 2), arrIsVars = true, indexOffset = 0),
                Linear(intArrayOf(1), intArrayOf(3), LinearOp.EQ, 7),
            ),
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(3)))
        val network = sweep.network(4, 0)
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = network
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 4)
        state.assignment.setInt(2, 9)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()

        assertEquals(0L, state.netDelta(Move.IntSet(2, 7)))
        assertEquals(-3L, state.netDelta(Move.IntSet(1, 7)))
        assertEquals(-3L, state.netDelta(Move.IntSet(1, 7)))

        state.apply(Move.IntSet(0, 1))
        assertEquals(9L, state.assignment.intValue(3))
        assertEquals(0L, state.netDelta(Move.IntSet(1, 7)))
        assertEquals(-2L, state.netDelta(Move.IntSet(2, 7)))
        state.apply(Move.IntSet(2, 7))
        assertEquals(7L, state.assignment.intValue(3))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `dynamic reader traversal should reuse only at the remembered committed revision`() {
        val problem = Problem(
            0,
            4,
            arrayOf(IntDomain(0, 1), IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10)),
            arrayOf<Factor>(Element(0, 3, longArrayOf(1, 2), arrIsVars = true, indexOffset = 0)),
        )
        val network = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(3))).network(4, 0)
        val traversal = DefinitionTraversal(network)
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignment.setInt(0, 0)
        val ints = IntArrayList().apply { add(1) }
        val bools = IntArrayList()

        val first = network.affectedNodes(ints, bools, state.assignment, traversal, committedRevision = 5L)
        assertEquals(1, first.size)
        assertTrue(traversal.reuses(intArrayOf(1), 1, IntArray(0), 0, committedRevision = 5L))
        assertFalse(traversal.reuses(intArrayOf(1), 1, IntArray(0), 0, committedRevision = 6L))
        assertFalse(traversal.reuses(intArrayOf(1), 1, IntArray(0), 0))
    }
}

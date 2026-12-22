package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LiteralChannelRepairTest {
    @Test
    fun `unit Boolean fold repairs should backsolve signed and nested source literals`() {
        for (positive in listOf(false, true)) {
            val problem = Problem(3, 0, emptyArray(), emptyArray())
            val sweep = assertNotNull(
                DefinitionalSweep.infer(
                    problem,
                    boolFolds = listOf(
                        BoolFoldDefinition(1, intArrayOf(Lit.make(0, positive)), true),
                        BoolFoldDefinition(2, intArrayOf(Lit.make(1, false)), true),
                    ),
                ),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.invariants = sweep.network(0, 3)
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()
            val desired = !state.assignment.boolValue(2)
            val proposals = MoveSink().also { it.setInvariants(state.invariants) }

            proposals.addChannelingBoolFlip(state, 2)
            state.apply(proposals.list.single())

            assertEquals(true, state.assignment.boolValue(0))
            assertEquals(desired, state.assignment.boolValue(2))
        }
    }

    @Test
    fun `unit Boolean fold repairs should respect source and output pins`() {
        val problem = Problem(3, 0, emptyArray(), emptyArray())
        val sweep = assertNotNull(
            DefinitionalSweep.infer(
                problem,
                boolFolds = listOf(
                    BoolFoldDefinition(1, intArrayOf(Lit.make(0, false)), true),
                    BoolFoldDefinition(2, intArrayOf(Lit.make(1, false)), true),
                ),
            ),
        )
        for (pinned in 0..2) {
            val assumptions = Assumptions(bools = mapOf(pinned to (pinned == 1)))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3), assumptions)
            state.invariants = sweep.network(0, 3)
            sweep.sweep(state.assignment, state.rootDomains)
            val proposals = MoveSink(assumptions).also { it.setInvariants(state.invariants) }

            proposals.addChannelingBoolFlip(state, 2)

            assertTrue(proposals.list.isEmpty())
        }
    }

    @Test
    fun `Boolean predicate repairs should survive substituted integer pins`() {
        for ((initial, desired) in listOf(0L to true, 42L to false)) {
            val source = Problem(
                1,
                2,
                arrayOf(IntDomain(0, 89), IntDomain(0, 1)),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 42),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                ),
            )
            val lowered = Problem(
                1,
                2,
                arrayOf(IntDomain(0, 89), IntDomain(0, 0)),
                arrayOf<Factor>(source.factors[0], Clause(intArrayOf(Lit.make(0, desired)))),
            )
            val state = LocalSearchState(LocalSearchModel.open(lowered), Random(3), Assumptions.None.withInt(1, 0))
            state.assignment.setInt(0, initial)
            val sweep = assertNotNull(DefinitionalSweep.infer(source, intArrayOf(1)))
            state.invariants = sweep.network(2, 1)
            sweep.sweep(state.assignment, state.rootDomains, lowered.factors)
            state.recompute()
            state.factors[1].proposeRepairMoves(state, 1, state.moveSink)
            val move = state.moveSink.list.first()
            val before = state.cost
            val predicted = state.netDelta(move)
            state.apply(move)

            assertEquals(desired, state.assignment.intValue(0) == 42L)
            assertEquals(-before, predicted)
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `Boolean predicate repairs should respect source pins and owners`() {
        for (protection in listOf("source pin", "source owner", "Boolean pin")) {
            val source = Problem(
                1,
                2,
                arrayOf(IntDomain(0, 89), IntDomain(0, 1)),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 42),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                ),
            )
            val lowered = Problem(
                1,
                2,
                arrayOf(IntDomain(0, 89), IntDomain(0, 0)),
                arrayOf<Factor>(source.factors[0], Clause(intArrayOf(Lit.make(0, false)))),
            )
            val assumptions = when (protection) {
                "source pin" -> Assumptions.None.withInt(0, 42)
                "Boolean pin" -> Assumptions.None.withBool(0, true)
                else -> Assumptions.None
            }
            val state = LocalSearchState(LocalSearchModel.open(lowered), Random(3), assumptions)
            state.assignment.setInt(0, 42)
            val sweep = assertNotNull(DefinitionalSweep.infer(source, intArrayOf(1)))
            state.invariants = sweep.network(2, 1)
            if (protection == "source owner") state.moveSink.setOwners(intArrayOf(7, -1))
            sweep.sweep(state.assignment, state.rootDomains, lowered.factors)
            state.recompute()

            state.factors[1].proposeRepairMoves(state, 1, state.moveSink)

            assertTrue(state.moveSink.list.isEmpty(), protection)
        }
    }

    @Test
    fun `equality index repairs should coordinate both inputs and their channels`() {
        for ((initial, target) in listOf(0L to 8L, 8L to 0L)) {
            val problem = Problem(
                1,
                4,
                arrayOf(IntDomain(0, 1), IntDomain(0, 2), IntDomain(0, 8), IntDomain(0, 1)),
                arrayOf<Factor>(
                    Linear(intArrayOf(6, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.EQ, 8),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(3), LinearOp.EQ, 1),
                ),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(2, 3))).network(4, 1)
            state.assignment.setInt(0, initial / 6)
            state.assignment.setInt(1, initial % 6)
            state.recompute()

            state.moveSink.addChannelingIntSet(state, 2, target)
            val move = state.moveSink.list.single()
            val before = state.cost
            val predicted = state.netDelta(move)
            state.apply(move)

            assertEquals(target, state.assignment.intValue(2))
            assertEquals(if (target == 8L) 1L else 0L, state.assignment.intValue(3))
            assertEquals(before + predicted, state.cost)
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `equality index repairs should respect protected coordinates`() {
        for (protection in listOf("source pin", "source owner", "output pin", "output owner")) {
            val problem = Problem(
                1,
                4,
                arrayOf(IntDomain(0, 1), IntDomain(0, 2), IntDomain(0, 8), IntDomain(0, 1)),
                arrayOf<Factor>(
                    Linear(intArrayOf(6, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.EQ, 8),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(3), LinearOp.EQ, 1),
                ),
            )
            val assumptions = when (protection) {
                "source pin" -> Assumptions.None.withInt(0, 0)
                "output pin" -> Assumptions.None.withInt(2, 0)
                else -> Assumptions.None
            }
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3), assumptions)
            state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(2, 3))).network(4, 1)
            if (protection == "source owner") state.moveSink.setOwners(intArrayOf(7, -1, -1, -1))
            if (protection == "output owner") state.moveSink.setOwners(intArrayOf(-1, -1, 7, -1))
            state.assignment.setInt(0, 0)
            state.assignment.setInt(1, 0)
            state.recompute()

            state.moveSink.addChannelingIntSet(state, 2, 8)

            assertTrue(state.moveSink.list.isEmpty(), protection)
        }
    }

    @Test
    fun `equality index repairs should reject targets outside the output domain`() {
        val problem = Problem(
            1,
            3,
            arrayOf(IntDomain(0, 1), IntDomain(0, 2), IntDomain(0, 8)),
            arrayOf<Factor>(
                Linear(intArrayOf(6, 1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.EQ, 8),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(2))).network(3, 1)
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 0)
        state.recompute()

        for (target in listOf(-1L, 9L)) state.moveSink.addChannelingIntSet(state, 2, target)

        assertTrue(state.moveSink.list.isEmpty())
    }

    @Test
    fun `searched predicate choices should preserve protected coordinates`() {
        for (protection in listOf("source pin", "source owner", "output pin", "output owner", "Boolean pin")) {
            val problem = Problem(
                1,
                2,
                arrayOf(IntDomain(0, 2), IntDomain(0, 1)),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                    Clause(intArrayOf(Lit.make(0, true))),
                ),
            )
            val assumptions = when (protection) {
                "source pin" -> Assumptions.None.withInt(0, 0)
                "output pin" -> Assumptions.None.withInt(1, 1)
                "Boolean pin" -> Assumptions.None.withBool(0, true)
                else -> Assumptions.None
            }
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3), assumptions)
            state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1))).network(2, 1)
            if (protection == "source owner") state.moveSink.setOwners(intArrayOf(7, -1))
            if (protection == "output owner") state.moveSink.setOwners(intArrayOf(-1, 7))
            state.assignment.setInt(0, 0)
            state.assignment.setInt(1, 1)
            state.assignment.setBool(0, true)
            state.recompute()

            state.moveSink.addChannelingIntSet(state, 1, 0)

            if (protection.startsWith("source")) {
                state.apply(state.moveSink.list.single())
                assertEquals(0L, state.assignment.intValue(0))
                assertTrue(state.factorDegree[0] > 0)
                assertTrue(state.cost > 0L)
            } else {
                assertTrue(state.moveSink.list.isEmpty(), protection)
            }
        }
    }

    @Test
    fun `searched predicates should coordinate bounded source choices`() {
        for (bound in listOf(0, 1)) {
            val problem = Problem(
                1,
                2,
                arrayOf(IntDomain(0, 8), IntDomain(0, 1)),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, bound),
                    Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 0),
                    Clause(intArrayOf(Lit.make(0, bound == 1))),
                ),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1))).network(2, 1)
            state.assignment.setInt(0, if (bound == 1) 0L else 1L)
            state.assignment.setInt(1, 1)
            state.assignment.setBool(0, bound == 1)
            state.recompute()
            val before = state.cost

            state.factors[2].proposeRepairMoves(state, 2, state.moveSink)
            assertEquals(if (bound == 1) 4 else 1, state.moveSink.list.size)
            val move = state.moveSink.list.first()
            val predicted = state.netDelta(move)
            state.apply(move)

            assertEquals(0L, state.assignment.intValue(1))
            assertEquals(0, state.factorDegree[2])
            assertTrue(state.factorDegree[3] > 0)
            assertEquals(state.cost - before, predicted)
        }
    }

    @Test
    fun `channel fanout should preserve independently owned outputs`() {
        val problem = Problem(
            1,
            3,
            arrayOf(IntDomain(0, 2), IntDomain(0, 1), IntDomain(0, 1)),
            arrayOf<Factor>(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.EQ, 1),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1, 2))).network(3, 1)
        state.moveSink.setOwners(intArrayOf(-1, -1, 7))
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 1)
        state.assignment.setInt(2, 1)
        state.assignment.setBool(0, true)
        state.recompute()

        state.moveSink.addChannelingIntSet(state, 1, 0)
        val move = state.moveSink.list.first()
        val predicted = state.netDelta(move)
        state.apply(move)

        assertEquals(0L, state.assignment.intValue(1))
        assertEquals(1L, state.assignment.intValue(2))
        assertTrue(state.factorDegree[2] > 0)
        assertEquals(state.cost, predicted)
    }

    @Test
    fun `channel inverse repairs should preserve pinned and owned variables`() {
        for (protection in listOf("output pin", "source pin", "Boolean pin", "output owner", "source owner")) {
            val problem = Problem(
                1,
                2,
                arrayOf(IntDomain(0, 2), IntDomain(0, 1)),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                ),
            )
            val assumptions = when (protection) {
                "output pin" -> Assumptions.None.withInt(1, 1)
                "source pin" -> Assumptions.None.withInt(0, 0)
                "Boolean pin" -> Assumptions.None.withBool(0, true)
                else -> Assumptions.None
            }
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3), assumptions)
            state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1))).network(2, 1)
            if (protection == "output owner") state.moveSink.setOwners(intArrayOf(-1, 7))
            if (protection == "source owner") state.moveSink.setOwners(intArrayOf(7, -1))
            state.assignment.setInt(0, 0)
            state.assignment.setInt(1, 1)
            state.assignment.setBool(0, true)
            state.recompute()

            state.moveSink.addChannelingIntSet(state, 1, 0)

            assertTrue(state.moveSink.list.isEmpty(), protection)
        }
    }

    @Test
    fun `channel inverse repairs should reject absent target values`() {
        for (missing in listOf("channel", "source")) {
            val problem = Problem(
                1,
                2,
                arrayOf(
                    IntDomain(0, if (missing == "source") 0L else 2L),
                    IntDomain(if (missing == "channel") 1L else 0L, 1L),
                ),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                ),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1))).network(2, 1)
            state.assignment.setInt(0, 0)
            state.assignment.setInt(1, 1)
            state.assignment.setBool(0, true)
            state.recompute()

            state.moveSink.addChannelingIntSet(state, 1, 0)

            assertTrue(state.moveSink.list.isEmpty(), missing)
        }
    }

    @Test
    fun `channel inverse repairs should enter retained extrema`() {
        val problem = Problem(
            1,
            4,
            arrayOf(IntDomain(0, 2), IntDomain(2, 2), IntDomain(0, 2), IntDomain(0, 1)),
            arrayOf<Factor>(
                ArrayMinMax(2, intArrayOf(0, 1), false),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.EQ, 0),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(3), LinearOp.EQ, 1),
                Linear(intArrayOf(1), intArrayOf(3), LinearOp.EQ, 0),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(2, 3))).network(4, 1)
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 2)
        state.assignment.setInt(2, 0)
        state.assignment.setInt(3, 1)
        state.assignment.setBool(0, true)
        state.recompute()
        val before = state.cost

        state.factors[3].proposeRepairMoves(state, 3, state.moveSink)
        val move = state.moveSink.list.first()
        val predicted = state.netDelta(move)
        state.apply(move)

        assertEquals(0L, state.assignment.intValue(3))
        assertTrue(state.assignment.intValue(2) > 0L)
        assertEquals(-before, predicted)
        assertEquals(0L, state.cost)
    }

    @Test
    fun `unary predicate inverses should attain channel targets across domain holes`() {
        for (op in LinearOp.entries) {
            for (desired in listOf(false, true)) {
                val domain = IntDomain(-3, 3).excludeValue(0)
                val problem = Problem(
                    1,
                    2,
                    arrayOf(domain, IntDomain(0, 1)),
                    arrayOf<Factor>(
                        Linear.reified(
                            Lit.make(0, true),
                            intArrayOf(1),
                            intArrayOf(0),
                            op,
                            if (op == LinearOp.LE || op == LinearOp.GE) 0 else 1,
                        ),
                        Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                    ),
                )
                val sweep = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1)))
                val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
                state.invariants = sweep.network(2, 1)
                val start = when (op) {
                    LinearOp.EQ -> if (desired) -3L else 1L
                    LinearOp.NE -> if (desired) 1L else -3L
                    LinearOp.LE -> if (desired) 3L else -3L
                    LinearOp.GE -> if (desired) -3L else 3L
                }
                state.assignment.setInt(0, start)
                sweep.sweep(state.assignment, state.rootDomains)
                state.recompute()

                state.moveSink.addChannelingIntSet(state, 1, if (desired) 1L else 0L)

                val move = state.moveSink.list.first()
                val predicted = state.netDelta(move)
                state.apply(move)

                assertEquals(desired, state.assignment.boolValue(0), "$op $desired")
                assertTrue(state.assignment.intValue(0) in domain, "$op $desired")
                assertEquals(0L, predicted, "$op $desired")
                assertEquals(0L, state.cost, "$op $desired")
            }
        }
    }

    @Test
    fun `conditional product inverses should follow retained unary predicates`() {
        for (op in LinearOp.entries) {
            val problem = Problem(
                1,
                4,
                arrayOf(IntDomain(0, 2), IntDomain(0, 1), IntDomain(3, 3), IntDomain(0, 3)),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), op, 1),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                    Product(1, 2, 3),
                    Linear(intArrayOf(1), intArrayOf(3), LinearOp.EQ, 0),
                ),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            val sweep = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1)))
            state.invariants = sweep.network(4, 1)
            state.assignment.setInt(
                0,
                when (op) {
                    LinearOp.EQ -> 1L
                    LinearOp.GE -> 2L
                    else -> 0L
                },
            )
            state.assignment.setInt(2, 3)
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()
            val before = state.cost
            val objective = assertNotNull(sweep.functionalObjective(intArrayOf(3), longArrayOf(1), 0, true))

            ConditionalProductRepair(state, state.moveSink, 3, 4).propose()
            val move = state.moveSink.list.first()
            val costDelta = state.netDelta(move)
            val objectiveDelta = state.objectiveDelta(objective, move)
            state.apply(move)

            assertEquals(0L, state.assignment.intValue(3))
            assertEquals(-before, costDelta)
            assertEquals(-3.0, objectiveDelta)
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `ordered predicate complements should decline unreachable signed endpoints`() {
        for ((op, bound) in listOf(LinearOp.LE to Long.MAX_VALUE, LinearOp.GE to Long.MIN_VALUE)) {
            val problem = Problem(
                1,
                2,
                arrayOf(IntDomain(-1, 1), IntDomain(0, 1)),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), longArrayOf(1), intArrayOf(0), op, bound),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                ),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            val sweep = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1)))
            state.invariants = sweep.network(2, 1)
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()

            state.moveSink.addChannelingIntSet(state, 1, 0)

            assertTrue(state.moveSink.list.isEmpty())
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `multi-input conjunction fold over comparison predicates should propose a joint repair compound`() {
        // b0 <=> (x0 = x2), b1 <=> (x1 = x3), b2 <=> (op = 1), b3 <=> (b0 /\ b1 /\ b2); clause demands b3.
        val problem = Problem(
            numBoolVars = 4,
            numIntVars = 5,
            intDomains = arrayOf(
                IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 3), IntDomain(0, 2),
            ),
            factors = arrayOf<Factor>(Clause(intArrayOf(Lit.make(3, true)))),
        )
        val hints = listOf(
            DefinitionHint.Comparison(
                output = 0,
                coefficients = longArrayOf(1, -1),
                inputs = arrayOf<DefinitionHint.Operand>(
                    DefinitionHint.Operand.Variable(0), DefinitionHint.Operand.Variable(2),
                ),
                relation = LinearOp.EQ,
                bound = 0,
            ),
            DefinitionHint.Comparison(
                output = 1,
                coefficients = longArrayOf(1, -1),
                inputs = arrayOf<DefinitionHint.Operand>(
                    DefinitionHint.Operand.Variable(1), DefinitionHint.Operand.Variable(3),
                ),
                relation = LinearOp.EQ,
                bound = 0,
            ),
            DefinitionHint.Comparison(
                output = 2,
                coefficients = longArrayOf(1),
                inputs = arrayOf<DefinitionHint.Operand>(DefinitionHint.Operand.Variable(4)),
                relation = LinearOp.EQ,
                bound = 1,
            ),
            DefinitionHint.Fold(
                BoolFoldDefinition(
                    3,
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                    isAnd = true,
                ),
            ),
        )
        val sweep = assertNotNull(DefinitionalSweep.fromSource(problem, hints))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = sweep.network(5, 4)
        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 2)
        state.assignment.setInt(2, 2)
        state.assignment.setInt(3, 3)
        state.assignment.setInt(4, 0)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        assertEquals(1L, state.cost)

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
        val moves = state.moveSink.list
        assertTrue(moves.isNotEmpty())
        val move = moves.first()
        val predicted = state.netDelta(move)
        state.apply(move)

        assertEquals(-1L, predicted)
        assertEquals(0L, state.cost)
        assertTrue(state.assignment.boolValue(3))
        assertEquals(state.assignment.intValue(0), state.assignment.intValue(2))
        assertEquals(state.assignment.intValue(1), state.assignment.intValue(3))
        assertEquals(1L, state.assignment.intValue(4))
    }

    @Test
    fun `multi-input Boolean fold single-witness direction should repair a single input`() {
        // b2 <=> (b0 \/ b1); clause demands b2.
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(Clause(intArrayOf(Lit.make(2, true)))),
        )
        val sweep = assertNotNull(
            DefinitionalSweep.infer(
                problem,
                boolFolds = listOf(
                    BoolFoldDefinition(2, intArrayOf(Lit.make(0, true), Lit.make(1, true)), isAnd = false),
                ),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = sweep.network(0, 3)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        assertEquals(1L, state.cost)

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
        val move = state.moveSink.list.first()
        state.apply(move)

        assertEquals(0L, state.cost)
        assertTrue(state.assignment.boolValue(2))
    }

    @Test
    fun `conjunction fold over implied linear activators should align integers with Boolean flips`() {
        // b0 -> (x0 = x2), b1 -> (x1 = x3), b2 <=> (b0 /\ b1); clause demands b2.
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 4,
            intDomains = Array(4) { IntDomain(1, 3) },
            factors = arrayOf<Factor>(
                Linear.implied(Lit.make(0, true), longArrayOf(1, -1), intArrayOf(0, 2), LinearOp.EQ, 0L),
                Linear.implied(Lit.make(1, true), longArrayOf(1, -1), intArrayOf(1, 3), LinearOp.EQ, 0L),
                Clause(intArrayOf(Lit.make(2, true))),
            ),
        )
        val sweep = assertNotNull(
            DefinitionalSweep.infer(
                problem,
                boolFolds = listOf(
                    BoolFoldDefinition(2, intArrayOf(Lit.make(0, true), Lit.make(1, true)), isAnd = true),
                ),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = sweep.network(4, 3)
        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 2)
        state.assignment.setInt(2, 2)
        state.assignment.setInt(3, 3)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        assertEquals(1L, state.cost)

        state.factors[2].proposeRepairMoves(state, 2, state.moveSink)
        val move = state.moveSink.list.first()
        val predicted = state.netDelta(move)
        state.apply(move)

        assertEquals(-1L, predicted)
        assertEquals(0L, state.cost)
        assertTrue(state.assignment.boolValue(2))
        assertEquals(state.assignment.intValue(0), state.assignment.intValue(2))
        assertEquals(state.assignment.intValue(1), state.assignment.intValue(3))
    }

    @Test
    fun `conjunction fold over implied linear row with zero coefficient should skip zero term safely`() {
        // b0 -> (0*x0 + x1 = 1), b1 -> (x1 = 1), b2 <=> (b0 /\ b1); clause demands b2.
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 2) },
            factors = arrayOf<Factor>(
                Linear.implied(Lit.make(0, true), longArrayOf(0, 1), intArrayOf(0, 1), LinearOp.EQ, 1L),
                Linear.implied(Lit.make(1, true), longArrayOf(1), intArrayOf(1), LinearOp.EQ, 1L),
                Clause(intArrayOf(Lit.make(2, true))),
            ),
        )
        val sweep = assertNotNull(
            DefinitionalSweep.infer(
                problem,
                boolFolds = listOf(
                    BoolFoldDefinition(2, intArrayOf(Lit.make(0, true), Lit.make(1, true)), isAnd = true),
                ),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(1))
        state.invariants = sweep.network(2, 3)
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 0)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()
        assertEquals(1L, state.cost)

        state.factors[2].proposeRepairMoves(state, 2, state.moveSink)
        val move = state.moveSink.list.first()
        state.apply(move)

        assertEquals(0L, state.cost)
        assertTrue(state.assignment.boolValue(2))
        assertEquals(1L, state.assignment.intValue(1))
    }

    @Test
    fun `deep shared DAG of unrepairable OR folds should terminate within bounded visits`() {
        val layers = 18
        val width = 10
        val totalBools = layers * width + 1
        val folds = ArrayList<BoolFoldDefinition>(layers * width)
        for (layer in 1 until layers) {
            val prevBase = (layer - 1) * width
            val curBase = layer * width
            val prevLits = IntArray(width) { Lit.make(prevBase + it, true) }
            for (k in 0 until width) {
                folds.add(BoolFoldDefinition(curBase + k, prevLits, isAnd = false))
            }
        }
        val topBase = (layers - 1) * width
        val rootOut = layers * width
        folds.add(BoolFoldDefinition(rootOut, IntArray(width) { Lit.make(topBase + it, true) }, isAnd = false))
        val problem = Problem(
            numBoolVars = totalBools,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(Clause(intArrayOf(Lit.make(rootOut, true)))),
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem, boolFolds = folds))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(1))
        state.invariants = sweep.network(0, totalBools)
        sweep.sweep(state.assignment, state.rootDomains)
        state.recompute()

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

        assertEquals(0, state.moveSink.size)
    }
}

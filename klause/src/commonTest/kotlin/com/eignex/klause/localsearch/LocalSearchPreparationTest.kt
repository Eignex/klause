package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.objective.objectiveBoundOverlay
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LocalSearchPreparationTest {
    @Test
    fun `another arm should complete shared preparation without repeating completed factors`() {
        var expired = false
        val visits = IntArray(512)
        val factors = Array<Factor>(visits.size) { fid ->
            val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false)))
            object : Factor by clause, Invariant {
                override val boolVars: IntArray
                    get() {
                        visits[fid]++
                        if (fid == 255) expired = true
                        return clause.boolVars
                    }
            }
        }
        val problem = Problem(1, 0, emptyArray(), factors)
        visits.fill(0)
        expired = false
        val preparation = LocalSearchPreparation(problem, emptyArray())

        assertNull(preparation.get(ExecutionControl { expired }))
        assertEquals(256, visits.sum())
        val completed = assertNotNull(preparation.get(ExecutionControl.Never))

        assertContentEquals(IntArray(512) { it }, completed.boolOccurrences[0])
        assertTrue(visits.all { it == 2 })
        assertSame(completed, preparation.get(ExecutionControl { true }))
    }

    @Test
    fun `another arm should receive the original shared preparation failure`() {
        val failure = Error("scoring projection failed")
        var failNextVisit = false
        val clause = Clause(intArrayOf(Lit.make(0, true)))
        val factor = object : Factor by clause, Invariant {
            override val boolVars: IntArray
                get() {
                    if (failNextVisit) {
                        failNextVisit = false
                        throw failure
                    }
                    return clause.boolVars
                }
        }
        val problem = Problem(1, 0, emptyArray(), arrayOf<Factor>(factor))
        val preparation = LocalSearchPreparation(problem, emptyArray())
        failNextVisit = true

        assertSame(failure, assertFailsWith<Error> { preparation.get(ExecutionControl.Never) })
        assertSame(failure, assertFailsWith<Error> { preparation.get(ExecutionControl.Never) })
        assertNull(preparation.get(ExecutionControl { true }))
    }

    @Test
    fun `cancellation predicate failure should leave preparation resumable`() {
        val failure = IllegalArgumentException("cancellation predicate failed")
        val clause = Clause(intArrayOf(Lit.make(0, true)))
        val problem = Problem(1, 0, emptyArray(), arrayOf<Factor>(clause))
        val preparation = LocalSearchPreparation(problem, emptyArray())

        val observed = assertFailsWith<IllegalArgumentException> {
            preparation.get(ExecutionControl { throw failure })
        }
        assertSame(failure, observed)
        assertNotNull(preparation.get(ExecutionControl.Never))
    }

    @Test
    fun `repeated coordinates should dispatch one invariant update per move`() {
        val variants = listOf(Move.BoolFlip(0), Move.IntSet(0, 1L), Move.RealSet(0, 1.0))
        for (move in variants) {
            var updates = 0
            val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false)))
            val factor = object : Factor by clause, Invariant {
                override val variables = MixedVars(
                    spanInts = intArrayOf(0, 0),
                    boundInts = intArrayOf(0),
                    boolVars = intArrayOf(0, 0),
                    reals = intArrayOf(0, 0),
                )

                override val boolVars: IntArray get() = variables.boolVars
                override val intVars: IntArray get() = variables.ints

                override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
                    updates++
                    return 0
                }

                override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
                    updates++
                    return 0
                }

                override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int {
                    updates++
                    return 0
                }
            }
            val problem = Problem(
                1,
                1,
                arrayOf(IntDomain(0, 1)),
                arrayOf<Factor>(factor),
                numRealVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(1.0),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
            state.recompute()

            state.apply(move)

            assertEquals(1, updates, "$move")
        }
    }

    @Test
    fun `completed indexes should preserve factor order and exclude inert invariants`() {
        val clause = Clause(intArrayOf(Lit.make(0, true)))
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 5)),
            factors = arrayOf<Factor>(
                clause,
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 2.5),
                Clause(intArrayOf(Lit.make(0, false))),
                object : Factor by clause, Propagator {},
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val preparation = LocalSearchPreparation(problem, arrayOf(IntDomain(0, 5)))

        val completed = assertNotNull(preparation.get(ExecutionControl.Never))

        assertContentEquals(intArrayOf(0, 2), completed.boolOccurrences[0])
        assertContentEquals(intArrayOf(1), completed.intOccurrences[0])
        assertContentEquals(intArrayOf(1), completed.realOccurrences[0])
        assertSame(NoInvariant, completed.invariants[3])
    }

    @Test
    fun `objective ratchet should append its occurrence without changing the source index`() {
        val source = Problem(
            3,
            0,
            emptyArray(),
            listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
            ),
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(0, 1, 0))
        val (overlay) = assertNotNull(objectiveBoundOverlay(source, objective))
        val preparation = LocalSearchPreparation(source, LocalSearchModel.of(source).domains)
        val overlayPreparation = assertNotNull(preparation.withObjectiveBound(source, LocalSearchModel.of(overlay)))

        val appended = assertNotNull(overlayPreparation.get(ExecutionControl.Never))
        val base = assertNotNull(preparation.get(ExecutionControl.Never))

        assertContentEquals(intArrayOf(0, 1, 2), appended.boolOccurrences[1])
        assertContentEquals(intArrayOf(0, 1), base.boolOccurrences[1])
        assertSame(base.boolOccurrences[0], appended.boolOccurrences[0])
    }
}

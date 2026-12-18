package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.maximalAmoCliques
import com.eignex.klause.factor.bool.internals.mergeCliques
import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.time.Duration

class PresolveSharedTest {
    @Test
    fun `a coefficient gcd should remain positive when the minimum long has a smaller divisor`() {
        val coefficients = longArrayOf(Long.MIN_VALUE, 6L)

        assertEquals(2L, PresolveShared.gcdOf(coefficients))
    }

    @Test
    fun `an unrepresentable signed coefficient gcd should retain its magnitude bits`() {
        val coefficients = longArrayOf(Long.MIN_VALUE, 0L)

        assertEquals(Long.MIN_VALUE, PresolveShared.gcdOf(coefficients))
    }

    @Test
    fun `complexity should sum factors unfixed columns and integer span bit lengths without overflow`() {
        assertEquals(0L, PresolveShared.problemComplexity(0, emptyArray()))
        for ((domains, expected) in listOf(
            emptyArray<IntDomain>() to 3L,
            arrayOf(IntDomain(Long.MIN_VALUE, Long.MIN_VALUE), IntDomain(Long.MAX_VALUE, Long.MAX_VALUE)) to 3L,
            arrayOf(IntDomain(0, 1)) to 4L,
            arrayOf(IntDomain(-5, 5).excludeValue(0)) to 7L,
            arrayOf(IntDomain(0, 1_000_000_000L)) to 33L,
            arrayOf(IntDomain(0, Long.MAX_VALUE)) to 66L,
            arrayOf(IntDomain(Long.MIN_VALUE, -4)) to 66L,
            arrayOf(IntDomain(Long.MIN_VALUE, 0)) to 67L,
            arrayOf(IntDomain(-1, Long.MAX_VALUE)) to 67L,
            arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)) to 67L,
            Array(4) { IntDomain(Long.MIN_VALUE, Long.MAX_VALUE) } to 259L,
        )) {
            val complexity = PresolveShared.problemComplexity(3, domains)

            assertEquals(expected, complexity, domains.contentToString())
        }
        assertEquals(
            3L + 2L + 1L + 30L,
            PresolveShared.problemComplexity(
                3,
                arrayOf(IntDomain(0, 1_000_000_000L)),
                unfixedBools = 2,
                unfixedReals = 1,
            ),
        )
    }

    @Test
    fun `closing open integer column sides should strictly decrease complexity`() {
        val bothOpen = PresolveShared.intColumnComplexity(false, 0L, false, 0L)
        val lowerOnly = PresolveShared.intColumnComplexity(true, 0L, false, 0L)
        val upperOnly = PresolveShared.intColumnComplexity(false, 0L, true, 0L)
        val widestClosed = PresolveShared.intColumnComplexity(true, Long.MIN_VALUE, true, Long.MAX_VALUE)
        val fixed = PresolveShared.intColumnComplexity(true, 7L, true, 7L)

        assertEquals(lowerOnly, upperOnly)
        assertEquals(66L, bothOpen)
        assertEquals(65L, lowerOnly)
        assertEquals(64L, widestClosed)
        assertEquals(0L, fixed)
    }

    @Test
    fun `matrix complexity should match pre-load complexity identically for source and finite lanes`() {
        val sourceProblem = Problem(
            numBoolVars = 3,
            numIntVars = 4,
            intDomains = arrayOf(
                IntDomain(0, 1_000_000_000L),
                IntDomain(-5, 5).excludeValue(0),
                IntDomain(0, 10),
                IntDomain(0, 10),
            ),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 50),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 2.5),
            realUpper = doubleArrayOf(10.0, 2.5),
            openIntLo = booleanArrayOf(false, false, true, true),
            openIntHi = booleanArrayOf(false, false, false, true),
        )
        val sourceMatrix = checkNotNull(PresolveMatrixCodec.load(sourceProblem, foldSingleVar = false))
        assertEquals(PresolveShared.sourceProblemComplexity(sourceProblem), matrixComplexity(sourceMatrix))

        val finiteSource = Problem(
            numBoolVars = 3,
            numIntVars = 3,
            intDomains = arrayOf(
                IntDomain(0, 1_000_000_000L),
                IntDomain(-5, 5).excludeValue(0),
                IntDomain(4, 4),
            ),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 50),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 2.5),
            realUpper = doubleArrayOf(10.0, 2.5),
        ).bake()
        val finiteMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(finiteSource, foldSingleVar = false))
        assertEquals(PresolveShared.finiteProblemComplexity(finiteSource), matrixComplexity(finiteMatrix))
    }

    @Test
    fun `rebuilding and reseeding should preserve captured resource settings`() {
        val settings = ProblemSettings(DomainStorageSettings(8), 17, 101, 203)
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyList(), settings = settings).bake()

        val rebuilt = PresolveShared.rebuildProblem(problem, problem.factors.toList())
        val reseeded = RootBaker.reseed(rebuilt, BakeConfig())

        assertEquals(settings, reseeded.settings)
        assertEquals(problem.rootIntDomain(0), reseeded.rootIntDomain(0))
    }

    private fun pos(v: Int) = Lit.make(v, true)

    @Test
    fun `rebuilding with an expired deadline should skip SAC tightening`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            factors = listOf(
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            ),
        ).bake(ExecutionControl.after(Duration.ZERO))

        val rebuilt = PresolveShared.rebuildProblem(
            problem,
            problem.factors.toList(),
            bakeConfig = BakeConfig(probeIntBounds = true),
        )

        assertEquals(0L, rebuilt.rootIntDomain(0).min)
        assertEquals(0L, rebuilt.rootIntDomain(1).min)
    }

    @Test
    fun `charges through a rebuilt problem should consume the originating allowance`() {
        val budget = PresolveBudget(1000)
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyList())
            .bake(budget.orSpent(ExecutionControl.Never))
        val rebuilt = PresolveShared.rebuildProblem(problem, problem.factors.toList())

        val remaining = budget.remaining()
        rebuilt.cancellation.charge(25)

        assertEquals(remaining - 25L, budget.remaining())
    }

    @Test
    fun `a knapsack should yield a clique only over literal pairs exceeding the bound`() {
        val problem = Problem(
            3,
            0,
            emptyArray(),
            listOf(PseudoBoolean(longArrayOf(5, 4, 1), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 6L)),
        )
        assertEquals(listOf(setOf(pos(0), pos(1))), maximalAmoCliques(problem.factors.asList()))
    }

    @Test
    fun `overlapping binary cliques should merge into one maximal clique`() {
        val problem = Problem(
            3,
            0,
            emptyArray(),
            listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
            ),
        )
        assertEquals(listOf(setOf(pos(0), pos(1), pos(2))), maximalAmoCliques(problem.factors.asList()))
    }

    @Test
    fun `a literal should join a clique only when it conflicts with every member`() {
        val merged = mergeCliques(
            listOf(setOf(0, 1, 2), setOf(1, 3), setOf(2, 3)),
        )
        assertEquals(setOf(setOf(0, 1, 2), setOf(1, 2, 3)), merged.toSet())
    }

    @Test
    fun `a cancelled merge should return the base cliques unextended`() {
        val base = listOf(setOf(0, 1), setOf(1, 2), setOf(0, 2))
        val merged = mergeCliques(base, ExecutionControl { true })

        assertEquals(base.toSet(), merged.toSet())
    }

    @Test
    fun `maxIntSpan should saturate an overflowing span`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)), emptyList())
        assertEquals(Long.MAX_VALUE, PresolveShared.maxIntSpan(problem))
    }
}

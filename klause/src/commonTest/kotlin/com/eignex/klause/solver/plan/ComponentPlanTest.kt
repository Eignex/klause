package com.eignex.klause.solver.plan

import com.eignex.klause.boundsUpTo
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntVars
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.openBounds
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.withPropagation
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solver.pipeline.linear.search
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.EncodedTheoryFactor
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.qflra.exactTheoryOwnable
import com.eignex.klause.theory.replacedEncoders
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ComponentPlanTest {

    private fun factorDeclaring(complete: Boolean) = object : Factor {
        override val variables: VarList = IntVars(intArrayOf(0))
        override val linearForm: LinearForm =
            listOf(LinearRow.ofInts(intArrayOf(0), longArrayOf(1), LinearOp.LE, 5)).let { rows ->
                if (complete) LinearForm.Conjunction(rows) else LinearForm.Relaxation(rows)
            }
        override fun remap(mapping: VarRemap): Factor = this
        override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.LINEAR) { int(0) }
    }

    private fun specOf(vararg factors: Factor) = Problem(0, boundsUpTo(9), arrayOf(*factors))

    @Test
    fun `declared complete relation should keep finite variable ownership with CP`() {
        val plan = specOf(factorDeclaring(complete = true)).componentPlan()

        assertEquals(FactorOwner.THEORY, plan.factorOwner(0))
        assertEquals(IntVariableOwner.CP, plan.intOwner(0))
    }

    @Test
    fun `unknown factor kind declaring nothing should be held by CP`() {
        val plan = specOf(factorDeclaring(complete = false)).componentPlan()

        assertEquals(FactorOwner.CP, plan.factorOwner(0))
        assertEquals(IntVariableOwner.CP, plan.intOwner(0))
    }

    @Test
    fun `cardinality should be exact theory ownable`() {
        val cardinality = Cardinality.atMostOne(intArrayOf(Lit.make(0, true), Lit.make(1, true)))

        assertEquals(true, cardinality.exactTheoryOwnable)
    }

    @Test
    fun `exact reader should accept finite rational coefficients on integer terms`() {
        val exact = Linear(
            intVars = intArrayOf(0),
            intCoeffs = doubleArrayOf(2.0),
            realVars = intArrayOf(0),
            realCoeffs = doubleArrayOf(1.0),
            op = LinearOp.LE,
            bound = 3.0,
        )
        val fractional = Linear(
            intVars = intArrayOf(0),
            intCoeffs = doubleArrayOf(0.5),
            realVars = intArrayOf(0),
            realCoeffs = doubleArrayOf(1.0),
            op = LinearOp.LE,
            bound = 3.0,
        )

        assertEquals(true, exact.exactTheoryOwnable)
        assertEquals(true, fractional.exactTheoryOwnable)
    }

    @Test
    fun `finite component planning should keep the specialized increasing propagator`() {
        val model = Problem(
            0,
            2,
            Array(2) { com.eignex.klause.ir.IntDomain(0, 9) },
            listOf(Increasing(intArrayOf(0, 1), strict = true)),
        )

        assertEquals(FactorOwner.CP, model.componentPlan(preferFinite = true).factorOwner(0))
        assertEquals(FactorOwner.CP, model.componentPlan().factorOwner(0))
        assertEquals(true, model.componentPlan().factorEncoded(0))
    }

    @Test
    fun `an ineligible whole source should install its eligible connected fragment without a prefix`() {
        for (reverse in listOf(false, true)) {
            val row = Linear(intArrayOf(1, -1), intArrayOf(2, 0), LinearOp.EQ, 1)
            val global = AllDifferent(intArrayOf(0, 1))
            val factors = if (reverse) arrayOf<Factor>(global, row) else arrayOf<Factor>(row, global)
            val source = Problem(0, 3, Array(3) { IntDomain(0, 1) }, factors,
                openIntHi = booleanArrayOf(false, false, true))
            val installations = mutableMapOf<EncodingTarget, Int>()
            val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
                val selected = if (factor === global) Encoder(EncoderSupport.UNSUPPORTED)
                else BuiltInEncoderProvider.select(factor, target)
                if (!selected.enforcesSource) selected else Encoder(selected.support) { view, encoding ->
                    installations[target] = (installations[target] ?: 0) + 1
                    selected.install(view, encoding)
                }
            })

            val plan = source.componentPlan(providers.prepare(source))
            val result = plan.search(source, plan.cpSourceDomains(source)).use {
                assertIs<ComponentResult.Consistent>(it.session.initialize())
                it.session.solve(source.numBoolVars)
            }

            val rowIndex = if (reverse) 1 else 0
            val globalIndex = if (reverse) 0 else 1
            assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
            assertEquals(FactorOwner.CP, plan.factorOwner(globalIndex))
            assertFalse(plan.factorEncoded(globalIndex))
            assertTrue(plan.factorEncoded(rowIndex))
            assertEquals(1, installations[EncodingTarget.LINEAR])
            assertEquals(0, installations[EncodingTarget.DIFFERENCE] ?: 0)
            val relation = assertIs<EncodedTheoryFactor>(
                assertNotNull(plan.encodedTheoryFragment(source)).factors.single(),
            )
            assertEquals(rowIndex, relation.attribution.sourceFactorIndex)
            assertIs<SearchResult.Satisfied>(result)
        }
    }

    private fun tighteningFactors(): List<Factor> = listOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3))

    @Test
    fun `a composed theory fragment should leave native clauses to the shared watcher`() {
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val row = realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0)
        val source = realProblem(clause, row, numBoolVars = 2)

        val plan = source.componentPlan()

        assertEquals(FactorOwner.SHARED, plan.factorOwner(0))
        val kept = assertIs<EncodedTheoryFactor>(plan.composedTheoryFragment(source).factors.single())
        assertEquals(row, kept.source)
    }

    @Test
    fun `arithmetic eligible globals should retain enumerated coordinate ownership`() {
        val spec = Problem(0, boundsUpTo(9, 9, 9), arrayOf(
            AllDifferent(intArrayOf(0, 1)),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 5),
        ))

        val partition = spec.variablePartition()

        assertTrue(partition.isTheoryEligible(0))
        assertTrue(partition.isTheoryEligible(1))
        assertTrue(partition.isTheoryEligible(2))
        val plan = spec.componentPlan()
        for (variable in 0..2) assertEquals(IntVariableOwner.CP, plan.intOwner(variable))
    }

    @Test
    fun `component plan should keep open theory columns out of the CP projection`() {
        val spec = Problem(0, boundsUpTo(3, null, 3), arrayOf(
            AllDifferent(intArrayOf(0, 2)),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 4),
        ))

        val plan = spec.componentPlan()
        val cp = plan.cpProjection(spec, mapOf(0 to IntDomain(0, 3), 2 to IntDomain(0, 3)))

        assertEquals(IntVariableOwner.CP, plan.intOwner(0))
        assertEquals(IntVariableOwner.THEORY, plan.intOwner(1))
        assertEquals(FactorOwner.CP, plan.factorOwner(0))
        assertEquals(FactorOwner.THEORY, plan.factorOwner(1))
        assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
        assertEquals(0L, spec.intBounds.lower(1))
        assertFalse(spec.intBounds.hasUpper(1))
        assertEquals(2, cp.problem.numIntVars)
        assertEquals(0, cp.cpId(0))
        assertEquals(-1, cp.cpId(1))
        assertEquals(0, cp.sourceId(0))
    }

    @Test
    fun `theory fragment should keep declared domain holes and open sides`() {
        val holey = IntDomain(0, 3).excludeValue(1)
        val spec = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(holey, IntDomain(0, 1L shl 40), holey),
            factors = arrayOf(
                AllDifferent(intArrayOf(0, 2)),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 4),
            ),
            openIntHi = booleanArrayOf(false, true, false),
        )

        val plan = spec.componentPlan()
        val fragment = plan.theoryFragment(spec)

        assertEquals(IntVariableOwner.CP, plan.intOwner(0))
        assertEquals(IntVariableOwner.THEORY, plan.intOwner(1))
        assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
        assertEquals(holey, fragment.intDomainOrNull(0))
        assertFalse(fragment.intBounds.hasUpper(1))
        assertEquals(1, fragment.numFactors)
    }

    @Test
    fun `component plan should keep a bounded column on CP beside fractional theory rows`() {
        val spec = realProblem(
            Linear.reified(
                activatorLit = Lit.make(0, true),
                intVars = intArrayOf(0),
                intCoeffs = doubleArrayOf(0.5),
                realVars = intArrayOf(0),
                realCoeffs = doubleArrayOf(1.0),
                op = LinearOp.LE,
                bound = 3.0,
            ),
            numBoolVars = 1,
            intBounds = boundsUpTo(10),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(3.0),
        )

        val plan = spec.componentPlan()

        assertEquals(IntVariableOwner.CP, plan.intOwner(0))
        assertEquals(FactorOwner.THEORY, plan.factorOwner(0))
    }

    @Test
    fun `component plan should reject a different model with the same shape`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), tighteningFactors())
        val unrelated = source.withFactors(source.factors.copyOf())
        val plan = source.componentPlan(preferFinite = true)

        assertFailsWith<IllegalArgumentException> { plan.cpSourceDomains(unrelated) }
        assertFailsWith<IllegalArgumentException> { plan.theoryFragment(unrelated) }
    }

    @Test
    fun `withoutAppendedFactor should reject an unrelated factor prefix`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), tighteningFactors())
        val appended = source.withFactors(source.factors + Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2))
        val unrelated = source.withFactors(arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1)))
        val plan = appended.componentPlan(preferFinite = true)

        assertFailsWith<IllegalArgumentException> { plan.withoutAppendedFactor(unrelated) }
    }

    @Test
    fun `an installed difference encoder should constrain an improving cutoff`() {
        val minimum = Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0)
        val placeholder = Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 1)
        val source = Problem(0, openBounds(2), arrayOf(minimum, placeholder))
        val providers = replacedEncoders({ factor, target ->
            factor === minimum && target == EncodingTarget.LINEAR
        }) { _, _ -> EncoderDecline.UNSUPPORTED }
        val original = source.componentPlan(providers.prepare(source))
        val cutoff = source.withFactors(arrayOf(minimum, Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, -1)))
        val tightened = original.forObjectiveRound(cutoff, appended = true)

        tightened.search(cutoff, emptyMap()).use { planned ->
            assertIs<ComponentResult.Conflict>(planned.session.initialize())
        }
    }

    @Test
    fun `forObjectiveRound should reject changed objective row coefficients`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), tighteningFactors())
        val planned = source.withFactors(source.factors + Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2))
        val changed = source.withFactors(source.factors + Linear(intArrayOf(2), intArrayOf(0), LinearOp.LE, 2))
        val plan = planned.componentPlan(preferFinite = true)

        assertFailsWith<IllegalArgumentException> { plan.forObjectiveRound(changed, appended = true) }
    }

    @Test
    fun `forObjectiveRound should reject holes in an open declaration`() {
        val source = Problem(0, openBounds(), tighteningFactors().toTypedArray())
        val holed = Problem(0, 1, arrayOf(IntDomain(0, 3).excludeValue(1)), source.factors)
        val plan = source.componentPlan()

        assertFailsWith<IllegalArgumentException> { plan.forObjectiveRound(holed, appended = false) }
    }

    @Test
    fun `pure finite model with CP-only factor should skip linear theory encoding`() {
        val global = AllDifferent(intArrayOf(0, 1))
        val row = Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 5)
        val source = Problem(0, boundsUpTo(9, 9, 9), arrayOf(global, row))
        val installations = mutableMapOf<EncodingTarget, Int>()
        val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
            val selected = if (factor === global) Encoder(EncoderSupport.UNSUPPORTED)
            else BuiltInEncoderProvider.select(factor, target)
            if (!selected.enforcesSource) selected else Encoder(selected.support) { view, encoding ->
                installations[target] = (installations[target] ?: 0) + 1
                selected.install(view, encoding)
            }
        })

        val plan = source.componentPlan(providers.prepare(source))

        assertEquals(ProblemPipeline.FINITE_CP, plan.theoryPipeline)
        assertEquals(0, installations[EncodingTarget.LINEAR] ?: 0)
        assertEquals(0, installations[EncodingTarget.DIFFERENCE] ?: 0)
    }

    @Test
    fun `open linear chain should encode once in linear BFS and honor cancellation`() {
        val n = 400
        val chain = Array<Factor>(n) { i ->
            if (i < n - 1) Linear(intArrayOf(1, -1), intArrayOf(i, i + 1), LinearOp.LE, 1)
            else AllDifferent(intArrayOf(n, n + 1))
        }
        val openHi = BooleanArray(n + 2) { it == 0 }
        val source = Problem(0, n + 2, Array(n + 2) { IntDomain(0, 10) }, chain, openIntHi = openHi)
        val installations = mutableMapOf<EncodingTarget, Int>()
        val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
            val selected = if (factor is AllDifferent) Encoder(EncoderSupport.UNSUPPORTED)
            else BuiltInEncoderProvider.select(factor, target)
            if (!selected.enforcesSource) selected else Encoder(selected.support) { view, encoding ->
                installations[target] = (installations[target] ?: 0) + 1
                selected.install(view, encoding)
            }
        })

        val plan = source.componentPlan(providers.prepare(source))

        assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
        assertEquals(n - 1, installations[EncodingTarget.LINEAR])
        assertFalse(plan.factorEncoded(n - 1))
        for (i in 0 until n - 1) assertTrue(plan.factorEncoded(i))

        var polls = 0
        val stopped = source.buildComponentPlan(
            projections = providers.prepare(source),
            cancellation = ExecutionControl { ++polls > n + 20 },
        )
        assertEquals(ProblemPipeline.UNSUPPORTED_OPEN, stopped.theoryPipeline)
        assertEquals(EncoderDecline.RESOURCE, stopped.encodingDecline)
    }

    @Test
    fun `propagation only providers should plan finite models without an encoder role`() {
        val cpOnly = FactorProjectionProviders.Empty.withPropagation(BuiltInPropagationProjectionProvider)
        val finite = Problem(
            1,
            1,
            arrayOf(IntDomain(0, 5)),
            arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, true))),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
            ),
        )

        val finitePlan = finite.prepareExecutionPlan(cpOnly)

        assertEquals(PreparedExecutionKind.FINITE_LINEAR, finitePlan.kind)
        assertEquals(ProblemPipeline.FINITE_CP, finitePlan.componentPlan?.theoryPipeline)
        assertTrue(finitePlan.capabilities.admission(ExecutionStrategy.COMPLETE).runnable)
        assertFalse(finitePlan.capabilities.admission(ExecutionStrategy.LOCAL_SEARCH).runnable)
    }

    @Test
    fun `propagation only providers should decline open models without an encoder role`() {
        val cpOnly = FactorProjectionProviders.Empty.withPropagation(BuiltInPropagationProjectionProvider)
        val open = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 1)),
            arrayOf<Factor>(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0)),
            openIntHi = booleanArrayOf(true),
        )

        val openPlan = open.prepareExecutionPlan(cpOnly)

        assertEquals(ProblemPipeline.UNSUPPORTED_OPEN, openPlan.componentPlan?.theoryPipeline)
        assertEquals(EncoderDecline.UNSUPPORTED, openPlan.componentPlan?.encodingDecline)
        assertFalse(openPlan.capabilities.admission(ExecutionStrategy.COMPLETE).runnable)
    }
}

package com.eignex.klause.projection

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.*
import com.eignex.klause.factor.bool.*
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.*
import com.eignex.klause.factor.objective.MutableObjectiveBound
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.scheduling.*
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.*
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.RelaxationCapability
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.NoInvariant
import com.eignex.klause.localsearch.invariantProjection
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.NoPropagator
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class FactorExecutionCapabilitiesTest {
    @Test
    fun `a real extremum without leaf enforcement should have no finite assignment check`() {
        val factor = ArrayMinMax.real(2, intArrayOf(0, 1), max = true)
        val problem = Problem(0, 0, emptyArray(), arrayOf<Factor>(factor),
            numRealVars = 3, realLower = DoubleArray(3), realUpper = DoubleArray(3) { 1.0 })

        val direct = factor.executionCapabilities()
        val captured = FactorProjectionProviders.Default.prepare(problem).capabilities(0)

        assertEquals(AssignmentCheckCapability.UNSUPPORTED, direct.propagationCheck)
        assertEquals(captured, direct)
    }

    @Test
    fun `built-in factors should materialize their declared execution routes`() {
        val literals = intArrayOf(Lit.make(0, true), Lit.make(1, false))
        val filtering = FactorExecutionCapabilities(
            PropagationCapability.SOUND_FILTERING, AssignmentCheckCapability.EXACT,
            AssignmentCheckCapability.EXACT, ScoringCapability.GRADED, RelaxationCapability.NONE,
        )
        val domain = filtering.copy(propagation = PropagationCapability.DOMAIN_FILTERING)
        val bounds = filtering.copy(propagation = PropagationCapability.BOUNDS_FILTERING)
        val domainLp = domain.copy(relaxation = RelaxationCapability.SOUND)
        val boundsLp = bounds.copy(relaxation = RelaxationCapability.SOUND)
        val filteringLp = filtering.copy(relaxation = RelaxationCapability.SOUND)
        val continuous = FactorExecutionCapabilities(
            PropagationCapability.INERT, AssignmentCheckCapability.SOURCE_CERTIFICATION,
            AssignmentCheckCapability.SOURCE_CERTIFICATION, ScoringCapability.HEURISTIC, RelaxationCapability.NONE,
        )
        val continuousLp = continuous.copy(relaxation = RelaxationCapability.SOUND)
        val inert = continuous.copy(scoring = ScoringCapability.INERT)
        val emptyDomain = inert.copy(propagation = PropagationCapability.SOUND_FILTERING,
            propagationCheck = AssignmentCheckCapability.EXACT)
        val objective = continuous.copy(propagationCheck = AssignmentCheckCapability.UNSUPPORTED)
        val redundant = filtering.copy(scoring = ScoringCapability.INERT,
            assignmentCheck = AssignmentCheckCapability.REDUNDANT)
        val gaussianParity = filtering.copy(scoring = ScoringCapability.INERT,
            assignmentCheck = AssignmentCheckCapability.UNSUPPORTED)
        val wide = List(3) { WideAffineInt(mapOf(it to BIG_ONE), BIG_ZERO) }
        val real = ArrayMinMax.real(2, intArrayOf(0, 1), max = true)
        val factors = listOf(
            Table(intArrayOf(0, 1), longArrayOf(0, 0, 1, 1)) to domainLp,
            Table(intArrayOf(0, 1), longArrayOf(0, 0), longArrayOf(1, 1)) to domain,
            ConflictTable(intArrayOf(0, 1), longArrayOf(0, 0), longArrayOf(1, 1)) to filtering,
            Element(0, 1, longArrayOf(0, 1), false) to domainLp,
            Element(0, 1, longArrayOf(2, 3), true) to domainLp,
            Mdd(intArrayOf(0), intArrayOf(1, 1), intArrayOf(0, 3), longArrayOf(0, 0, 0), 0, intArrayOf(0), 3) to
                domainLp,
            Regular(intArrayOf(0), 2, 2, longArrayOf(1, 2, 2, 1), 1, intArrayOf(2)) to domainLp,
            SparseRegular(
                intArrayOf(0), 2, intArrayOf(1, 1), longArrayOf(10, 20), intArrayOf(1, 2), 1, intArrayOf(2),
            ) to domain,
            AllDifferent(intArrayOf(0, 1)) to domainLp,
            AllDifferentTuples(listOf(intArrayOf(0, 1), intArrayOf(2, 3))) to filtering,
            BinPacking(intArrayOf(0, 1), longArrayOf(2, 3), 4) to filtering,
            AllDifferent(intArrayOf(0, 1), presents = literals, boundsConsistent = true) to domainLp,
            GlobalCardinality(
                intArrayOf(0, 1),
                longArrayOf(0, 1),
                countLow = intArrayOf(0, 0),
                countHigh = intArrayOf(2, 2),
            ) to domainLp,
            NValue(0, intArrayOf(1, 2)) to domainLp,
            Reified(2, NValue(0, intArrayOf(1, 2))) to filtering,
            Reified(2, Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1)) to filtering,
            Inverse(intArrayOf(0, 1), intArrayOf(2, 3)) to domain,
            SymmetricAllDifferent(intArrayOf(0, 1)) to domainLp,
            ValuePrecede(0, 1, intArrayOf(0, 1)) to domain,
            ValuePrecedeChain(longArrayOf(0, 1, 2), intArrayOf(0, 1, 2)) to domain,
            ArrayMinMax(0, intArrayOf(1, 2), true) to boundsLp,
            ArrayMinMax(0, intArrayOf(1, 2), false) to boundsLp,
            Product(0, 1, 2) to boundsLp,
            Increasing(intArrayOf(0, 1), true) to boundsLp,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1) to boundsLp,
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0) to
                continuousLp,
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 1) to boundsLp,
            Clause(literals) to filteringLp,
            Cardinality(literals, 0, 1) to filteringLp,
            PseudoBoolean(longArrayOf(1, 2), literals, PbOp.LE, 2) to filteringLp,
            ReifiedCardinality(2, literals, 0, 1) to filteringLp,
            ReifiedPseudoBoolean(2, longArrayOf(1, 2), literals, PbOp.LE, 2) to filteringLp,
            ComparisonClause(intArrayOf(0), arrayOf(LinearOp.LE), longArrayOf(1)) to filtering,
            Xor(literals, 1) to filtering,
            Circuit(intArrayOf(0, 1)) to filteringLp,
            Circuit(intArrayOf(0, 1), true) to filteringLp,
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1) to filteringLp,
            Cumulative.unary(intArrayOf(0, 1), longArrayOf(1, 1)) to filteringLp,
            BoxPacking(3, intArrayOf(0, 1, 2, 3, 1, 2), intArrayOf(3, 3, 3, 2, 2, 2), true) to filtering,
            Diffn(intArrayOf(0, 1), intArrayOf(2, 3), longArrayOf(1, 1), longArrayOf(1, 1)) to filteringLp,
            LexLess(intArrayOf(0), intArrayOf(1), true) to filtering,
            Sort(intArrayOf(0, 1), intArrayOf(2, 3)) to filtering,
            Product.mixed(0, 0, 1) to continuousLp,
            Product.real(0, 0, 1) to continuous,
            RealFiniteDomain(0, doubleArrayOf()) to emptyDomain,
            RealFiniteDomain(0, doubleArrayOf(0.125, 0.375)) to continuous,
            Power(
                Power.Coordinate.Real(SourceRealId(0)),
                2,
                Power.Coordinate.Real(SourceRealId(1)),
            ) to continuous,
            Linear.reified(
                Lit.make(0, true),
                intArrayOf(0),
                doubleArrayOf(1.0),
                intArrayOf(0),
                doubleArrayOf(1.0),
                LinearOp.LE,
                1.0,
            ) to continuousLp,
            ObjectiveBoundFactor(
                intArrayOf(0),
                longArrayOf(1),
                intArrayOf(0),
                longArrayOf(1),
                MutableObjectiveBound(0),
            ) to objective,
            GaussianXor(listOf(Xor(literals, 1))) to gaussianParity,
            SymmetryHandling(listOf(intArrayOf(1, 0) to intArrayOf(1, 0))) to redundant,
            Abs(0, 1) to domainLp,
            Abs(wide[0], wide[1]) to boundsLp,
            Abs.real(0, 1) to continuousLp,
            DivMod(0, 1, 2, 3) to domain,
            DivMod(wide[0], BIG_ONE, wide[1], wide[2]) to bounds,
            RootedTree(intArrayOf(0), intArrayOf(1), 0, literals, intArrayOf(Lit.make(2, true))) to domainLp,
            real.leafEnforcedCopy() to inert.copy(relaxation = RelaxationCapability.SOUND),
            Element.real(0, 1, doubleArrayOf(0.0, 1.0)) to continuousLp.copy(
                propagation = PropagationCapability.BOUNDS_FILTERING),
            AllDifferent(intArrayOf(0, 1), boundsConsistent = true) to boundsLp,
            AllDifferent(List(2) { AllDifferent.Operand(intArrayOf(Term.ofIntVar(it)), listOf(BigFraction.ONE)) }) to
                filtering,
            AllDifferent(List(2) { AllDifferent.Operand(intArrayOf(Term.ofRealVar(it)), listOf(BigFraction.ONE)) }) to
                continuous,
            RealFunction(RealFunction.Kind.EXP, 0, 1) to continuous,
            Power(0, 2, 1) to domain,
            Power(Power.Coordinate.Real(SourceRealId(0)), 1, Power.Coordinate.Real(SourceRealId(1))) to continuousLp,
            Product.real(0, 1, 2, 0, doubleArrayOf(1.0)) to continuousLp,
            Product.real(0, 1, 2, 0, doubleArrayOf(1.0, 2.0)) to continuous,
            Product.real(0, 1, 2, 0, doubleArrayOf(1.0, 2.0), literals) to continuousLp,
        )
        val problem = Problem(4, 4, Array(4) { IntDomain(0, 3) }, factors.map { it.first }.toTypedArray(),
            numRealVars = 3, realLower = DoubleArray(3), realUpper = DoubleArray(3) { 2.0 })
        val providers = FactorProjectionProviders.Default
        val prepared = providers.prepare(problem)

        for ((id, entry) in factors.withIndex()) {
            val (factor, expected) = entry
            val capabilities = factor.executionCapabilities()
            val name = "$id ${factor::class.simpleName}"
            assertEquals(expected, capabilities.copy(inertReason = null), name)
            assertEquals(capabilities, prepared.capabilities(id), name)
            val propagation = assertNotNull(providers.propagation.select(factor))
            val scoring = assertNotNull(providers.scoring.select(factor))
            assertEquals(expected.propagation == PropagationCapability.INERT, propagation.inertReason != null, name)
            assertEquals(expected.scoring == ScoringCapability.INERT, scoring.inertReason != null, name)
            assertEquals(
                capabilities.propagation == PropagationCapability.INERT,
                factor.propagatorProjection() === NoPropagator,
                factor::class.simpleName,
            )
            assertEquals(
                capabilities.scoring == ScoringCapability.INERT,
                factor.invariantProjection() === NoInvariant,
                factor::class.simpleName,
            )
            if (capabilities.propagation == PropagationCapability.INERT ||
                capabilities.scoring == ScoringCapability.INERT
            ) {
                assertNotNull(capabilities.inertReason, factor::class.simpleName)
            }
        }
    }

    @Test
    fun `structural-only custom factor should refuse execution`() {
        val factor = object : Factor by Clause(intArrayOf(Lit.make(0, true))) {}

        assertFailsWith<IllegalStateException> { factor.propagatorProjection() }
        assertFailsWith<IllegalStateException> { factor.invariantProjection() }
    }

    @Test
    fun `custom factor implementing engine interfaces should project to itself`() {
        val factor = object : Factor by Clause(intArrayOf(Lit.make(0, true))), Propagator, Invariant {}

        assertSame(factor, factor.propagatorProjection())
        assertSame(factor, factor.invariantProjection())
    }

    @Test
    fun `propagation-only custom factor should have inert scoring`() {
        val factor = object : Factor by Clause(intArrayOf(Lit.make(0, true))), Propagator {}

        assertSame(factor, factor.propagatorProjection())
        assertSame(NoInvariant, factor.invariantProjection())
        assertEquals(ScoringCapability.INERT, factor.executionCapabilities().scoring)
    }

    @Test
    fun `custom linear factor should keep its sound LP relaxation`() {
        val factor = object : Factor by Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1) {}
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 2)), arrayOf<Factor>(factor))
        val objective = LinearObjective(intCoefficients = longArrayOf(1))

        val relaxation = CpToLpRelaxation(problem, objective).build(RootDomains(problem))

        assertEquals(RelaxationCapability.SOUND, factor.executionCapabilities().relaxation)
        assertEquals(1, relaxation.model.m)
        assertEquals(1L, relaxation.model.rhs[0])
    }
}

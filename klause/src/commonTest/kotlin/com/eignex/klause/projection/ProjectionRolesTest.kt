package com.eignex.klause.projection

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.RelaxationCapability
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.BuiltInScoringProjectionProvider
import com.eignex.klause.localsearch.builtInScoring
import com.eignex.klause.localsearch.scoring
import com.eignex.klause.localsearch.withScoring
import com.eignex.klause.lp.BuiltInRelaxationProjectionProvider
import com.eignex.klause.lp.relaxation
import com.eignex.klause.lp.withRelaxation
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.allBuiltInClauses
import com.eignex.klause.propagation.nativePropagation
import com.eignex.klause.propagation.propagation
import com.eignex.klause.propagation.supportsPropagation
import com.eignex.klause.propagation.withPropagation
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.encoder
import com.eignex.klause.theory.encodingTargets
import com.eignex.klause.theory.withEncoder
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotSame
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class ProjectionRolesTest {
    private val stateRole = ProjectionRoleKey<Any>("test-state-role")

    private class TrackedPreparationState(
        val group: Any = Any(),
        val factorLayout: Any = Any(),
    ) : RolePreparationState {
        override fun inherited(): RolePreparationState = TrackedPreparationState(group, Any())

        override fun inheritedForIdenticalFactors(): RolePreparationState =
            TrackedPreparationState(group, factorLayout)
    }

    private fun singleClauseSource(): Problem =
        Problem(1, 0, emptyArray(), arrayOf<Factor>(Clause(intArrayOf(Lit.make(0, true)))))

    private fun prepareTrackedBase(clause: Clause): Pair<PreparedFactorProjections, TrackedPreparationState> {
        val source = Problem(2, 0, emptyArray(), arrayOf<Factor>(clause))
        val providers = FactorProjectionProviders.Empty.withRole(
            ProjectionRoleBinding(
                key = stateRole,
                provider = Any(),
                isBuiltIn = false,
                select = { it },
                createPreparationState = ::TrackedPreparationState,
            ),
        )
        val base = providers.prepare(source)
        return base to (base.rolePreparationState(stateRole) as TrackedPreparationState)
    }

    @Test
    fun `empty providers should report absent roles and unsupported capabilities`() {
        val empty = FactorProjectionProviders.Empty
        val prepared = empty.prepare(singleClauseSource())

        assertNull(empty.propagation)
        assertNull(empty.scoring)
        assertNull(empty.relaxation)
        assertNull(empty.encoder)
        assertEquals(emptySet(), empty.encodingTargets)
        assertEquals(PropagationCapability.UNSUPPORTED, prepared.capabilities(0).propagation)
        assertEquals(ScoringCapability.UNSUPPORTED, prepared.capabilities(0).scoring)
        assertEquals(RelaxationCapability.NONE, prepared.capabilities(0).relaxation)
        assertFalse(prepared.supportsPropagation)
    }

    @Test
    fun `composing propagation alone should activate propagation without other roles`() {
        val cpOnly = FactorProjectionProviders.Empty.withPropagation(BuiltInPropagationProjectionProvider)

        val prepared = cpOnly.prepare(singleClauseSource())

        assertSame(BuiltInPropagationProjectionProvider, cpOnly.propagation)
        assertNull(cpOnly.scoring)
        assertNull(cpOnly.relaxation)
        assertTrue(prepared.supportsPropagation)
        assertTrue(prepared.nativePropagation)
        assertTrue(prepared.allBuiltInClauses)
        assertEquals(PropagationCapability.SOUND_FILTERING, prepared.capabilities(0).propagation)
        assertEquals(AssignmentCheckCapability.EXACT, prepared.capabilities(0).propagationCheck)
        assertEquals(ScoringCapability.UNSUPPORTED, prepared.capabilities(0).scoring)
    }

    @Test
    fun `composing scoring relaxation and encoder roles should activate each role`() {
        val composed = FactorProjectionProviders.Empty
            .withPropagation(BuiltInPropagationProjectionProvider)
            .withScoring(BuiltInScoringProjectionProvider)
            .withRelaxation(BuiltInRelaxationProjectionProvider)
            .withEncoder(BuiltInEncoderProvider)

        val prepared = composed.prepare(singleClauseSource())

        assertTrue(prepared.builtInScoring)
        assertEquals(ScoringCapability.GRADED, prepared.capabilities(0).scoring)
        assertEquals(RelaxationCapability.SOUND, prepared.capabilities(0).relaxation)
        assertTrue(prepared.encoder(0, EncodingTarget.LINEAR).enforcesSource)
    }

    @Test
    fun `identical factor engine view should inherit role group and factor layout`() {
        val c0 = Clause(intArrayOf(Lit.make(0, true)))
        val (base, baseState) = prepareTrackedBase(c0)

        val engineView = base.forEngineView(Problem(2, 0, emptyArray(), arrayOf<Factor>(c0)))
        val engineState = engineView.rolePreparationState(stateRole) as TrackedPreparationState

        assertSame(baseState.group, engineState.group)
        assertSame(baseState.factorLayout, engineState.factorLayout)
    }

    @Test
    fun `changed factor engine view should inherit role group with fresh factor layout`() {
        val c0 = Clause(intArrayOf(Lit.make(0, true)))
        val c1 = Clause(intArrayOf(Lit.make(1, true)))
        val (base, baseState) = prepareTrackedBase(c0)

        val engineView = base.forEngineView(Problem(2, 0, emptyArray(), arrayOf<Factor>(c1)))
        val engineState = engineView.rolePreparationState(stateRole) as TrackedPreparationState

        assertSame(baseState.group, engineState.group)
        assertNotSame(baseState.factorLayout, engineState.factorLayout)
    }

    @Test
    fun `unremapped projection should inherit role group with fresh factor layout`() {
        val c0 = Clause(intArrayOf(Lit.make(0, true)))
        val (base, baseState) = prepareTrackedBase(c0)

        val projectedView = base.projected(Problem(2, 0, emptyArray(), arrayOf<Factor>(c0)), intArrayOf(0))
        val projectedState = projectedView.rolePreparationState(stateRole) as TrackedPreparationState

        assertSame(baseState.group, projectedState.group)
        assertNotSame(baseState.factorLayout, projectedState.factorLayout)
    }

    @Test
    fun `remapped projection should start fresh role preparation state`() {
        val c0 = Clause(intArrayOf(Lit.make(0, true)))
        val (base, baseState) = prepareTrackedBase(c0)

        val remappedView = base.projected(
            Problem(2, 0, emptyArray(), arrayOf<Factor>(c0)),
            intArrayOf(0),
            VarRemap(intArrayOf(0, 1), intArrayOf()),
        )
        val remappedState = remappedView.rolePreparationState(stateRole) as TrackedPreparationState

        assertNotSame(baseState.group, remappedState.group)
    }

    @Test
    fun `appended selection should start fresh role preparation state`() {
        val c0 = Clause(intArrayOf(Lit.make(0, true)))
        val c1 = Clause(intArrayOf(Lit.make(1, true)))
        val (base, baseState) = prepareTrackedBase(c0)

        val appendedView = base.appended(Problem(2, 0, emptyArray(), arrayOf<Factor>(c0, c1)))
        val appendedState = appendedView.rolePreparationState(stateRole) as TrackedPreparationState

        assertNotSame(baseState.group, appendedState.group)
    }
}

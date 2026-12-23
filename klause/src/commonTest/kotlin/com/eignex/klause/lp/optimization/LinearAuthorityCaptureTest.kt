package com.eignex.klause.lp.optimization

import com.eignex.klause.evidence.SourceBoundImport
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.inequality
import com.eignex.klause.evidence.premise
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.solver.pipeline.LinearAuthorityInvocation
import com.eignex.klause.solver.pipeline.TheoryParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearAuthorityCaptureTest {
    private val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
    private val scope = SourceScope(SourceRevision("capture", "exact-affine"),
        objective = SourceObjective("x", ObjectiveSense.MINIMIZE))
    private val source = SourceProofContext(scope, setOf(x), mapOf(
        "lower" to premise(-1L, x to -2L),
    ), mapOf(x to BigFraction.ONE))

    @Test
    fun `candidate violation should precede insertion and survive owner close`() {
        val capture = LinearAuthorityCapture(2, 10_000L, 1_000_000L, ExecutionControl.Never)
        LinearAuthority(SourceLpBudget(), retainLp = true).use { authority ->
            authority.capture = capture
            authority.advance(source, ExecutionControl.Never, cuts = true, cutMask = emptySet())
            authority.advance(source, ExecutionControl.Never, cuts = true)
        }

        val before = capture.records.first()
        val after = capture.records.last()
        assertEquals(BigFraction.ofLong(2).reciprocal(), before.point?.get(x))
        assertEquals(BigFraction.ONE, after.point?.get(x))
        assertFalse(before.cuts.single().installed)
        assertTrue(before.cuts.single().checked)
        assertEquals(BigFraction.ofLong(2).reciprocal(), before.cuts.single().violation)
        assertTrue(after.cuts.single().installed)
        assertEquals(BigFraction.ZERO, after.cuts.single().violation)
    }

    @Test
    fun `warm capture should keep template generation separate from child verification scope`() {
        val child = source.atScope(scope.copy(condition = SourceCondition(lower = mapOf(x to BigFraction.ONE))))
        val capture = LinearAuthorityCapture(2, 10_000L, 1_000_000L, ExecutionControl.Never)
        LinearAuthority(SourceLpBudget(), retainLp = true).use { authority ->
            authority.capture = capture
            authority.advance(source, ExecutionControl.Never, cuts = true, cutMask = emptySet())
            authority.advance(child, ExecutionControl.Never, cuts = true, cutMask = emptySet())
        }

        val record = capture.records.last()
        assertEquals(scope, record.generationScope)
        assertEquals(child.scope, record.context.scope)
        assertEquals(child.scope, record.numeric.scope)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(child.withLinearAuthority()).verify(assertNotNull(record.bound)))
    }

    @Test
    fun `retracting a cut mask should remove its stronger retained coordinate side`() {
        val capture = LinearAuthorityCapture(2, 10_000L, 1_000_000L, ExecutionControl.Never)
        LinearAuthority(SourceLpBudget(), retainLp = true).use { authority ->
            authority.capture = capture
            authority.advance(source, ExecutionControl.Never, cuts = true)
            authority.advance(source, ExecutionControl.Never, cuts = true, cutMask = emptySet())
        }

        val retracted = capture.records.last()
        assertEquals(BigFraction.ofLong(2).reciprocal(), retracted.point?.get(x))
        assertFalse(retracted.cuts.single().installed)
    }

    @Test
    fun `retracting a Boolean guard should capture the relaxation of the remaining rows`() {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val guarded = SourceProofContext(scope.copy(condition = SourceCondition(bools = mapOf(0 to true))),
            setOf(x, bool), mapOf("lower" to premise(-1L, x to -2L, guards = mapOf(0 to true)),
                "zero" to premise(0L, x to -1L)), source.objective)
        val retracted = guarded.atScope(scope.copy(condition = SourceCondition(bools = mapOf(0 to false))))
        val capture = LinearAuthorityCapture(2, 10_000L, 1_000_000L, ExecutionControl.Never)
        LinearAuthority(SourceLpBudget(), retainLp = true).use { authority ->
            authority.capture = capture
            authority.advance(guarded, ExecutionControl.Never, cuts = false)
            authority.advance(retracted, ExecutionControl.Never, cuts = false)
        }

        assertEquals(listOf(BigFraction.ofLong(2).reciprocal(), BigFraction.ZERO),
            capture.records.map { it.point?.get(x) })
        assertEquals(listOf(guarded.scope, retracted.scope), capture.records.map { it.context.scope })
    }

    @Test
    fun `an undecided Boolean should capture a query without a point or cuts`() {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val open = SourceProofContext(scope, setOf(x, bool), source.premises, source.objective)
        val capture = LinearAuthorityCapture(1, 10_000L, 1_000_000L, ExecutionControl.Never)
        LinearAuthority(SourceLpBudget(), retainLp = true).use { authority ->
            authority.capture = capture
            authority.advance(open, ExecutionControl.Never, cuts = true)
        }

        val record = capture.records.single()
        assertEquals("open-booleans", record.state)
        assertNull(record.point)
        assertTrue(record.cuts.isEmpty())
    }

    @Test
    fun `observer should preserve source operations and numerical accounting`() {
        val baseline = SourceLpBudget()
        val observed = SourceLpBudget()
        val capture = LinearAuthorityCapture(1, 10_000L, 1_000_000L, ExecutionControl.Never)
        val control = LinearAuthority(baseline, retainLp = true).use {
            it.advance(source, ExecutionControl.Never, cuts = true)
        }
        val treatment = LinearAuthority(observed, retainLp = true).use {
            it.capture = capture
            it.advance(source, ExecutionControl.Never, cuts = true)
        }

        assertEquals(control.bound?.claim, treatment.bound?.claim)
        assertEquals(control.split, treatment.split)
        assertEquals(baseline.operations, observed.operations)
        assertEquals(baseline.measuredPreparationWork, observed.measuredPreparationWork)
        assertEquals(baseline.measuredFloatWork, observed.measuredFloatWork)
        assertEquals(baseline.measuredBoundCertificationWork, observed.measuredBoundCertificationWork)
        assertEquals(baseline.measuredConflictCertificationWork, observed.measuredConflictCertificationWork)
    }

    @Test
    fun `observer should preserve exhaustive frontier traversal and sibling proof accounting`() {
        val capture = LinearAuthorityCapture(16, 100_000L, 4_000_000L, ExecutionControl.Never)
        val params = TheoryParams(sourceCuts = false)
        val baseline = LinearAuthorityInvocation(source, params, boundOrdered = true).use {
            it.run { _, _ -> }
        }
        val treatment = LinearAuthorityInvocation(source, params, boundOrdered = true).use {
            it.captureTo(capture)
            it.run { _, _ -> }
        }

        assertEquals(baseline.value, treatment.value)
        assertEquals(baseline.terminal?.claim, treatment.terminal?.claim)
        assertEquals(assertNotNull(baseline.stats.smt.completeSearchStages).filterKeys { !it.endsWith("Nanos") },
            assertNotNull(treatment.stats.smt.completeSearchStages).filterKeys { !it.endsWith("Nanos") })
        assertEquals(baseline.stats.openTheory.openTheoryChecks, treatment.stats.openTheory.openTheoryChecks)
        assertEquals(baseline.stats.smt.sourceLp.operations, treatment.stats.smt.sourceLp.operations)
        assertEquals(baseline.stats.smt.sourceLp.floatWork, treatment.stats.smt.sourceLp.floatWork)
        assertTrue(capture.records.any { it.parentQuery != null })
        assertTrue(capture.records.any { it.refutation != null })
    }

    @Test
    fun `a captured sibling cutoff should keep its original proof scope`() {
        val capture = LinearAuthorityCapture(2, 10_000L, 1_000_000L, ExecutionControl.Never)
        val parent = LinearAuthority(SourceLpBudget(), retainLp = true).use { authority ->
            authority.capture = capture
            assertNotNull(authority.advance(source, ExecutionControl.Never, cuts = false).bound)
        }
        val sibling = parent.copy(scope = scope.copy(condition = scope.condition.bound(x, BigFraction.ONE, false)),
            derivation = SourceBoundImport(parent))

        capture.link(scope, scope, sibling, BigFraction.ONE)

        val record = capture.records.single()
        assertEquals(sibling, record.siblingBound)
        assertEquals(BigFraction.ONE, record.incumbent)
    }

    @Test
    fun `guarded strict records should preserve activation across sibling retraction`() {
        val y = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val guarded = SourceProofContext(scope, setOf(x, y), mapOf(
            "upper" to premise(3L, x to 2L, strict = true, pins = mapOf(y to BigFraction.ONE)),
        ), mapOf(x to BigFraction.MINUS_ONE))
        val enabled = guarded.atScope(scope.copy(condition = SourceCondition(
            lower = mapOf(y to BigFraction.ONE), upper = mapOf(y to BigFraction.ONE))))
        val template = assertNotNull(LinearAuthorityTemplate.prepare(guarded, ExecutionControl.Never, cuts = true))
        val capture = LinearAuthorityCapture(3, 10_000L, 1_000_000L, ExecutionControl.Never)
        for (current in listOf(enabled, guarded, enabled)) {
            val query = assertNotNull(LinearAuthorityQuery.prepare(current, template, ExecutionControl.Never,
                cutMask = emptySet()))
            capture.record(current, query, template, mapOf(x to BigFraction.ONE, y to BigFraction.ONE),
                LinearAuthorityResult())
        }

        assertEquals(listOf(true, false, true), capture.records.map { it.cuts.single().checked })
        assertEquals(listOf(enabled.scope, guarded.scope, enabled.scope), capture.records.map { it.numeric.scope })
        assertTrue(capture.records.first().cited.first().first.strict)
        val cut = capture.records.first().cuts.single()
        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(enabled).verify(SourceEvidence(
            enabled.scope, SourceClaim.Consequence(cut.inequality), cut.derivation)))
        assertEquals(listOf(false, false, false), capture.records.map { it.cuts.single().installed })
    }

    @Test
    fun `a record beyond the allowance should end the recorded prefix`() {
        val single = LinearAuthorityCapture(1, 10_000L, 1_000_000L, ExecutionControl.Never).apply {
            record(source, null, null, null, LinearAuthorityResult())
        }.bytes
        val oversized = SourceProofContext(scope, setOf(x), mapOf(
            "lower".repeat(single.toInt()) to premise(-1L, x to -2L),
        ), source.objective)
        val capture = LinearAuthorityCapture(3, 10_000L, 3 * single, ExecutionControl.Never)

        for (context in listOf(source, oversized, source)) {
            capture.record(context, null, null, null, LinearAuthorityResult())
        }

        assertEquals(listOf(scope), capture.records.map { it.context.scope })
        assertTrue(capture.limited)
    }
}

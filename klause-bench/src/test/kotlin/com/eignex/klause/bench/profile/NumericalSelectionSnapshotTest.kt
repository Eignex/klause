package com.eignex.klause.bench.profile

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceInequality
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourcePremise
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.optimization.LinearPinnedObjective
import com.eignex.klause.lp.optimization.LinearPinnedRefutation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse

class NumericalSelectionSnapshotTest {
    private val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
    private val generation = SourceScope(SourceRevision("selection-import", "exact-affine"),
        objective = SourceObjective("x", ObjectiveSense.MINIMIZE),
        condition = SourceCondition(upper = mapOf(x to BigFraction.ONE)))
    private val row = SourceInequality(mapOf(x to BigFraction.ONE), BigFraction.ofLong(2), strict = true)
    private val premise = SourceDerivation.Premise("row")

    @Test
    fun `imported consequence capture should preserve its scope row and derivation`() {
        val imported = SourceDerivation.Import(SourceEvidence(generation, SourceClaim.Consequence(row), premise))

        val captured = NumericalSelectionSnapshot(ExecutionControl.Never).proof(imported)

        assertEquals("Import", captured.getValue("kind").jsonPrimitive.content)
        assertEquals(NumericalFrontierSnapshot.scope(generation), captured.getValue("scope"))
        assertEquals("Consequence", captured.getValue("claim").jsonPrimitive.content)
        assertEquals("2", captured.getValue("rhs").jsonPrimitive.content)
        assertEquals("true", captured.getValue("strict").jsonPrimitive.content)
        assertEquals("1", captured.getValue("coefficients").jsonArray.single().jsonObject
            .getValue("value").jsonPrimitive.content)
        assertEquals("row", captured.getValue("derivation").jsonObject.getValue("id").jsonPrimitive.content)
    }

    @Test
    fun `imported bound capture should preserve its value and strictness`() {
        val imported = SourceDerivation.Import(SourceEvidence(generation, SourceClaim.Bound(BigFraction.ONE,
            strict = true), premise))

        val captured = NumericalSelectionSnapshot(ExecutionControl.Never).proof(imported)

        assertEquals("Bound", captured.getValue("claim").jsonPrimitive.content)
        assertEquals("1", captured.getValue("value").jsonPrimitive.content)
        assertEquals("true", captured.getValue("strict").jsonPrimitive.content)
        assertEquals(NumericalFrontierSnapshot.scope(generation), captured.getValue("scope"))
    }

    @Test
    fun `imported refutation capture should preserve its claim and derivation`() {
        val imported = SourceDerivation.Import(SourceEvidence(generation, SourceClaim.Refutation, premise))

        val captured = NumericalSelectionSnapshot(ExecutionControl.Never).proof(imported)

        assertEquals("Refutation", captured.getValue("claim").jsonPrimitive.content)
        assertEquals("row", captured.getValue("derivation").jsonObject.getValue("id").jsonPrimitive.content)
        assertFalse("value" in captured)
        assertFalse("coefficients" in captured)
    }

    @Test
    fun `a captured affine refutation should verify under its retained scope`() {
        val receiver = generation.copy(condition = SourceCondition(upper = mapOf(x to BigFraction.ZERO)))
        val lower = SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE), BigFraction.ofLong(-2)))
        val source = SourceProofContext(receiver, setOf(x), mapOf("lower" to lower), mapOf(x to BigFraction.ONE))
        val conflict = SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Assumption(x, upper = true)),
        ))
        val retained = SourceEvidence(generation, SourceClaim.Refutation, LinearPinnedRefutation(conflict))
        val wrapper = Class.forName("com.eignex.klause.evidence.SourceRefutationImport")
            .getDeclaredConstructor(SourceEvidence::class.java).newInstance(retained) as SourceDerivation
        val imported = SourceEvidence(receiver, SourceClaim.Refutation, wrapper)

        val captured = NumericalSelectionSnapshot(ExecutionControl.Never).evidence(source, imported)

        assertEquals("Checked", captured.getValue("freshNativeCheck").jsonPrimitive.content)
    }

    @Test
    fun `imported proof capture should withhold a nested derivation at its depth limit`() {
        val imported = SourceDerivation.Import(SourceEvidence(generation, SourceClaim.Consequence(row), premise))

        val captured = NumericalSelectionSnapshot(ExecutionControl.Never).proof(imported, depth = 63)

        assertEquals("Import", captured.getValue("kind").jsonPrimitive.content)
        assertEquals("Unavailable", captured.getValue("derivation").jsonObject.getValue("kind").jsonPrimitive.content)
    }

    @Test
    fun `cancelled imported proof capture should publish no imported claim`() {
        val imported = SourceDerivation.Import(SourceEvidence(generation, SourceClaim.Consequence(row), premise))

        val captured = NumericalSelectionSnapshot(ExecutionControl { true }).proof(imported)

        assertEquals("Unavailable", captured.getValue("kind").jsonPrimitive.content)
        assertFalse("claim" in captured)
        assertFalse("scope" in captured)
    }

    @Test
    fun `selection inspection should check sibling evidence in its original scope`() {
        val half = BigFraction.ofLong(2).reciprocal()
        val scope = SourceScope(SourceRevision("frontier", "exact"),
            objective = SourceObjective("x", ObjectiveSense.MINIMIZE))
        val lower = SourcePremise(SourceInequality(mapOf(x to BigFraction.ofLong(-2)), BigFraction.MINUS_ONE))
        val current = SourceProofContext(
            scope.copy(condition = SourceCondition(lower = mapOf(x to BigFraction.ONE))),
            setOf(x), mapOf("half" to lower), mapOf(x to BigFraction.ONE))
        val sibling = SourceEvidence(
            scope.copy(condition = SourceCondition(lower = mapOf(x to BigFraction.ZERO))),
            SourceClaim.Bound(half),
            LinearPinnedObjective(SourceDerivation.Combination(listOf(
                SourceDerivation.Combination.Term(half, SourceDerivation.Premise("half"))))))

        val inspected = NumericalSelectionSnapshot(ExecutionControl.Never).evidence(current, sibling)

        assertEquals("Checked", inspected.getValue("freshNativeCheck").jsonPrimitive.content)
        assertEquals("1/2", inspected.getValue("value").jsonPrimitive.content)
    }

    @Test
    fun `selection inspection should distinguish its stop from journal retention limits`() {
        val snapshot = NumericalSelectionSnapshot(ExecutionControl { true })

        val capture = snapshot.capture(snapshot.journal())

        assertEquals("true", capture.getValue("inspectionStopped").jsonPrimitive.content)
        assertEquals("false", capture.getValue("limited").jsonPrimitive.content)
    }
}

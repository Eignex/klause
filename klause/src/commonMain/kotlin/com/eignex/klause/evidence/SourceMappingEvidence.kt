package com.eignex.klause.evidence

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

/** Reduced-source evidence and optional ordered lowering or presolve justifications. */
class SourceMappingEvidence(
    /** Original invocation to which the mapping belongs. */
    val source: SourceScope,
    /** Actual retained reduced-source claims, including their imported derivations. */
    val target: SourceResultEvidence?,
    transformations: List<SourceTransformation?>,
) {
    private val captured = transformations.toList()

    /** Ordered source-to-target stages; a null entry represents missing capture. */
    val transformations: List<SourceTransformation?> get() = captured.toList()

    /** Translate supported citations into original premises and independently check the requested claim. */
    fun verify(
        claim: SourceClaim,
        context: SourceProofContext,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): SourceEvidenceCheck = select(claim, context, cancellation).second

    internal fun project(
        claim: SourceClaim,
        context: SourceProofContext,
        cancellation: ExecutionControl,
    ): SourceEvidence = select(claim, context, cancellation).first

    private fun select(
        claim: SourceClaim,
        context: SourceProofContext,
        cancellation: ExecutionControl,
    ): Pair<SourceEvidence, SourceEvidenceCheck> {
        fun absent(reason: String) = SourceEvidence(source, claim, SourceDerivation.Unavailable(reason)) to
            SourceEvidenceCheck.Unavailable(reason)
        if (context.scope != source) return SourceEvidence(source, claim,
            SourceDerivation.Unavailable("mapping has a foreign original invocation")) to
            SourceEvidenceCheck.Rejected("mapping has a foreign original invocation")
        val payload = target ?: return absent("reduced-source evidence capture unavailable")
        if (payload.derivations.any { it.scope != payload.scope }) {
            return absent("mapped evidence has mixed target scopes")
        }
        val limited = cancellation.latched()
        val translator = MappingProofTranslation(limited)
        val verifier = SourceEvidenceVerifier(context)
        var unavailable = absent("mapping has no captured target claim")
        for (terminal in payload.derivations) {
            if (limited.stoppedAfter()) return absent("mapping evidence verification cancelled")
            if (claim is SourceClaim.Bound) {
                if (terminal.claim !is SourceClaim.Bound && terminal.claim !is SourceClaim.Optimal) continue
            } else if (claim != SourceClaim.Refutation || terminal.claim != SourceClaim.Refutation) continue
            val proof = try {
                translator.project(source, payload.scope, captured, terminal, claim)
            } catch (stop: MappingProofUnavailable) {
                unavailable = absent(stop.reason)
                continue
            }
            val evidence = SourceEvidence(source, claim, proof)
            when (val checked = verifier.verify(evidence, limited)) {
                SourceEvidenceCheck.Checked -> return evidence to checked
                is SourceEvidenceCheck.Rejected -> return evidence to checked
                is SourceEvidenceCheck.Unavailable -> unavailable = absent(checked.reason)
            }
        }
        return unavailable
    }
}

private class MappingProofTranslation(
    private val cancellation: ExecutionControl,
) {
    private sealed interface TranslateFrame {
        data object IntegerRounding : TranslateFrame
        class Combination(
            val terms: List<SourceDerivation.Combination.Term>,
            val scope: SourceScope,
            var index: Int = 0,
            val results: ArrayList<SourceDerivation.Combination.Term> = ArrayList(terms.size),
        ) : TranslateFrame
        class BooleanSplit(
            val id: Int,
            val whenTrue: SourceDerivation,
            val trueScope: SourceScope,
            var translatedFalse: SourceDerivation? = null,
        ) : TranslateFrame
        class IntegerSplit(
            val coordinate: SourceCoordinate,
            val threshold: BigFraction,
            val above: SourceDerivation,
            val aboveScope: SourceScope,
            var translatedBelow: SourceDerivation? = null,
        ) : TranslateFrame
    }

    private fun step(units: Long = 1L) {
        if (cancellation.stoppedAfter(units)) missing("mapping evidence verification cancelled")
    }

    fun project(
        source: SourceScope,
        target: SourceScope,
        transformations: List<SourceTransformation?>,
        terminal: SourceEvidence,
        claim: SourceClaim,
    ): SourceDerivation {
        step()
        val bound = claim is SourceClaim.Bound
        if (claim is SourceClaim.Bound) matchBound(source, target, transformations, terminal.claim, claim)
        var proof = if (terminal.claim is SourceClaim.Optimal) optimumBound(terminal, target)
        else terminal.derivation
        var scope = target
        if (scope == source) return proof
        if (transformations.isEmpty()) missing("mapping has no captured transformation stages")
        for (stage in transformations.asReversed()) {
            step()
            val transformation = stage ?: missing("mapping transformation justification unavailable")
            if (transformation.target != scope) missing("mapping target revision or invocation does not match")
            if (bound && (transformation.objectiveScale <= BigFraction.ZERO ||
                    transformation.source.objective == null || transformation.target.objective == null ||
                    transformation.source.objective.sense != transformation.target.objective.sense)
            ) missing("mapping objective direction or scale is incompatible")
            proof = translate(proof, transformation, scope)
            if (bound && transformation.objectiveScale != BigFraction.ONE) {
                proof = SourceDerivation.Combination(listOf(
                    SourceDerivation.Combination.Term(transformation.objectiveScale, proof),
                ))
            }
            scope = transformation.source
        }
        if (scope != source) missing("mapping original revision or invocation does not match")
        return proof
    }

    private fun matchBound(
        source: SourceScope, target: SourceScope, transformations: List<SourceTransformation?>,
        terminal: SourceClaim, claim: SourceClaim.Bound,
    ) {
        val value = when (terminal) {
            is SourceClaim.Bound -> terminal.value
            is SourceClaim.Optimal -> terminal.value
            else -> missing("mapping has no target bound")
        }
        val strict = (terminal as? SourceClaim.Bound)?.strict ?: false
        if (source == target) {
            if (matchSourceClaims(SourceClaim.Bound(value, strict), claim, cancellation) !=
                SourceEvidenceCheck.Checked
            ) {
                missing("mapped bound does not match the requested original claim")
            }
            return
        }
        var rational = when (value) {
            is SourceValue.Rational -> value.value
            is SourceValue.Algebraic -> value.value.rational
            is SourceValue.Extension -> null
        } ?: missing("mapped non-rational bound adjustment unavailable")
        var scope = target
        for (stage in transformations.asReversed()) {
            step()
            val transformation = stage ?: missing("mapping transformation justification unavailable")
            if (transformation.target != scope) missing("mapping target revision or invocation does not match")
            step(scalarWork(transformation.objectiveScale, rational))
            val scaled = transformation.objectiveScale * rational
            step(scalarWork(scaled, transformation.objectiveOffset))
            rational = scaled + transformation.objectiveOffset
            scope = transformation.source
        }
        if (scope != source || matchSourceClaims(SourceClaim.Bound(rational, strict), claim, cancellation) !=
            SourceEvidenceCheck.Checked
        ) missing("mapped bound does not match the requested original claim")
    }

    private fun optimumBound(evidence: SourceEvidence, scope: SourceScope): SourceDerivation {
        var currentEvidence = evidence
        var currentScope = scope
        while (true) {
            step()
            when (val proof = currentEvidence.derivation) {
                is SourceDerivation.Optimum -> return proof.bound
                is SourceDerivation.Import -> {
                    val imported = proof.evidence
                    if (imported.scope.revision != currentScope.revision ||
                        imported.scope.objective != currentScope.objective ||
                        !currentScope.condition.implies(imported.scope.condition) ||
                        matchSourceClaims(imported.claim, currentEvidence.claim, cancellation) !=
                        SourceEvidenceCheck.Checked
                    ) missing("mapped optimum import has a foreign invocation or claim")
                    currentEvidence = imported
                    currentScope = imported.scope
                }
                else -> missing("mapped optimum has no actual bound derivation")
            }
        }
    }

    // Explicit heap stack avoids JVM/Native call-stack overflow on deep proof trees.
    private fun translate(
        rootProof: SourceDerivation, transformation: SourceTransformation, rootScope: SourceScope,
    ): SourceDerivation = TranslationRun(transformation, rootProof, rootScope).run()

    private inner class TranslationRun(
        private val transformation: SourceTransformation,
        private var currentProof: SourceDerivation,
        private var currentScope: SourceScope,
    ) {
        private val frames = ArrayList<TranslateFrame>()

        fun run(): SourceDerivation {
            while (true) {
                var produced = descend()
                while (produced != null) {
                    if (frames.isEmpty()) return produced
                    produced = ascend(produced)
                }
            }
        }

        private fun descend(): SourceDerivation? {
            step()
            return when (val proof = currentProof) {
                is SourceDerivation.Premise -> transformation.premiseDerivations[proof.id]
                    ?: missing("mapping original premise justification unavailable")
                is SourceDerivation.Assumption -> {
                    val coordinate = proof.coordinate
                    val side = if (proof.upper) "upper" else "lower"
                    transformation.premiseDerivations["assumption/${coordinate.kind}/${coordinate.id}/$side"]
                        ?: missing("mapping invocation justification unavailable")
                }
                is SourceDerivation.Combination -> descendCombination(proof)
                is SourceDerivation.IntegerRounding -> {
                    frames.add(TranslateFrame.IntegerRounding)
                    currentProof = proof.inequality
                    null
                }
                is SourceDerivation.MixedIntegerRounding -> missing(
                    "mapping mixed integer rounding requires an integrality-preserving coordinate justification")
                is SourceDerivation.Import -> descendImport(proof)
                is SourceDerivation.BooleanSplit -> descendBooleanSplit(proof)
                is SourceDerivation.IntegerSplit -> descendIntegerSplit(proof)
                is SourceDerivation.Unavailable -> missing(proof.reason)
                else -> missing("mapping source-specific or non-affine derivation transfer unavailable")
            }
        }

        private fun descendCombination(proof: SourceDerivation.Combination): SourceDerivation? {
            if (proof.terms.isEmpty()) return SourceDerivation.Combination(emptyList())
            step()
            frames.add(TranslateFrame.Combination(proof.terms, currentScope))
            currentProof = proof.terms[0].derivation
            return null
        }

        private fun descendImport(proof: SourceDerivation.Import): SourceDerivation? {
            val imported = proof.evidence
            if (imported.scope.revision != currentScope.revision ||
                imported.scope.objective != currentScope.objective ||
                !currentScope.condition.implies(imported.scope.condition)
            ) missing("mapping import has a foreign revision, objective or stronger invocation")
            currentProof = imported.derivation
            currentScope = imported.scope
            return null
        }

        private fun descendBooleanSplit(proof: SourceDerivation.BooleanSplit): SourceDerivation? {
            val coordinate = SourceCoordinate(SourceCoordinate.Kind.Boolean, proof.id)
            val image = transformation.images[coordinate]
            if (image?.constant != BigFraction.ZERO || image.coefficients != mapOf(coordinate to BigFraction.ONE)) {
                missing("mapping Boolean coverage image unavailable")
            }
            frames.add(TranslateFrame.BooleanSplit(proof.id, proof.whenTrue,
                currentScope.copy(condition = currentScope.condition.pin(proof.id, true))))
            currentProof = proof.whenFalse
            currentScope = currentScope.copy(condition = currentScope.condition.pin(proof.id, false))
            return null
        }

        private fun descendIntegerSplit(proof: SourceDerivation.IntegerSplit): SourceDerivation? {
            val image = transformation.images[proof.coordinate]
            if (image?.constant != BigFraction.ZERO ||
                image.coefficients != mapOf(proof.coordinate to BigFraction.ONE)
            ) missing("mapping integer coverage image unavailable")
            frames.add(TranslateFrame.IntegerSplit(proof.coordinate, proof.threshold, proof.above,
                currentScope.copy(condition = currentScope.condition.bound(
                    proof.coordinate, proof.threshold + BigFraction.ONE, false))))
            currentProof = proof.below
            currentScope = currentScope.copy(condition = currentScope.condition.bound(
                proof.coordinate, proof.threshold, true))
            return null
        }

        private fun ascend(produced: SourceDerivation): SourceDerivation? = when (val frame = frames.last()) {
            TranslateFrame.IntegerRounding -> {
                frames.removeAt(frames.lastIndex)
                SourceDerivation.IntegerRounding(produced)
            }
            is TranslateFrame.Combination -> {
                frame.results.add(SourceDerivation.Combination.Term(frame.terms[frame.index].weight, produced))
                frame.index++
                if (frame.index < frame.terms.size) {
                    step()
                    currentProof = frame.terms[frame.index].derivation
                    currentScope = frame.scope
                    null
                } else {
                    frames.removeAt(frames.lastIndex)
                    SourceDerivation.Combination(frame.results)
                }
            }
            is TranslateFrame.BooleanSplit -> {
                val first = frame.translatedFalse
                if (first == null) {
                    frame.translatedFalse = produced
                    currentProof = frame.whenTrue
                    currentScope = frame.trueScope
                    null
                } else {
                    frames.removeAt(frames.lastIndex)
                    SourceDerivation.BooleanSplit(frame.id, first, produced)
                }
            }
            is TranslateFrame.IntegerSplit -> {
                val first = frame.translatedBelow
                if (first == null) {
                    frame.translatedBelow = produced
                    currentProof = frame.above
                    currentScope = frame.aboveScope
                    null
                } else {
                    frames.removeAt(frames.lastIndex)
                    SourceDerivation.IntegerSplit(frame.coordinate, frame.threshold, first, produced)
                }
            }
        }
    }
}

private class MappingProofUnavailable(val reason: String) : RuntimeException()
private fun missing(reason: String): Nothing = throw MappingProofUnavailable(reason)

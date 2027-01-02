package com.eignex.klause.solver.incumbent

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.SampleCertificate
import com.eignex.klause.solver.incumbent.QuadraticEngineInvocation
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
interface PublishedQuadraticWitness {
    val invocation: QuadraticEngineInvocation
}

@InternalKlauseApi
class ModelIdentity private constructor(private val source: Any, private val objective: Any?) {
    val semantics = (source as? SourceSemanticsOwner)?.semantics

    fun matches(other: ModelIdentity): Boolean = source === other.source && objective === other.objective

    fun sameModel(other: ModelIdentity): Boolean = source === other.source

    fun forObjective(objective: Any?): ModelIdentity = ModelIdentity(source, objective)

    @InternalKlauseApi
    companion object {
        fun of(source: Any, objective: Any? = null): ModelIdentity = ModelIdentity(source, objective)
    }
}

@InternalKlauseApi
enum class EvidenceKind { Witness, Bound, Infeasible, Unbounded }

// Issued only at an adapter whose engine has completed the corresponding source check or proof.
@InternalKlauseApi
class EvidenceCertificate private constructor(
    val model: ModelIdentity,
    val kind: EvidenceKind,
    val completion: CompletedEngineResult? = null,
    val publication: CompletedEnginePublication? = null,
    val quadraticPublication: PublishedQuadraticWitness? = null,
) : SampleCertificate {
    override val semantics: EffectiveSourceSemantics? get() = model.semantics

    @InternalKlauseApi
    companion object {
        fun published(
            model: ModelIdentity, publication: PublishedQuadraticWitness,
        ): EvidenceCertificate {
            require(publication.invocation.matchesModel(model)) { "quadratic witness has another source objective" }
            return EvidenceCertificate(model, EvidenceKind.Witness, quadraticPublication = publication)
        }

        fun published(publication: CompletedEnginePublication): EvidenceCertificate =
            EvidenceCertificate(publication.model,
                if (publication is CompletedEnginePublication.Witness) EvidenceKind.Witness else EvidenceKind.Bound,
                publication = publication)

        fun completed(
            model: ModelIdentity, kind: EvidenceKind, completion: CompletedEngineResult,
        ): EvidenceCertificate? {
            if (!completion.attests(kind)) return null
            if (completion.invocation?.model?.matches(model) == false) return null
            // A caller's score has no source row behind it; the invocation matched above binds the bound to it.
            if ((kind == EvidenceKind.Bound || kind == EvidenceKind.Unbounded) &&
                completion.scope?.objective == null &&
                completion.invocation?.let {
                    it.hasSourceObjective || (kind == EvidenceKind.Bound && it.minimizesCallerScore)
                } != true
            ) {
                return null
            }
            if ((kind == EvidenceKind.Bound || kind == EvidenceKind.Unbounded) &&
                completion.invocation?.let { it.executionObjective == null } == true
            ) return null
            return EvidenceCertificate(model, kind, completion)
        }
    }
}

// EvidenceCertificate is the only SampleCertificate, so the slot always reads back at this type.
@InternalKlauseApi
var Sample.witnessCertificate: EvidenceCertificate?
    get() = certificateSlot as EvidenceCertificate?
    set(value) {
        certificateSlot = value
    }

@InternalKlauseApi
sealed interface ModelEvidence<out A, out V> {
    val model: ModelIdentity
    val certificate: EvidenceCertificate?
    val kind: EvidenceKind

    @InternalKlauseApi
    data class Witness<A, V>(
        override val model: ModelIdentity,
        val candidate: Candidate<A, V>,
        override val certificate: EvidenceCertificate? = null,
    ) : ModelEvidence<A, V> {
        override val kind: EvidenceKind get() = EvidenceKind.Witness
    }

    @InternalKlauseApi
    data class Bound<V>(
        override val model: ModelIdentity,
        val value: V,
        override val certificate: EvidenceCertificate?,
    ) : ModelEvidence<Nothing, V> {
        override val kind: EvidenceKind get() = EvidenceKind.Bound
    }

    @InternalKlauseApi
    data class Infeasible(
        override val model: ModelIdentity,
        override val certificate: EvidenceCertificate?,
    ) : ModelEvidence<Nothing, Nothing> {
        override val kind: EvidenceKind get() = EvidenceKind.Infeasible
    }

    @InternalKlauseApi
    data class IntegerWindow(
        override val model: ModelIdentity,
        val coordinate: Int,
        val lower: Long,
        val upper: Long,
        override val certificate: EvidenceCertificate?,
    ) : ModelEvidence<Nothing, Nothing> {
        override val kind: EvidenceKind get() = EvidenceKind.Bound
    }

    @InternalKlauseApi
    data class Unbounded<A, V>(
        override val model: ModelIdentity,
        val candidate: Candidate<A, V>,
        override val certificate: EvidenceCertificate?,
    ) : ModelEvidence<A, V> {
        override val kind: EvidenceKind get() = EvidenceKind.Unbounded
    }
}

@InternalKlauseApi
class ModelEvidenceVerifier<A, V>(
    private val model: ModelIdentity,
    private val witnessVerifier: CandidateVerifier<A, V>,
) {
    fun verify(
        evidence: ModelEvidence<A, V>, scope: SourceScope? = null, invocation: EngineInvocation? = null,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): Verification<ModelEvidence<A, V>, Unit> {
        if (!model.matches(evidence.model)) {
            return Verification.Rejected("evidence belongs to a different model or objective")
        }
        val certificate = evidence.certificate
        if (certificate != null && (!certificate.model.matches(model) || certificate.kind != evidence.kind)) {
            return Verification.Rejected("certificate belongs to a different model, objective or claim")
        }
        if (certificate?.quadraticPublication != null) {
            return Verification.Indeterminate("quadratic publication requires its original-source witness checker")
        }
        val witnessPublication = certificate?.publication as? CompletedEnginePublication.Witness
        if (evidence.kind != EvidenceKind.Witness || certificate?.publication != null) {
            val completedInvocation = certificate?.completion?.invocation ?: certificate?.publication?.invocation
            if (invocation != null && completedInvocation != null) {
                val matching = if (witnessPublication != null) {
                    invocation.preparedPlan.samePlan(completedInvocation.preparedPlan) &&
                        invocation.model.matches(completedInvocation.model)
                } else invocation.matches(completedInvocation)
                if (!matching) return Verification.Rejected("evidence belongs to a different runtime invocation")
            }
            if ((invocation == null) != (completedInvocation == null)) {
                return Verification.Indeterminate("the proof consumer and completion require a runtime invocation")
            }
            val completionScope = certificate?.completion?.scope ?: certificate?.publication?.invocation?.scope
            if (scope != null && completionScope != null) {
                val matching = if (witnessPublication != null) {
                    scope.revision == completionScope.revision && scope.objective == completionScope.objective
                } else scope == completionScope
                if (!matching) {
                    return Verification.Rejected("evidence belongs to a different original-source invocation")
                }
            }
            if ((scope == null) != (completionScope == null)) {
                return Verification.Indeterminate("the proof consumer and completion require a source invocation")
            }
        }
        if (evidence.kind != EvidenceKind.Witness && certificate == null) {
            return Verification.Indeterminate("the required ${evidence.kind.name.lowercase()} certificate is withheld")
        }
        if (evidence is ModelEvidence.IntegerWindow && certificate?.completion != null) {
            return Verification.Rejected("solver completion does not attest an integer window")
        }
        certificate?.publication?.let { publication ->
            val matches = when (publication) {
                is CompletedEnginePublication.Witness -> evidence is ModelEvidence.Witness &&
                    publication.sample.equals(evidence.candidate.assignment) &&
                    publication.value == evidence.candidate.objective
                is CompletedEnginePublication.ObjectiveBound -> evidence is ModelEvidence.Bound &&
                    publication.value.equals(evidence.value)
                is CompletedEnginePublication.IntegerWindow -> evidence is ModelEvidence.IntegerWindow &&
                    evidence.coordinate == publication.coordinate && evidence.lower == publication.lower &&
                    evidence.upper == publication.upper
            }
            if (!matches) return Verification.Rejected("published claim differs from the actual engine publication")
        }
        if (evidence is ModelEvidence.Bound && certificate?.completion != null) {
            val actual = (certificate.completion as? CompletedEngineResult.Minimize)?.executionBound
                ?: return Verification.Indeterminate("completion has no retained execution bound")
            if (!actual.equals(evidence.value)) {
                return Verification.Rejected("published bound differs from the actual engine completion")
            }
        }
        val candidate = when (evidence) {
            is ModelEvidence.Witness -> evidence.candidate
            is ModelEvidence.Unbounded -> evidence.candidate
            else -> null
        }
        if (candidate != null) {
            val result = certificate?.completion
            val completedPoint = when (result) {
                is CompletedEngineResult.Solve -> (result.result as? SolveResult.Sat)?.assignment
                is CompletedEngineResult.Minimize -> result.result.assignment
                null -> null
            }
            if (completedPoint != null && !completedPoint.equals(candidate.assignment)) {
                return Verification.Rejected("published point differs from the actual engine completion")
            }
            // The producer enforced its own pins; a private invocation may lack some of the consumer's.
            val consumer = invocation
            if (witnessPublication != null && consumer != null && !witnessPublication.invocation.enforces(consumer)) {
                consumer.checkWitness(witnessPublication.sample, cancellation).refusal()?.let { return it }
            }
            witnessVerifier.verify(candidate).refusal()?.let { return it }
        }
        return Verification.Accepted(Candidate(evidence, Unit))
    }
}

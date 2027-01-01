package com.eignex.klause.solver.open

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.EffectiveSourceSemantics

/** The common execution result for a complete open-model request. */
sealed interface OpenTheoryExecution {
    /** Source interpretation captured for this invocation, absent on an unbound execution. */
    val semantics: EffectiveSourceSemantics?

    /** Satisfiability result for a request without an objective. */
    data class Satisfy(
        /** The satisfiability verdict. */
        val result: OpenTheoryResult,
    ) : OpenTheoryExecution {
        override val semantics: EffectiveSourceSemantics? get() = result.semantics
    }

    /** Optimization result for a request with an objective. */
    class Optimize @InternalKlauseApi constructor(
        /** The optimization verdict. */
        val result: OpenTheoryOptimum,
        @InternalKlauseApi
        val evidence: OpenEvidence,
        override val semantics: EffectiveSourceSemantics? = result.semantics,
    ) : OpenTheoryExecution {
        /** An optimization verdict without additional source evidence. */
        constructor(
            result: OpenTheoryOptimum,
            semantics: EffectiveSourceSemantics? = result.semantics,
        ) : this(result, OpenEvidence(), semantics)

        /** Latest accepted source point and exact value, separate from a terminal's private witness. */
        val acceptedIncumbent: SourceIncumbentPublication? get() = evidence.publication

        /** Retain the source evidence only while the verdict and its interpretation are unchanged. */
        fun copy(
            result: OpenTheoryOptimum = this.result,
            semantics: EffectiveSourceSemantics? = this.semantics,
        ): Optimize = if (result === this.result && semantics === this.semantics) {
            Optimize(result, evidence, semantics)
        } else {
            Optimize(result, semantics)
        }

        /** The optimization verdict. */
        operator fun component1(): OpenTheoryOptimum = result

        /** The source interpretation for this execution. */
        operator fun component2(): EffectiveSourceSemantics? = semantics

        override fun equals(other: Any?): Boolean =
            other is Optimize && result == other.result && semantics == other.semantics

        override fun hashCode(): Int = 31 * result.hashCode() + semantics.hashCode()

        override fun toString(): String = "Optimize(result=$result, semantics=$semantics)"
    }
}

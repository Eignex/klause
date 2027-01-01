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
    data class Optimize(
        /** The optimization verdict. */
        val result: OpenTheoryOptimum,
        override val semantics: EffectiveSourceSemantics? = result.semantics,
    ) : OpenTheoryExecution {
        @InternalKlauseApi
        constructor(
            result: OpenTheoryOptimum,
            evidence: OpenEvidence,
            semantics: EffectiveSourceSemantics? = result.semantics,
        ) : this(result, semantics) {
            retainedEvidence = evidence
        }

        private var retainedEvidence = OpenEvidence()

        @InternalKlauseApi
        val evidence: OpenEvidence get() = retainedEvidence

        /** Latest accepted source point and exact value, separate from a terminal's private witness. */
        val acceptedIncumbent: SourceIncumbentPublication? get() = evidence.publication
    }
}

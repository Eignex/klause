package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/**
 * Immutable parsed source whose lowering into a canonical [SourceAttachment] runs during
 * budgeted source preparation rather than during parsing.
 */
interface DeferredSource : SourceSemanticsOwner {
    /** Embedded objective direction declared by the source syntax, when present. */
    val embeddedObjectiveSense: ObjectiveSense? get() = null

    /**
     * Lower this captured source into a canonical [SourceAttachment] under [cancellation]
     * and optional [boundCancellation]. Implementations must leave `this` unchanged and
     * reusable across interrupted or repeated preparations.
     */
    fun prepare(
        settings: ProblemSettings,
        cancellation: ExecutionControl = ExecutionControl.Never,
        boundCancellation: ExecutionControl = cancellation,
    ): DeferredSourceOutcome
}

/** Result of lowering a [DeferredSource] under caller preparation controls. */
sealed interface DeferredSourceOutcome {
    /** Lowering produced an immutable canonical source attachment and optional objective or metadata. */
    class Ready(
        /** Materialized source attachment ready for route selection. */
        val attachment: SourceAttachment,
        /** Source-unit affine objective produced by lowering, when not already embedded in [attachment]. */
        val objective: LinearObjective? = null,
        /** Exact quadratic source objective produced by lowering, when applicable. */
        val quadraticObjective: QuadraticObjectiveSpec? = null,
        /** Source objective direction when [objective] or [quadraticObjective] is supplied. */
        val sense: ObjectiveSense? = null,
        /** Exact original-coordinate objective evaluator for finite witnesses, when distinct from [objective]. */
        val exactObjectiveValue: ((Sample) -> BigFraction)? = null,
        /** Format-specific immutable preparation metadata retained on the resulting invocation. */
        val metadata: Any? = null,
    ) : DeferredSourceOutcome

    /** Lowering established an immediate source-level contradiction without synthetic marker variables. */
    class Refuted(
        /** Effective interpretation captured by the refuted source. */
        val semantics: EffectiveSourceSemantics,
    ) : DeferredSourceOutcome

    /** Lowering stopped without producing a solver model (cancellation, budget, representation or feature decline). */
    class Declined(
        /** Cause of stopping. */
        val reason: TerminationReason,
        /** Optional diagnostic explanation. */
        val detail: String? = null,
    ) : DeferredSourceOutcome
}

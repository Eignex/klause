package com.eignex.klause.solver.result

import com.eignex.klause.portfolio.PortfolioEvent
import com.eignex.klause.solver.search.SearchComponentStop
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchStopCause
import com.eignex.klause.solver.search.VarRef

/**
 * Coarse-grained live search events, reported through the caller-supplied `onEvent` hook on
 * [com.eignex.klause.backtrack.BacktrackParams] and [com.eignex.klause.localsearch.LocalSearchParams].
 *
 * Events fire only at rare points, never per flip or per propagation. Listeners run inline on the search
 * thread: keep them cheap and non-blocking, and don't touch engine state from them.
 */
sealed interface SearchEvent {
    /** A committed ordinary split at a live LP point and the incident-row forecasts it admits. */
    data class OrdinaryIncidentFrame(
        val index: Int,
        val depth: Int,
        val cutoff: Double,
        val point: Double,
        val incumbentFirst: Boolean?,
        val incumbentPrefixMismatches: Int?,
        val firstFloor: Long?,
        val secondFloor: Long?,
        val firstPriced: Double?,
        val secondPriced: Double?,
        val ordinary: SearchDecision,
        val deferred: SearchDecision,
        val rivals: List<IncidentSplitFloor>,
    ) : SearchEvent

    /** Objective floors for the two adjacent boxes of another live fractional variable. */
    data class IncidentSplitFloor(
        val variable: VarRef,
        val split: Long,
        val low: Long?,
        val high: Long?,
        val pricedLow: Double?,
        val pricedHigh: Double?,
    )

    /** The ordinary node-bound result on an actual charged child of an observed split. */
    data class OrdinaryIncidentChild(
        val index: Int,
        val ordinary: Boolean,
        val cutoff: Double,
        val pruned: Boolean,
        val compatible: Boolean,
    ) : SearchEvent

    /** A local improvement and the observed trail frames still present at its leaf. */
    data class OrdinaryIncidentWitness(
        val objective: Double,
        val fromSearchLeaf: Boolean,
        val origin: Origin,
        val workerWork: Long,
        val rivalSidesByFrame: Map<Int, String>,
    ) : SearchEvent {
        enum class Origin { StartingWitness, RootPrimal, RootTree, FiniteLeaf, Other }
    }

    /** Retained component-terminal provenance; it supplies no completeness or retry authority. */
    data class BacktrackComponentStop(
        /** First component-terminal observation, retained across slice rearming. */
        val stop: SearchComponentStop,
        /** Whether a later traversal call consumed the cached terminal. */
        val replayed: Boolean,
    ) : SearchEvent

    /** Native optimization returned incomplete; this observation supplies no exhaustion proof. */
    data class BacktrackIncomplete(
        /** Return path responsible for withholding a complete verdict. */
        val path: Path,
        /** Native stop visible at return, or null when none was recorded. */
        val stopCause: SearchStopCause?,
    ) : SearchEvent {
        /** Native optimization paths that preserve unresolved coverage. */
        enum class Path {
            /** At least one objective leaf remained unresolved. */
            UnresolvedLeaf,

            /** A required component could not decide the residual. */
            Component,
        }
    }

    /** Recipe eligibility and requirements; these descriptions confer no publication authority. */
    data class WorkerAdmission(
        /** Configured recipe or companion identity. */
        val recipe: String,
        /** Whether the automatic gate admitted the recipe. */
        val admitted: Boolean,
        /** Fragment, objective, authority, mapping, retained-state and construction requirements. */
        val requirements: String,
        /** Stable reasons for declining the automatic admission. */
        val declines: List<String>,
        /** Whether composition selected this eligible recipe for materialization. */
        val selected: Boolean = false,
        /** The role a selected recipe fills in its roster, or `rank/` and the role it declares when it filled a
         *  slot by rank; null for other admissions. */
        val role: String? = null,
    ) : SearchEvent

    /** Bounded companion comparisons in exact working-objective units; values confer no source authority. */
    data class CompanionComparison(
        /** Query sequence within this worker, zero for center preparation outside a query. */
        val condition: Long,
        /** External completion, center admission, query opening or checked discovery. */
        val phase: String,
        /** Version captured by the external read, zero for other phases. */
        val seedVersion: Long,
        /** Current pool version at observation, zero when empty. */
        val poolVersion: Long,
        /** Exact canonical pool objective, or null when empty. */
        val poolObjective: String?,
        /** Offered objective before completion; advisory coordinates can be approximate. */
        val rawObjective: String?,
        /** Completed exact objective, or null when completion is unavailable. */
        val completedObjective: String?,
        /** Captured query cutoff, or null when absent. */
        val cutoff: String?,
        /** Source-checked local discovery objective, or null for other phases. */
        val candidateObjective: String?,
        /** Observation-site disposition; a discovery comparison is not pool admission. */
        val disposition: String,
    ) : SearchEvent

    /** An opt-in logical work-schedule event or physical phase/lifecycle observation. */
    data class PortfolioDiagnostic(
        /** Logical schedule event. */
        val event: PortfolioEvent,
    ) : SearchEvent

    /** The backtrack engine completed a restart. [index] counts restarts from 1 within the solve;
     *  [steps] is the decisions spent in the run that just ended. Local-search restarts are not reported. */
    data class Restart(val index: Long, val steps: Long) : SearchEvent

    /** The backtrack engine swept its learned-clause database: [kept] clauses retained, [dropped] forgotten. */
    data class LearnedDbSweep(val kept: Int, val dropped: Int) : SearchEvent

    /** A pooled incumbent accepted as an ALNS seed. */
    data class AlnsPooledSeed(val version: Long, val objective: Double) : SearchEvent

    /** A new best incumbent was committed during optimization, with its [objective]. */
    data class Incumbent(val objective: Double) : SearchEvent
}

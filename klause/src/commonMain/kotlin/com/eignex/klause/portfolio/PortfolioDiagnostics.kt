package com.eignex.klause.portfolio

import com.eignex.klause.solver.result.SharingChannel
import com.eignex.klause.solver.result.TerminationReason

/**
 * Opt-in single-lane scheduling by charged work. [workLimit] bounds the complete schedule;
 * atomic preparation and verification can overspend. [Portfolio.thompson] uses [seed] for scheduler
 * choices independently of worker seeds. [onEvent] streams events without retaining a trace in the solver.
 * An external cancellation is an emergency stop, with no deadline exposed to worker policy.
 */
class PortfolioDiagnostics(
    /** Containing work limit, including reserved charges for zero-work returns. */
    val workLimit: Long,
    /** Scheduler random seed. */
    val seed: Long = 0L,
    /** Inline sink; exceptions terminate the invocation. */
    val onEvent: (PortfolioEvent) -> Unit = {},
) {
    init {
        require(workLimit > 0L) { "diagnostic work limit must be positive" }
    }
}

/** Streamed portfolio events. Work-schedule events and physical lifecycle observations have separate sinks. */
sealed interface PortfolioEvent {
    /** Observed LP feasibility slice with granted work and sharing inputs. */
    data class ProofSlice(
        val ordinal: Int,
        val segment: Long,
        val offeredWork: Long,
        val offeredMillis: Long?,
        val repaidWork: Long?,
        val work: Long,
        val elapsedMillis: Long,
        val checks: Long,
        val accepted: Boolean,
        val workAtStart: Long?,
        val workAtEnd: Long?,
        val drainsAtFirstCheck: Int?,
        val workAtFirstCheck: Long?,
        val firstCheck: String?,
        val drainCount: Int,
        val clauseImports: List<ClauseDrain>,
        val otherImportCount: Int,
        val otherImports: List<SliceImport>,
        val modelProbeAvailable: Boolean,
        val modelCount: Int,
        val locallyAcceptedModels: Int,
        val firstModelWork: Long?,
        val firstModelLocallyAccepted: Boolean?,
        val drainsAtFirstModel: Int?,
        val candidateCount: Int,
        val firstCandidateKind: String?,
        val firstCandidateWork: Long?,
        val drainsAtFirstCandidate: Int?,
        val firstLocallyAcceptedKind: String?,
    ) : PortfolioEvent

    /** One shared-clause drain and the ordered fingerprint of clauses sent to the receiving session. */
    data class ClauseDrain(
        val cursor: Long,
        val inspected: Int,
        val imported: Int,
        val fingerprint: String,
        val importedKeyPrefix: List<String> = emptyList(),
    )

    /** One observed version of a non-clause sharing channel. */
    data class SliceImport(val channel: SharingChannel, val revision: Long, val count: Int)

    /** Physical worker removal; native observations confer no source proof authority. */
    data class WorkerExit(
        /** Stable worker slot. */
        val arm: Int,
        /** Worker recipe. */
        val worker: String,
        /** Removal site: terminal, failure, initialization-cancelled, trial limit, source-fault or invocation close. */
        val cause: String,
        /** Last worker-call disposition before coordinator proof reinterpretation, or not-run. */
        val outcome: String,
        /** Native incomplete-result reason, absent for a pause, definitive return or failed call. */
        val reason: TerminationReason?,
        /** Raw bits of the last external cutoff supplied, null when the worker never read it. */
        val cutoffBits: Long?,
        /** Pool version at that cutoff read, zero for an empty pool and null when never read. */
        val incumbentVersion: Long?,
    ) : PortfolioEvent

    /** First selected improvement segment per worker; observations confer no source authority. */
    data class Continuation(
        /** Stable schedule segment. */
        val segment: Long,
        /** Stable worker slot. */
        val arm: Int,
        /** Worker recipe. */
        val worker: String,
        /** Whether the segment reused an existing handle. */
        val retained: Boolean,
        /** Measured native work executed by the segment. */
        val work: Long,
        /** Time offered after handle opening, null for a one-shot worker. */
        val offeredMillis: Long?,
        /** Offered node-equivalent work, negative for an unbounded whole segment. */
        val offeredWork: Long,
        /** Earlier overspend repaid from this slice, null when the handle cannot report it. */
        val repaidWork: Long?,
        /** Remaining containing deadline at observation, or the largest long when no deadline is exposed. */
        val remainingMillis: Long,
        /** Handle completion flag after the segment, null without a retained-search interface. */
        val done: Boolean?,
        /** Return disposition; a paused observation does not establish why a frontier remains open. */
        val outcome: String,
    ) : PortfolioEvent

    /** Physical lifecycle observation; separate from deterministic finite work traces. */
    data class Lifecycle(
        /** Stable slot. */
        val arm: Int,
        /** Worker recipe. */
        val worker: String,
        /** Actual observation site. */
        val kind: PortfolioLifecycleKind,
        /** Nanoseconds from containing invocation construction. */
        val nanos: Long,
        /** Pool incumbent version, zero if absent or unknown. */
        val version: Long,
    ) : PortfolioEvent

    /** Inclusive settled progress; emitted only by the optional physical progress observer. */
    data class Progressed(
        /** Segment accounting and ordinary reward. */
        val progress: PortfolioProgress,
    ) : PortfolioEvent

    /** A fresh invocation and its scheduler seed and containing work allowance. */
    data class Started(
        /** Scheduler seed. */
        val seed: Long,
        /** Containing charged-work limit. */
        val workLimit: Long,
    ) : PortfolioEvent

    /** One selected worker, its stable slot and offered work. */
    data class Selected(
        /** Zero-based segment index. */
        val segment: Long,
        /** Stable worker slot. */
        val arm: Int,
        /** Worker recipe label. */
        val worker: String,
        /** Offered node-equivalent work. */
        val allowance: Long,
    ) : PortfolioEvent

    /** A pool synchronization, including empty drains; [cursor] includes the pool generation when present. */
    data class Imported(
        /** Consuming worker slot. */
        val arm: Int,
        /** Shared channel read. */
        val channel: SharingChannel,
        /** Pool cursor, accepted version or supplied floor bits, according to the channel. */
        val cursor: Long,
        /** Entries or changed scalar views observed; zero for an empty pool drain. */
        val count: Int,
    ) : PortfolioEvent

    /** One actual bandit update, including credit settled while another worker ran. */
    data class Rewarded(
        /** Credited worker slot. */
        val arm: Int,
        /** Reward passed to the policy. */
        val reward: Double,
        /** Observation weight passed to the policy. */
        val weight: Double,
    ) : PortfolioEvent

    /** Completed segment charge, including initialization, with an explicit zero-work fallback charge. */
    data class Charged(
        /** Settled segment index. */
        val segment: Long,
        /** Producing worker slot. */
        val arm: Int,
        /** Measured native work in node equivalents. */
        val work: Long,
        /** Coordinator verification requests charged at one unit each. */
        val checks: Long,
        /** Total containing charge, including any zero-work reservation and checks. */
        val charge: Long,
        /** Whether the segment threw an ordinary failure. */
        val failed: Boolean,
    ) : PortfolioEvent

    /** A worker leaves the live schedule. */
    data class Retired(
        /** Retired worker slot. */
        val arm: Int,
    ) : PortfolioEvent

    /** A retained worker discards its handle before another scheduled opening. */
    data class Reseeded(
        /** Reseeded worker slot. */
        val arm: Int,
    ) : PortfolioEvent

    /** Invocation termination: completed, work-limit, external-stop, retired or failure. */
    data class Finished(
        /** Logical termination cause. */
        val reason: String,
        /** Total charged node equivalents. */
        val chargedWork: Long,
    ) : PortfolioEvent
}

package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
enum class WorkerFragment { FINITE, AFFINE_MIXED }

@InternalKlauseApi
enum class WorkerObjectiveView { CANONICAL, CANONICAL_WITH_GUIDANCE }

@InternalKlauseApi
enum class WorkerProofAuthority { CHECKED_TERMINALS, CONDITIONED_TERMINALS, WITNESS_ONLY }

@InternalKlauseApi
enum class WorkerSourceMapping { WORKING_COORDINATES, CHECKED_RECONSTRUCTION }

@InternalKlauseApi
data class WorkerConstructionCost(
    val columns: Long,
    val factors: Int,
    val lpWorkLimit: Long? = null,
    val allocationLimit: Long? = null,
    val activeMillis: Long? = null,
    val sliceMillis: Long? = null,
    val sliceWork: Long? = null,
)

@InternalKlauseApi
data class WorkerRequirements(
    val fragment: WorkerFragment,
    val objective: WorkerObjectiveView,
    val authority: WorkerProofAuthority,
    val construction: WorkerConstructionCost,
    val needs: Set<ArmNeed> = emptySet(),
    val sourceMapping: WorkerSourceMapping = WorkerSourceMapping.WORKING_COORDINATES,
)

@InternalKlauseApi
data class WorkerEligibility(val requirements: WorkerRequirements, val declines: List<String>) {
    val admitted: Boolean get() = declines.isEmpty()
}

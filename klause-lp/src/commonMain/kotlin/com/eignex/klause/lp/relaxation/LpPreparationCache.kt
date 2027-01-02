@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.RelaxationProjectionRole
import com.eignex.klause.lp.builtInRelaxation
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.RolePreparationState
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

// Compatible views share a namespace token and template publication slots; rowScope also binds the ordered
// factor identities.
@InternalKlauseApi
class LpPreparationCache private constructor(
    private val namespace: LpPreparationNamespace,
    private val rowScope: Any,
    private val sourceSlot: AtomicReference<LpPreparationState?>,
    private val finiteSlot: AtomicReference<LpPreparationState?>,
) : RolePreparationState {
    constructor() : this(
        LpPreparationNamespace(),
        Any(),
        AtomicReference<LpPreparationState?>(null),
        AtomicReference<LpPreparationState?>(null),
    )

    // A fresh row layout token makes the next preparation validate the view's own factor identities.
    override fun inherited(): LpPreparationCache = LpPreparationCache(namespace, Any(), sourceSlot, finiteSlot)

    // Sharing the row layout token lets template rebinding skip its identity scan, so only a caller that
    // checked the view's ordered factors are identical may use it.
    override fun inheritedForIdenticalFactors(): LpPreparationCache =
        LpPreparationCache(namespace, rowScope, sourceSlot, finiteSlot)

    private fun slot(problem: Problem): AtomicReference<LpPreparationState?> =
        if (problem.isBakedFiniteProjection) finiteSlot else sourceSlot

    fun prepare(
        selection: PreparedFactorProjections,
        objective: LinearObjective?,
        token: ExecutionControl,
        reuseIndexes: Boolean,
        reuseMetadata: Boolean,
        earned: Boolean,
        compileBoundRows: Boolean,
        onWork: (Long) -> Unit,
    ): LpPreparationTemplates? {
        val problem = selection.problem
        if (problem.numRealVars != 0 || !selection.builtInRelaxation) return null
        val cache = slot(problem)
        val previous = cache.load()
        val old = (previous as? LpPreparationTemplates)?.takeIf { it.sharesScope(namespace, problem) }
        val demand = (previous as? LpPreparationAdmission)?.takeIf { it.matches(namespace, problem) }
        var work = 0L
        val next: LpPreparationState? = try {
            if (earned) {
                token.charge(1L)
                work++
            }
            if (token() || (earned && old == null && (demand == null || demand.paidUnits < demand.requiredUnits))) {
                null
            } else {
                val prepared = LpPreparationTemplates.prepare(selection, namespace, rowScope, objective,
                    old, token, { work += it }, reuseIndexes, reuseMetadata,
                    if (earned && old == null) checkNotNull(demand).paidUnits else null, compileBoundRows)
                if (prepared == null && earned && demand != null && !token()) {
                    token.charge(LpPreparationAdmission.STORAGE_UNITS)
                    work += LpPreparationAdmission.STORAGE_UNITS
                    if (token()) null else demand.afterFailure(namespace, problem)
                } else prepared
            }
        } finally {
            onWork(work)
        }
        if (token() || next == null) return null
        cache.compareAndSet(previous, next)
        return next as? LpPreparationTemplates
    }

    fun recordConstruction(
        selection: PreparedFactorProjections,
        completedUnits: Long,
        token: ExecutionControl,
        onWork: (Long) -> Unit,
    ): Boolean {
        val problem = selection.problem
        if (completedUnits <= 0L || problem.numRealVars != 0 || !selection.builtInRelaxation || token()) return false
        val cache = slot(problem)
        val previous = cache.load()
        if ((previous as? LpPreparationTemplates)?.sharesScope(namespace, problem) == true) return false
        val old = (previous as? LpPreparationAdmission)?.takeIf { it.matches(namespace, problem) }
        if (previous !== namespace && old == null) {
            try {
                token.charge(1L)
            } finally {
                onWork(1L)
            }
            return !token() && cache.compareAndSet(previous, namespace)
        }
        val paid = old?.paidUnits ?: 0L
        val nextPaid = paid + minOf(completedUnits, Long.MAX_VALUE - paid)
        val next = try {
            when {
                token.stoppedAfter(LpPreparationAdmission.STORAGE_UNITS) -> null
                old == null -> LpPreparationAdmission(namespace, problem, nextPaid)
                else -> LpPreparationAdmission(namespace, problem, nextPaid, old.requiredUnits)
            }
        } finally {
            onWork(LpPreparationAdmission.STORAGE_UNITS)
        }
        return !token() && next != null && cache.compareAndSet(previous, next)
    }
}

private fun PreparedFactorProjections.lpPreparationCache(): LpPreparationCache? =
    rolePreparationState(RelaxationProjectionRole) as? LpPreparationCache

@InternalKlauseApi
fun PreparedFactorProjections.prepareLpTemplates(
    objective: LinearObjective?,
    token: ExecutionControl,
    reuseIndexes: Boolean = true,
    reuseMetadata: Boolean = false,
    earned: Boolean = false,
    compileBoundRows: Boolean = false,
    onWork: (Long) -> Unit = {},
): LpPreparationTemplates? = lpPreparationCache()?.prepare(
    this, objective, token, reuseIndexes, reuseMetadata, earned, compileBoundRows, onWork,
)

// Funds later earned preparation with completed construction work.
@InternalKlauseApi
fun PreparedFactorProjections.recordLpConstruction(
    completedUnits: Long,
    token: ExecutionControl,
    onWork: (Long) -> Unit,
): Boolean = lpPreparationCache()?.recordConstruction(this, completedUnits, token, onWork) == true

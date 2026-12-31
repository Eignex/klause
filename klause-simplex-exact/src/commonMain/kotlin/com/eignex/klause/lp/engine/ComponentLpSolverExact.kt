package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.toSortedIntArray

private class ComponentCheckedBound(val policy: LpCertificationPolicy, val bound: CertifiedLpBound)

private class ComponentLpExactState(partsCount: Int, tuning: LpEngineTuning) : ComponentLpExactAttachment {
    var checkedBounds = arrayOfNulls<ComponentCheckedBound>(partsCount)
    var deductions = ComponentLpDeductionCache(partsCount, tuning)

    override fun invalidatePart(index: Int) {
        checkedBounds[index] = null
        deductions.invalidate(index)
    }

    override fun remap(origins: IntArray) {
        val nextChecked = Array(origins.size) { index ->
            origins[index].takeIf { it >= 0 }?.let { checkedBounds[it] }
        }
        val nextDeductions = deductions.remapped(origins)
        checkedBounds = nextChecked
        deductions = nextDeductions
    }

    override fun clear() {
        checkedBounds.fill(null)
        deductions.clear()
    }
}

private fun ComponentLpSolver.exactState(): ComponentLpExactState {
    val existing = exactAttachment as? ComponentLpExactState
    if (existing != null) return existing
    return ComponentLpExactState(parts.size, tuning).also { exactAttachment = it }
}

@InternalKlauseApi
fun ComponentLpSolverCapability.nodeDeductions(
    duals: DoubleArray,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    cancellation: ExecutionControl = ExecutionControl.Never,
    withAlternatives: Boolean = false,
    sharedMeter: MixedCertificateMeter? = null,
): ComponentLpDeductions? {
    val owner = componentOwner ?: return null
    if (!owner.hasCurrentAuthority() || owner.recessionDirection != null) return null
    val results = owner.blockResults ?: return null
    if (results.any { it?.optimal != true }) return null
    return owner.exactState().deductions.certify(
        owner.model, owner.parts, owner.isolated, results, duals, observer, policy,
        cancellation, withAlternatives, sharedMeter,
    )
}

@InternalKlauseApi
fun ComponentLpSolverCapability.exactBound(
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
): CertifiedLpBound? {
    val owner = componentOwner ?: return null
    val exact = owner.exactState()
    val results = owner.boundResults(exact, policy) ?: return null
    val model = owner.model
    val parts = owner.parts
    var value = model.exactConstant()
    val citedRows = IntHashSet()
    val citedSides = ArrayList<LpExactCitedSide>()
    for (index in parts.indices) {
        val part = parts[index]
        val bound = owner.checkedChildBound(exact, index, results[index], observer, policy) ?: return null
        value += bound.value - part.model.exactConstant()
        model.exactState?.let { state ->
            val support = bound.support ?: return null
            for ((row, _) in support.rows) citedRows.add(part.rows[row])
            for (side in support.sides) {
                citedSides += state.cite(part.parentColumn(side.column, model.n), side.upper, side.side)
            }
        }
    }
    for (column in owner.isolated) {
        val cost = model.exactCost(column)
        if (!cost.isZero) {
            val upper = cost.signum() < 0
            val side = if (upper) model.exactBounds(column).upper else model.exactBounds(column).lower
            if (side == null) return null
            value += cost * side.number.value
            model.exactState?.let { state ->
                citedSides += LpExactCitedSide(column, upper, side, state.activeSide(column, upper)?.witness)
            }
        }
    }
    return CertifiedLpBound(
        model.sourceObjective(value),
        support = model.exactState?.let { state ->
            LpExactSupport(state, citedRows.toSortedIntArray().map { it to state.model.row(it) }, citedSides)
        },
    )
}

@InternalKlauseApi
fun ComponentLpSolverCapability.exactWitness(
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    cancellation: ExecutionControl = ExecutionControl.Never,
): ExactLpWitness? {
    val owner = componentOwner ?: return null
    if (!owner.hasCurrentAuthority() || owner.recessionDirection != null || cancellation()) return null
    val results = owner.blockResults ?: return null
    if (results.any { it == null }) return null
    val model = owner.model
    val parts = owner.parts
    val solvers = owner.solvers
    val point = MutableList(model.n) { model.exactShift(it) }
    for (index in parts.indices) {
        val part = parts[index]
        if (cancellation()) return null
        val result = results[index] ?: return null
        val exact = verifyExactBasis(
            part.model,
            result.basis,
            cache = solvers[index].exactBasisCache ?: ExactBasisCache(),
            cancellation = cancellation,
            observer = observer,
        )
        if (exact.singularRank != null) solvers[index].rejectSingularBasis(part.model, result.basis)
        val witness = policy.acceptNullable(
            LpCertifier.EXACT_BASIS,
            exact.witness,
        ) ?: policy.acceptNullable(
            LpCertifier.EXACT_POINT,
            exactPointWitness(part.model, result.primal, observer, tuning = owner.tuning),
        ) ?: return null
        for (column in part.cols.indices) point[part.cols[column]] = witness.primal[column]
    }
    for (column in owner.isolated) {
        point[column] += owner.isolatedValue(column) ?: return null
    }
    return checkedLpWitness(model, point)
}

private fun ComponentLpSolver.boundResults(
    exact: ComponentLpExactState,
    policy: LpCertificationPolicy,
): List<FloatLpResult?>? {
    if (!hasCurrentAuthority()) return null
    val results = blockResults ?: return null
    if (results.any { it == null }) {
        if (model.exactState == null) return null
        if (lastTermination != LpFloatTermination.WORK && lastTermination != LpFloatTermination.PIVOTS) return null
        if (results.all { it == null } && exact.checkedBounds.none { it?.policy === policy }) return null
    }
    return results
}

private fun ComponentLpSolver.checkedChildBound(
    exact: ComponentLpExactState,
    index: Int,
    result: FloatLpResult?,
    observer: LpCertificationObserver?,
    policy: LpCertificationPolicy,
): CertifiedLpBound? {
    exact.checkedBounds[index]?.takeIf { it.policy === policy }?.let { return it.bound }
    val part = parts[index]
    if (result == null) {
        return certifyLpBound(part.model, DoubleArray(part.model.m), observer, policy, tuning = tuning)
    }
    return certifyLpBound(part.model, result.duals, observer, policy, tuning = tuning)?.also {
        if (part.model.exactState != null) exact.checkedBounds[index] = ComponentCheckedBound(policy, it)
    }
}

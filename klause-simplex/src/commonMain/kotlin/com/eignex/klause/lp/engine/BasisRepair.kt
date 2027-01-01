package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisRepairStop
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.simplex.basis.BasisRepair as SolverBasisRepair

@InternalKlauseApi
data class BasisBoundState(val hasLower: Boolean, val hasUpper: Boolean, val fixed: Boolean) {
    init {
        require(!fixed || (hasLower && hasUpper))
    }
}

@InternalKlauseApi
class EngineBasisState(
    headings: IntArray,
    statuses: Array<VarStatus>,
    ownerColumns: IntArray = headings,
    ownerUnitRows: IntArray = IntArray(headings.size) { -1 },
) {
    private val storedHeadings: IntArray = headings.copyOf()
    private val storedStatuses: Array<VarStatus> = statuses.copyOf()
    private val storedOwnerColumns: IntArray = ownerColumns.copyOf()
    private val storedOwnerUnitRows: IntArray = ownerUnitRows.copyOf()
    val headings: IntArray get() = storedHeadings.copyOf()
    val statuses: Array<VarStatus> get() = storedStatuses.copyOf()
    val ownerColumns: IntArray get() = storedOwnerColumns.copyOf()
    val ownerUnitRows: IntArray get() = storedOwnerUnitRows.copyOf()
}

@InternalKlauseApi
enum class BasisRepairDecline {
    CANCELLED,
    UNSUPPORTED,
    NUMERICAL_FAILURE,
    INVALID_REPAIR,
    RESOURCE_DECLINED,
    LOGICAL_FALLBACK_FAILED,
}

@InternalKlauseApi
sealed interface BasisRecoveryResult {
    @InternalKlauseApi
    class Recovered(val state: EngineBasisState, val repaired: Boolean) : BasisRecoveryResult

    @InternalKlauseApi
    class Failed(val decline: BasisRepairDecline) : BasisRecoveryResult
}

@InternalKlauseApi
class EngineBasisRepairer {
    fun recover(
        solver: BasisSolver,
        requested: IntArray,
        structuralColumns: Int,
        bounds: Array<BasisBoundState>,
        statuses: Array<VarStatus>,
        cancellation: ExecutionControl = ExecutionControl.Never,
        control: BasisRepairControl = BasisRepairControl(cancellation),
    ): BasisRecoveryResult {
        if (cancellation()) return BasisRecoveryResult.Failed(BasisRepairDecline.CANCELLED)
        if (!control.check()) return stopped(control)
        val repaired = try {
            control.measure(solver) { solver.refactorizeRepairing(requested, control) }
        } catch (failure: ArithmeticException) {
            if (control.callbackFailure === failure) throw failure
            return fallback(solver, structuralColumns, bounds, statuses, control)
        }
        if (!control.check()) return stopped(control)
        if (repaired == null) return fallback(solver, structuralColumns, bounds, statuses, control)
        val candidate = decodeBasisRepair(repaired, structuralColumns, bounds, statuses)
            ?: return fallback(solver, structuralColumns, bounds, statuses, control)
        return BasisRecoveryResult.Recovered(candidate, repaired = true)
    }

    private fun fallback(
        solver: BasisSolver,
        structuralColumns: Int,
        bounds: Array<BasisBoundState>,
        statuses: Array<VarStatus>,
        control: BasisRepairControl,
    ): BasisRecoveryResult {
        if (!control.check()) return stopped(control)
        val logicals = IntArray(bounds.size - structuralColumns) { structuralColumns + it }
        val state = normalizeBasisState(logicals, bounds, statuses)
            ?: return BasisRecoveryResult.Failed(BasisRepairDecline.LOGICAL_FALLBACK_FAILED)
        control.charge(logicals.size.toLong())
        if (!control.check()) return stopped(control)
        val factorized = try {
            control.measure(solver) { solver.refactorize(logicals) }
        } catch (failure: ArithmeticException) {
            if (control.callbackFailure === failure) throw failure
            false
        }
        val admitted = control.check()
        if (!factorized || !admitted) {
            return BasisRecoveryResult.Failed(
                if (!admitted) stopDecline(control) else BasisRepairDecline.LOGICAL_FALLBACK_FAILED,
            )
        }
        return BasisRecoveryResult.Recovered(state, repaired = false)
    }

    private fun stopDecline(control: BasisRepairControl): BasisRepairDecline =
        if (control.stop == BasisRepairStop.CANCELLED) {
            BasisRepairDecline.CANCELLED
        } else {
            BasisRepairDecline.RESOURCE_DECLINED
        }

    private fun stopped(control: BasisRepairControl): BasisRecoveryResult.Failed =
        BasisRecoveryResult.Failed(stopDecline(control))
}

@InternalKlauseApi
fun decodeBasisRepair(
    repair: SolverBasisRepair,
    structuralColumns: Int,
    bounds: Array<BasisBoundState>,
    statuses: Array<VarStatus>,
): EngineBasisState? {
    val rows = repair.columns.size
    if (structuralColumns < 0 || bounds.size != structuralColumns + rows || statuses.size != bounds.size) return null
    val headings = IntArray(rows) { ownerHeading(repair.columns[it], repair.unitRows[it], bounds.size, rows) }
    return normalizeBasisState(headings, bounds, statuses, repair.columns, repair.unitRows)
}

private fun ownerHeading(column: Int, unitRow: Int, columns: Int, rows: Int): Int = when {
    column in 0 until columns && unitRow == -1 -> column
    column == -1 && unitRow in 0 until rows -> columns - rows + unitRow
    else -> -1
}

@InternalKlauseApi
fun normalizeBasisState(
    headings: IntArray,
    bounds: Array<BasisBoundState>,
    statuses: Array<VarStatus>,
    ownerColumns: IntArray = headings,
    ownerUnitRows: IntArray = IntArray(headings.size) { -1 },
): EngineBasisState? {
    val rows = headings.size
    if (statuses.size != bounds.size || ownerColumns.size != rows || ownerUnitRows.size != rows) return null
    val basic = basicColumnMask(headings, bounds.size) ?: return null
    for (slot in headings.indices) {
        if (ownerHeading(ownerColumns[slot], ownerUnitRows[slot], bounds.size, rows) != headings[slot]) return null
    }
    val normalized = Array(bounds.size) { column ->
        if (basic[column]) VarStatus.BASIC else normalizeNonbasicStatus(statuses[column], bounds[column])
    }
    return EngineBasisState(headings, normalized, ownerColumns, ownerUnitRows)
}

private fun normalizeNonbasicStatus(status: VarStatus, bounds: BasisBoundState): VarStatus = when {
    status != VarStatus.BASIC && status.fits(bounds.hasLower, bounds.hasUpper) { bounds.fixed } -> status
    bounds.fixed -> VarStatus.FIXED
    bounds.hasLower -> VarStatus.AT_LOWER
    bounds.hasUpper -> VarStatus.AT_UPPER
    else -> VarStatus.FREE
}

internal fun LpModel.basisBoundStates(numericalMode: Boolean = false): Array<BasisBoundState> =
    Array(numVars) { column ->
        val exact = if (numericalMode) null else exactState?.model?.column(column)?.bounds
        BasisBoundState(
            exact?.lower != null || hasFiniteLower(column),
            exact?.upper != null || hasFiniteUpper(column),
            exact?.fixed ?: fixed(column),
        )
    }

package com.eignex.klause.lp.engine

internal class SimplexDualBoundPresence {
    class Sides(size: Int) {
        val lower = BooleanArray(size)
        val upper = BooleanArray(size)
        val fixed = BooleanArray(size)
    }

    private var real: Sides? = null
    private var current = false

    fun adoptionWork(previous: LpModel, next: LpModel): Long {
        if (!current || previous === next) return 0L
        return next.exactState?.projectedScalarChanges(previous, next)?.bounds?.size?.toLong() ?: 0L
    }

    fun adopt(previous: LpModel, next: LpModel) {
        if (!current || previous === next) return
        val changes = next.exactState?.projectedScalarChanges(previous, next)
        if (changes == null) {
            current = false
            return
        }
        val sides = checkNotNull(real)
        for (column in changes.bounds) setReal(sides, next, column)
    }

    fun capture(model: LpModel, artificial: SimplexArtificialBounds): Sides {
        // The dual phase rewrites its boxed snapshot when the real sides become authoritative.
        if (artificial.active) {
            val sides = Sides(model.numVars)
            val cached = real.takeIf { current }
            for (column in sides.lower.indices) {
                sides.lower[column] = artificial.finiteLowerAt(model, column)
                sides.upper[column] = artificial.finiteUpperAt(model, column)
                sides.fixed[column] = cached?.fixed?.get(column) ?: model.fixed(column)
            }
            return sides
        }
        val sides = real ?: Sides(model.numVars).also { real = it }
        if (!current) {
            for (column in sides.lower.indices) setReal(sides, model, column)
            current = true
        }
        return sides
    }

    private fun setReal(sides: Sides, model: LpModel, column: Int) {
        val bounds = checkNotNull(model.exactState).model.column(column).bounds
        sides.lower[column] = bounds.lower != null
        sides.upper[column] = bounds.upper != null
        sides.fixed[column] = bounds.fixed
    }
}

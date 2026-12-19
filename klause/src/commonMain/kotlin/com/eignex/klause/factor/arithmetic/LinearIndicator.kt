package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.GuardedLinearRow
import com.eignex.klause.ir.GuardedLinearRows
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey

/** An exact linear source row enforced when an integer indicator equals its declared zero/one trigger. */
class LinearIndicator(
    /** Integer source coordinate controlling the implication. */
    val indicator: Int,
    /** Whether one, rather than zero, enables [row]. */
    val whenOne: Boolean,
    /** Exact enabled source comparison. */
    val row: Linear,
) : Factor, GuardedLinearRow {
    override val guardedRow: LinearRow get() = row
    internal val indicatedForm = IndicatedLinearForm(indicator, whenOne, LinearForm.Conjunction(listOf(row)))

    init {
        require(indicator >= 0)
        require(row.isUnconditional && !row.hasRealStorage && row.isSingleComparison) {
            "indicator row must be an unconditional exact single comparison"
        }
        require(!row.strict) { "indicator row must be non-strict" }
    }

    override val variables: MixedVars = MixedVars(
        boundInts = (row.intVars.toList() + indicator).distinct().toIntArray(),
        reals = row.variables.reals,
    )

    override fun remap(mapping: VarRemap): Factor = LinearIndicator(mapping.int(indicator), whenOne, row.remap(mapping))

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.LINEAR_INDICATOR) { emitKey(it, null) }

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.LINEAR_INDICATOR, mapping) { emitKey(it, mapping) }

    private fun emitKey(sink: KeySink, mapping: VarRemap?) {
        sink.intVar(indicator)
        sink.bool(whenOne)
        row.emitKey(sink, mapping)
    }
}

internal class LinearIntervalIndicator(val indicator: Int, val whenOne: Boolean, val row: Linear) :
    Factor, GuardedLinearRows {
    private val form: LinearForm.Conjunction = requireNotNull(row.linearForm) { "indicator row must be unconditional" }
    val indicatedForm = IndicatedLinearForm(indicator, whenOne, form)
    val guardedRows: List<LinearRow> get() = form.rows
    override val guardedToleranceRows: List<LinearRow> get() = form.rowsForTolerance()

    init {
        require(indicator >= 0)
        require(row.isUnconditional && !row.hasRealStorage) { "indicator interval row must be unconditional exact" }
        require(row.bigIntervalOrNull != null) { "indicator interval row must be an interval" }
    }

    override val variables = MixedVars(
        boundInts = (row.intVars.toList() + indicator).distinct().toIntArray(),
        reals = row.variables.reals,
    )

    override fun remap(mapping: VarRemap): Factor =
        LinearIntervalIndicator(mapping.int(indicator), whenOne, row.remap(mapping))

    override fun structuralKey(): StructuralKey =
        materializeKey(FactorKind.LINEAR_INTERVAL_INDICATOR) { emitKey(it, null) }

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.LINEAR_INTERVAL_INDICATOR, mapping) { emitKey(it, mapping) }

    private fun emitKey(sink: KeySink, mapping: VarRemap?) {
        sink.intVar(indicator)
        sink.bool(whenOne)
        row.emitKey(sink, mapping)
    }
}

internal class IndicatedLinearForm(val indicator: Int, whenOne: Boolean, val form: LinearForm.Conjunction) {
    val trigger: Long = if (whenOne) 1L else 0L
}

internal val Factor.indicatedLinearForm: IndicatedLinearForm?
    get() = when (this) {
        is LinearIndicator -> indicatedForm
        is LinearIntervalIndicator -> indicatedForm
        else -> null
    }

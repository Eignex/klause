package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import kotlin.jvm.JvmSynthetic

/**
 * An immutable boolean definition `out ↔ ⋀ lits` (or `⋁` when [isAnd] is false).
 *
 * Lowering produces these definitions for auxiliaries such as Tseitin product indicators. Engines
 * may use them to avoid searching values that are determined by their inputs.
 */
class BoolFoldDefinition private constructor(
    /** The defined boolean variable id. */
    val out: Int,
    /** `true` for conjunction, `false` for disjunction. */
    val isAnd: Boolean,
    @InternalKlauseApi
    val literalValues: IntArray,
) {
    /** Capture the [Lit]-encoded members of a conjunction or disjunction. */
    constructor(out: Int, lits: IntArray, isAnd: Boolean) : this(out, isAnd, lits.copyOf())

    /** Independent copy of the encoded member literals. */
    val lits: IntArray get() = literalValues.copyOf()

    @InternalKlauseApi
    companion object {
        // Lowering and remapping transfer finished storage that they will not write again.
        @JvmSynthetic
        fun takeLiterals(out: Int, lits: IntArray, isAnd: Boolean): BoolFoldDefinition =
            BoolFoldDefinition(out, isAnd, lits)
    }
}

package com.eignex.klause.factor.global

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap

/**
 * `value_precede_chain(values, xs)`: for every `i` in `1 until values.size`, any occurrence of `values(i)`
 * in [xs] must be preceded by an occurrence of `values(i - 1)`. When [covered] is `true`, every value in
 * [values] must also appear at least once in [xs].
 *
 * Propagation enforces GAC over the whole chain by tracking feasible first-occurrence prefixes forward and
 * backward (Y. C. Law and J. H. M. Lee, "Global Constraints for Integer and Set Value Precedence", CP 2004,
 * https://doi.org/10.1007/978-3-540-30201-8_28; "Symmetry Breaking Constraints for Value Symmetries in
 * Constraint Satisfaction", Constraints 2006, https://doi.org/10.1007/s10601-006-7095-8).
 */
class ValuePrecedeChain(
    /** Ordered chain of values whose first occurrences must appear in sequence. */
    val values: LongArray,
    /** Sequence of integer variable ids over which precedence holds. */
    val xs: IntArray,
    /** When `true`, every value in [values] must appear at least once in [xs]. */
    val covered: Boolean = false,
) : KeyedFactor(FactorKind.VALUE_PRECEDE_CHAIN) {

    override val structuralKeyWeight: Int = (xs.size.toLong() + values.size.toLong())
        .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()

    override fun remap(mapping: VarRemap): Factor = ValuePrecedeChain(values, mapping.ints(xs), covered)

    // Positional: both value chain order and variable sequence order decide precedence.
    internal override fun buildKey(sink: KeySink) {
        sink.bool(covered)
        sink.constLongs(values)
        sink.intVars(xs)
    }

    override fun remapValues(valueMap: (Long) -> Long): Factor =
        ValuePrecedeChain(LongArray(values.size) { valueMap(values[it]) }, xs, covered)

    override val variables: VarList = SpanIntVars(xs)
}

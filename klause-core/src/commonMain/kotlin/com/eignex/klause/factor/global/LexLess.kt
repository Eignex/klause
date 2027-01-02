package com.eignex.klause.factor.global

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink

/**
 * `lex_less(xs, ys)` / `lex_lesseq(xs, ys)` — lexicographic ordering on int vectors. [strict] =
 * `true` for strict less-than, `false` for less-or-equal.
 *
 *  - Strict: `xs <ₗₑₓ ys`  iff  there exists `k` with `xs(k) < ys(k)` and `xs(i) = ys(i)`
 *    for all `i < k`.
 *  - Non-strict: `xs ≤ₗₑₓ ys`  iff  the strict version holds *or* `xs(i) = ys(i)` for all `i`.
 *
 * If `xs.size != ys.size` the shorter array is treated as a prefix: a proper prefix
 * compares strictly less than the longer one (MiniZinc semantics).
 */
class LexLess(
    /** Left vector variable ids. */
    val xs: IntArray,
    /** Right vector variable ids, parallel to [xs]. */
    val ys: IntArray,
    /** When true the relation is strict (`xs < ys`); otherwise `xs ≤ ys`. */
    val strict: Boolean,
) : KeyedFactor(FactorKind.LEX_LESS) {

    override fun remap(mapping: VarRemap): Factor = LexLess(mapping.ints(xs), mapping.ints(ys), strict)

    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.bool(strict)
        sink.intVars(xs)
        sink.intVars(ys)
    }

    override val variables: VarList = SpanIntVars(xs + ys)
}

package com.eignex.klause.factor.circuit

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink

/**
 * Successor-array single-cycle constraint over `n` nodes: `succ(i)` holds the index of node `i`'s
 * successor. Two modes selected by [subcircuit]:
 *
 *  - **Circuit** (`subcircuit = false`): a Hamiltonian cycle — following `succ` from any node visits
 *    every node and returns to the start after exactly `n` steps. Self-loops (`succ(i) = i`) are
 *    violations for `n ≥ 2`; sub-cycles are violations.
 *  - **Subcircuit** (`subcircuit = true`): `succ(i) = i` reads "node `i` is excluded"; the included
 *    nodes (those with `succ(i) ≠ i`) must form a single closed cycle. All-excluded is the valid empty
 *    subcircuit; pointing to an excluded node, or a sub-cycle among included nodes, is a violation.
 *
 * Each `succ(i)` must hold a value in `[0, n)`. Local-search cost is graded by distance from a single
 * cycle. Propagation dispatches on [subcircuit] between full-circuit and subcircuit propagation.
 */
class Circuit(
    /** Successor variable id per node; the assignment must form one (sub)circuit over `succ`. */
    val succ: IntArray,
    /** When true, `succ(i) = i` excludes node `i` and only the included nodes must form the cycle. */
    val subcircuit: Boolean = false,
) : KeyedFactor(FactorKind.CIRCUIT) {

    /** Number of nodes; equal to `succ.size`. */
    val n: Int = succ.size

    override val variables: VarList = SpanIntVars(succ)

    init {
        require(succ.isNotEmpty()) { "Circuit needs at least one var, got ${succ.size}" }
    }

    override fun remap(mapping: VarRemap): Factor = Circuit(mapping.ints(succ), subcircuit)

    // Position-faithful over `succ`, and keyed by `subcircuit`.
    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.bool(subcircuit)
        sink.intVars(succ)
    }
}

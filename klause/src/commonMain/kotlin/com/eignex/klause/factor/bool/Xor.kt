package com.eignex.klause.factor.bool

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink

/**
 * `XOR(lit_1, ..., lit_n) == targetParity`. `targetParity = 1` means an odd number of literals
 * must be true; `targetParity = 0` means even. An empty [literals] array has parity `0`, so
 * `targetParity = 0` is a tautology and `targetParity = 1` is a contradiction.
 */
class Xor(
    /** The literals whose parity is constrained. */
    val literals: IntArray,
    /** Required parity (0 = even number of true literals, 1 = odd). */
    val targetParity: Int,
) : KeyedFactor(FactorKind.XOR) {

    init {
        require(targetParity == 0 || targetParity == 1) { "targetParity must be 0 or 1" }
    }

    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.int(targetParity)
        sink.sortedBoolLits(literals)
    }

    override fun remap(mapping: VarRemap): Factor = Xor(mapping.lits(literals), targetParity)

    override val variables: VarList = BoolVars(literals.litVars())
}

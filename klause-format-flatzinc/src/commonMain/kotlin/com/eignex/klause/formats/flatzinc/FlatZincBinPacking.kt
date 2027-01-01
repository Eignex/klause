package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.global.BinPacking

internal fun FlatZincCompiler.emitBinPacking(c: FznConstraint) {
    expectArity(c, 3)
    val capacity = evalIntConst(c.args[0])
    val bins = evalIntVarArray(c.args[1])
    val sizes = evalIntConstArrayLong(c.args[2])
    if (bins.size != sizes.size) failHere("bin_packing: bin and weight arrays must have the same length")
    if (capacity < 0L) failHere("bin_packing: negative capacity $capacity")
    if (sizes.any { it < 0L }) failHere("bin_packing: weights must be nonnegative")
    if (bins.isNotEmpty()) factors.add(BinPacking(bins, sizes, capacity))
}

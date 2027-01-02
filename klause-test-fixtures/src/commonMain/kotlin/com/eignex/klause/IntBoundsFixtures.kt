package com.eignex.klause

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntBounds
import com.eignex.util.collections.Bits

// Integer columns from zero to each of `uppers`, where null leaves the column open above.
@InternalKlauseApi
fun boundsUpTo(vararg uppers: Long?): IntBounds {
    val open = Bits(uppers.size).also { bits -> uppers.indices.filter { uppers[it] == null }.forEach(bits::set) }
    return IntBounds.fromModelBounds(
        LongArray(uppers.size), LongArray(uppers.size) { uppers[it] ?: 0L }, null, open.takeIf { null in uppers },
    )
}

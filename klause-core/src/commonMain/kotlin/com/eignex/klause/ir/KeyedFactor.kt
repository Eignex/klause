package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink

/** A [Factor] that declares its structural key once, as the entries it writes to a sink. */
abstract class KeyedFactor @InternalKlauseApi constructor(private val keyKind: FactorKind) : Factor {
    @InternalKlauseApi
    abstract fun buildKey(sink: KeySink)

    final override fun structuralKey(): StructuralKey = materializeKey(keyKind, build = ::buildKey)

    final override fun remapStructuralHash(mapping: VarRemap): Int = hashRemappedKey(keyKind, mapping, ::buildKey)
}

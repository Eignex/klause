package com.eignex.klause.ir

/** A [Factor] that declares its structural key once, as the entries it writes to a sink. */
abstract class KeyedFactor internal constructor(private val keyKind: FactorKind) : Factor {
    internal abstract fun buildKey(sink: KeySink)

    final override fun structuralKey(): StructuralKey = materializeKey(keyKind, ::buildKey)

    final override fun remapStructuralHash(mapping: VarRemap): Int = hashRemappedKey(keyKind, mapping, ::buildKey)
}

package com.eignex.klause.factor.codec

import kotlinx.serialization.Serializable

// A message retains presence even when its repeated field has no entries.
@Serializable
internal class PresentCollection<T : Any>(val elements: T)

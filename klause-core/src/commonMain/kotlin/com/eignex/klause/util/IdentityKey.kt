package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.runtime.identityHash

// Keys a map by object identity, so hashing never traverses a shared or deeply nested expression.
@InternalKlauseApi
class IdentityKey(private val target: Any) {
    override fun equals(other: Any?): Boolean = other is IdentityKey && target === other.target
    override fun hashCode(): Int = identityHash(target)
}

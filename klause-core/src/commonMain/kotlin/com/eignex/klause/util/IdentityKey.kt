package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.runtime.identityHash

// Keys a map by object identity, so hashing never traverses a shared or deeply nested expression.
@InternalKlauseApi
class IdentityKey(private val target: Any) {
    override fun equals(other: Any?): Boolean = other is IdentityKey && target === other.target
    override fun hashCode(): Int = identityHash(target)
}

// Keys a map or set by an unordered pair of object identities, avoiding repeated traversal of shared values.
@InternalKlauseApi
class IdentityPair(private val first: Any, private val second: Any) {
    override fun equals(other: Any?): Boolean = other is IdentityPair &&
        ((first === other.first && second === other.second) ||
            (first === other.second && second === other.first))

    override fun hashCode(): Int {
        val a = identityHash(first)
        val b = identityHash(second)
        return (a + b) * 31 + (a xor b)
    }
}

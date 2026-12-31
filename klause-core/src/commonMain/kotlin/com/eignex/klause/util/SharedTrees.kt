package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi

// Hashes a tree node from its own label and the hashes, or the keys, of its parts.
@InternalKlauseApi
fun treeHash(label: Int, parts: List<Any>): Int =
    31 * parts.fold(label) { hash, part -> 31 * hash + part.hashCode() } + parts.size

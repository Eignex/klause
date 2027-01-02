package com.eignex.klause.theory.euf

// Holds `lhs != rhs` at the root, by making the two terms distinct values of a group of their own.
internal fun CongruenceClosureComponent.separate(lhs: Int, rhs: Int) {
    markDistinctConstant(lhs, group = lhs)
    markDistinctConstant(rhs, group = lhs)
}

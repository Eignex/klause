package com.eignex.klause.factor.circuit

internal class SuccessorRelocation private constructor(
    private val moved: Int,
    private val predecessor: Int,
    private val insertion: Int,
    private val movedSuccessor: Int,
    private val insertionSuccessor: Int,
) {
    fun forEachArc(visit: (node: Int, successor: Int) -> Unit) {
        visit(predecessor, movedSuccessor)
        visit(insertion, moved)
        visit(moved, insertionSuccessor)
    }

    fun applyTo(successors: IntArray) {
        forEachArc { node, successor -> successors[node] = successor }
    }

    companion object {
        fun inCycle(successors: IntArray, moved: Int, predecessor: Int, insertion: Int): SuccessorRelocation? {
            if (predecessor == moved || insertion == moved || insertion == predecessor) return null
            val movedSuccessor = successors[moved]
            val insertionSuccessor = successors[insertion]
            if (successors[predecessor] != moved || insertionSuccessor == moved) return null
            return SuccessorRelocation(moved, predecessor, insertion, movedSuccessor, insertionSuccessor)
        }
    }
}

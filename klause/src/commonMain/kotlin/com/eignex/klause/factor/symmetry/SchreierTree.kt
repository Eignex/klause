package com.eignex.klause.factor.symmetry

import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// The orbit of one point under a generator list as a breadth-first tree: slot 0 is the root, and every other slot
// is the image of `parentSlot` under generator `edgeGen`. Growth charges `state.checkFiniteWork()` per image and
// keeps its cursor, so an interrupted build resumes.
internal class SchreierTree {
    val orbit = IntArrayList()
    val parentSlot = IntArrayList()
    val edgeGen = IntArrayList()
    val slotOf = MutableIntIntMap()
    private var bfsSlot = 0
    private var bfsGen = 0

    fun rootAt(point: Int) {
        orbit.clear()
        parentSlot.clear()
        edgeGen.clear()
        slotOf.clear()
        bfsSlot = 0
        bfsGen = 0
        addSlot(point, parent = -1, gen = -1)
    }

    fun grow(state: PropagationState, gens: List<IntArray>) {
        while (bfsSlot < orbit.size) {
            val gamma = orbit[bfsSlot]
            while (bfsGen < gens.size) {
                state.checkFiniteWork()
                val image = gens[bfsGen][gamma]
                if (!slotOf.containsKey(image)) addSlot(image, bfsSlot, bfsGen)
                bfsGen++
            }
            bfsGen = 0
            bfsSlot++
        }
    }

    private fun addSlot(point: Int, parent: Int, gen: Int) {
        slotOf.put(point, orbit.size)
        orbit.add(point)
        parentSlot.add(parent)
        edgeGen.add(gen)
    }
}

// Resumable product `u(slot)` of the generators along one tree path, which maps the root to `orbit(slot)`.
internal class SchreierPathProduct {
    private var pathSlot = 0
    private val path = IntArrayList()
    private var stage = PATH
    private var step = 0
    private var elem = 0

    fun start(slot: Int) {
        pathSlot = slot
        path.clear()
        stage = PATH
        step = 0
        elem = 0
    }

    // Writes the product into `target`, which must stay the same array until the call returns normally.
    fun advance(state: PropagationState, tree: SchreierTree, gens: List<IntArray>, target: IntArray) {
        if (stage == PATH) {
            while (pathSlot > 0) {
                state.checkFiniteWork()
                path.add(tree.edgeGen[pathSlot])
                pathSlot = tree.parentSlot[pathSlot]
            }
            stage = IDENTITY
        }
        if (stage == IDENTITY) {
            while (elem < target.size) {
                state.checkFiniteWork()
                target[elem] = elem
                elem++
            }
            step = path.size - 1
            elem = 0
            stage = APPLY
        }
        if (stage == APPLY) {
            while (step >= 0) {
                val g = gens[path[step]]
                while (elem < target.size) {
                    state.checkFiniteWork()
                    target[elem] = g[target[elem]]
                    elem++
                }
                elem = 0
                step--
            }
            stage = DONE
        }
    }

    private companion object {
        const val PATH = 0
        const val IDENTITY = 1
        const val APPLY = 2
        const val DONE = 3
    }
}

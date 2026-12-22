package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.util.collections.IntArrayList

/**
 * Linear pivots of the equations in one elimination table, ordered by [SectionPivot] and then by the order in
 * which equations became pivotable.
 *
 * An equation is scored again only when its terms change or one of its pivot variables changes occurrence count.
 */
internal class PolynomialPivotIndex(
    slotCount: Int,
    variableCount: Int,
    private val arithmetic: PolynomialArithmetic,
) {
    private val occurrences = IntArray(variableCount)
    private val scoredOccurrences = IntArray(variableCount)
    private val variableQueued = BooleanArray(variableCount)
    private val changedVariables = IntArrayList()
    private val equations = arrayOfNulls<PivotEquation>(slotCount)
    private val slotsByPivot = arrayOfNulls<IntArrayList>(variableCount)
    private val slotVisits = IntArray(slotCount)
    private var visit = 0
    private val slotQueued = BooleanArray(slotCount)
    private val changedSlots = IntArrayList()
    private var nextOrder = 0

    // Heap keys stay at their last score until refresh replaces them one at a time.
    private val selections = arrayOfNulls<SectionPivot>(slotCount)
    private val orders = IntArray(slotCount)
    private val heap = IntArray(slotCount)
    private val positions = IntArray(slotCount) { -1 }
    private var heapSize = 0

    fun changeOccurrences(variable: Int, delta: Int) {
        occurrences[variable] += delta
        if (variableQueued[variable]) return
        variableQueued[variable] = true
        changedVariables.add(variable)
    }

    fun put(slot: Int, equation: Polynomial) {
        val pivots = linearPivots(equation, arithmetic)
        if (pivots.isEmpty()) {
            remove(slot)
            return
        }
        val previous = equations[slot]
        if (previous == null) orders[slot] = nextOrder++
        equations[slot] = PivotEquation(equation, pivots)
        for (pivot in pivots) {
            arithmetic.step()
            if (previous != null && previous.hasPivot(pivot.variable)) continue
            val slots = slotsByPivot[pivot.variable]
                ?: IntArrayList().also { slotsByPivot[pivot.variable] = it }
            slots.add(slot)
        }
        queue(slot)
    }

    fun remove(slot: Int) {
        if (equations[slot] == null) return
        equations[slot] = null
        queue(slot)
    }

    fun nextSection(): PolynomialEquationalProjection? {
        refresh()
        return if (heapSize == 0) null else checkNotNull(selections[heap[0]]).section(arithmetic)
    }

    private fun queue(slot: Int) {
        if (slotQueued[slot]) return
        slotQueued[slot] = true
        changedSlots.add(slot)
    }

    private fun refresh() {
        for (i in 0 until changedVariables.size) {
            arithmetic.step()
            val variable = changedVariables[i]
            variableQueued[variable] = false
            if (occurrences[variable] == scoredOccurrences[variable]) continue
            scoredOccurrences[variable] = occurrences[variable]
            queueHolders(variable)
        }
        changedVariables.truncateTo(0)
        for (i in 0 until changedSlots.size) {
            arithmetic.step()
            val slot = changedSlots[i]
            slotQueued[slot] = false
            val selection = equations[slot]?.select()
            if (selection == null) removeSelection(slot) else putSelection(slot, selection)
        }
        changedSlots.truncateTo(0)
    }

    private fun queueHolders(variable: Int) {
        val slots = slotsByPivot[variable] ?: return
        visit++
        var write = 0
        for (read in 0 until slots.size) {
            arithmetic.step()
            val slot = slots[read]
            if (slotVisits[slot] == visit || equations[slot]?.hasPivot(variable) != true) continue
            slotVisits[slot] = visit
            slots[write++] = slot
            queue(slot)
        }
        slots.truncateTo(write)
    }

    private fun PivotEquation.select(): SectionPivot {
        var best: SectionPivot? = null
        for (pivot in pivots) {
            arithmetic.step()
            val candidate = SectionPivot(polynomial, pivot, occurrences[pivot.variable])
            if (best == null || candidate < best) best = candidate
        }
        return checkNotNull(best)
    }

    private fun putSelection(slot: Int, selection: SectionPivot) {
        selections[slot] = selection
        if (positions[slot] < 0) place(slot, heapSize++)
        siftUp(positions[slot])
        siftDown(positions[slot])
    }

    private fun removeSelection(slot: Int) {
        val position = positions[slot]
        if (position < 0) return
        positions[slot] = -1
        selections[slot] = null
        val moved = heap[--heapSize]
        if (moved == slot) return
        place(moved, position)
        siftUp(position)
        siftDown(positions[moved])
    }

    private fun siftUp(start: Int) {
        val slot = heap[start]
        var position = start
        while (position > 0) {
            arithmetic.step()
            val parent = (position - 1) ushr 1
            if (!precedes(slot, heap[parent])) break
            place(heap[parent], position)
            position = parent
        }
        place(slot, position)
    }

    private fun siftDown(start: Int) {
        val slot = heap[start]
        var position = start
        while (true) {
            arithmetic.step()
            var child = 2 * position + 1
            if (child >= heapSize) break
            if (child + 1 < heapSize && precedes(heap[child + 1], heap[child])) child++
            if (!precedes(heap[child], slot)) break
            place(heap[child], position)
            position = child
        }
        place(slot, position)
    }

    private fun place(slot: Int, position: Int) {
        heap[position] = slot
        positions[slot] = position
    }

    private fun precedes(left: Int, right: Int): Boolean {
        val comparison = checkNotNull(selections[left]).compareTo(checkNotNull(selections[right]))
        return if (comparison != 0) comparison < 0 else orders[left] < orders[right]
    }

    private class PivotEquation(val polynomial: Polynomial, val pivots: List<LinearPivot>) {
        fun hasPivot(variable: Int): Boolean = pivots.binarySearchBy(variable) { it.variable } >= 0
    }
}

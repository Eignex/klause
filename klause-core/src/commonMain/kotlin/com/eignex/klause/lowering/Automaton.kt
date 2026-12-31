package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.table.Mdd
import com.eignex.util.collections.LongArrayList

// A finite automaton as a diagram whose layers share one block of transitions. Transitions are
// `(source, symbol, target)` records over 0-based states. Records in source and symbol order let presolve
// recognize a value symmetry, since it compares relabelled records in place.
@InternalKlauseApi
class Automaton(
    private val numStates: Int,
    private val transitions: LongArray,
    private val initial: Int,
    private val accepting: IntArray,
) {
    // Equal lengths share the diagram's arrays, which lets their propagators share one index.
    private var diagram: LayeredMddData? = null

    fun toMdd(seq: IntArray): Mdd {
        val shared = diagram?.takeIf { it.nLayers == seq.size } ?: LayeredMddData(
            numStatesPerLayer = IntArray(seq.size + 1) { numStates },
            layerStarts = intArrayOf(0, transitions.size),
            transitions = transitions,
            initial = initial,
            accepting = accepting,
        ).also { diagram = it }
        return shared.toMdd(seq)
    }

    @InternalKlauseApi
    companion object {
        // Reads a row-major table of next states over 1-based states and symbols, as FlatZinc writes it. An entry
        // outside `1..numStates` rejects.
        fun ofTable(
            numStates: Int,
            alphabetSize: Int,
            table: LongArray,
            initial: Int,
            accepting: IntArray,
        ): Automaton {
            val records = LongArrayList()
            for (cell in table.indices) {
                val next = table[cell]
                if (next !in 1L..numStates) continue
                records.add((cell / alphabetSize).toLong())
                records.add(cell % alphabetSize + 1L)
                records.add(next - 1L)
            }
            return Automaton(
                numStates,
                records.toLongArray(),
                initial - 1,
                accepting.filter { it in 1..numStates }.map { it - 1 }.toIntArray(),
            )
        }
    }
}

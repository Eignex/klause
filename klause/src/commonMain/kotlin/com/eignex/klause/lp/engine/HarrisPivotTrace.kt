package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.util.collections.IntArrayList

internal class HarrisPivotTrace(
    private val attempt: Int,
    private val iteration: Int,
    private val row: Int,
    private val leaving: Int,
    private val age: Int,
    private val delta: Double,
    private val belowLower: Boolean,
) {
    private var reach = ""
    private var touches = ""
    private val eligible = ArrayList<String>()
    private var ranked = ""
    private var firstFinishingPosition = -1
    private var requiredCapacity = 0.0
    private val admitted = ArrayList<String>()
    private var harrisChoice: Int? = null

    fun recordRow(pivot: IndexedVector, columns: IntArray, count: Int, entries: DoubleArray) {
        reach = buildString {
            pivot.forEachStored { row, value ->
                if (isNotEmpty()) append('|')
                append(row).append(',').append(value.bits())
            }
        }
        touches = (0 until count).joinToString("|") { position ->
            val column = columns[position]
            "$column,${entries[column].bits()}"
        }
    }

    fun recordEligible(column: Int, seat: VarStatus, reducedCost: Double, ratio: Double) {
        eligible += "$column,$seat,${reducedCost.bits()},${ratio.bits()}"
    }

    fun recordOrder(columns: IntArrayList) {
        ranked = (0 until columns.size).joinToString(",") { columns[it].toString() }
    }

    fun beginFinishingSearch(position: Int, remaining: Double) {
        firstFinishingPosition = position
        requiredCapacity = remaining
    }

    fun recordAdmitted(column: Int, magnitude: Double, range: Double, canFinish: Boolean, limit: Double) {
        admitted += "$column,${magnitude.bits()},${range.bits()},$canFinish,${limit.bits()}"
    }

    fun recordWinner(column: Int) {
        harrisChoice = column
    }

    fun emit(chosen: Int, flips: Int, theory: Boolean) {
        println("; POST_ROOT_HARRIS attempt=$attempt iteration=$iteration row=$row leaving=$leaving age=$age " +
            "delta=${delta.bits()} belowLower=$belowLower reach=$reach touches=$touches eligible=${eligible.joinToString("|")} " +
            "ranked=$ranked firstFinishingPosition=$firstFinishingPosition requiredCapacity=${requiredCapacity.bits()} " +
            "admitted=${admitted.joinToString("|")} harrisChoice=$harrisChoice chosen=$chosen flips=$flips theory=$theory")
    }

    private fun Double.bits(): String = toRawBits().toString(16)
}

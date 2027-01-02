package com.eignex.klause.lowering

import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs

internal class RecordedIntegerBounds(
    private val lo: LongArray,
    private val hi: LongArray,
    private val openLo: Bits?,
    private val openHi: Bits?,
) {
    private val guardedBounds = HashMap<Int, Triple<Int, Long?, Long?>>()
    val hasGuards: Boolean get() = guardedBounds.isNotEmpty()
    val productResults = BooleanArray(lo.size)
    var empty = false
        private set

    fun bounds(): IntBounds = IntBounds.fromModelBounds(
        lo, hi, openLo?.takeIf { it.cardinality() > 0 }, openHi?.takeIf { it.cardinality() > 0 },
    )

    private fun tightenLower(col: Int, value: Long) {
        if (openHi?.get(col) != true && value > hi[col]) {
            empty = true
        } else if (openLo?.get(col) == true || value > lo[col]) {
            lo[col] = value
            openLo?.clear(col)
        }
    }

    private fun tightenUpper(col: Int, value: Long) {
        if (openLo?.get(col) != true && value < lo[col]) {
            empty = true
        } else if (openHi?.get(col) == true || value < hi[col]) {
            hi[col] = value
            openHi?.clear(col)
        }
    }

    fun row(row: ProblemRecorder.Row, guard: Int, relation: LinearOp, strict: Boolean) {
        if (row.columns.size != 1 || !Term.isInt(row.columns[0])) return
        val col = Term.intVar(row.columns[0])
        val coeff = row.coefficients[0]
        if (productResults[col] || coeff.isZero || (guard == Lit.NONE && relation == LinearOp.NE)) return
        val rhs = row.bound * coeff.reciprocal()
        val op = if (coeff.signum() < 0) relation.mirrored() else relation
        fun record(lit: Int, side: LinearOp, open: Boolean) {
            if (side == LinearOp.NE) return
            val lower = if (side == LinearOp.LE) null else {
                val value = if (open) rhs.floorInteger() + BIG_ONE else rhs.ceilInteger()
                if (value.fitsLong()) value.toLongExact() else null
            }
            val upper = if (side == LinearOp.GE) null else {
                val value = if (open) rhs.ceilInteger() - BIG_ONE else rhs.floorInteger()
                if (value.fitsLong()) value.toLongExact() else null
            }
            if (lit == Lit.NONE) {
                if (upper != null) tightenUpper(col, upper)
                if (lower != null) tightenLower(col, lower)
            } else if (lower != null || upper != null) {
                guardedBounds[lit] = Triple(col, lower, upper)
            }
        }
        record(guard, op, strict)
        if (guard != Lit.NONE) record(Lit.negate(guard), op.complemented(), op != LinearOp.NE && !strict)
    }

    fun clause(lits: IntArray) {
        if (lits.size < 2) return
        val first = guardedBounds[lits[0]] ?: return
        val col = first.first
        var minLo = first.second
        var maxHi = first.third
        for (i in 1 until lits.size) {
            val (entryCol, entryLo, entryHi) = guardedBounds[lits[i]] ?: return
            if (entryCol != col) return
            minLo = if (minLo != null && entryLo != null) minOf(minLo, entryLo) else null
            maxHi = if (maxHi != null && entryHi != null) maxOf(maxHi, entryHi) else null
            if (minLo == null && maxHi == null) return
        }
        if (minLo != null) tightenLower(col, minLo)
        if (maxHi != null) tightenUpper(col, maxHi)
    }

    private fun open(column: Int): Boolean = openLo?.get(column) == true || openHi?.get(column) == true

    fun absolute(operand: Int, result: Int) {
        tightenLower(result, 0L)
        if (open(operand)) return
        val opLo = lo[operand]
        val opHi = hi[operand]
        if (opLo > opHi || opLo == Long.MIN_VALUE) return
        val absLo = when {
            opLo > 0L -> opLo
            opHi < 0L -> -opHi
            else -> 0L
        }
        val absHi = maxOf(abs(opLo), abs(opHi))
        tightenLower(result, absLo)
        tightenUpper(result, absHi)
    }

    fun product(left: Int, right: Int, result: Int) {
        if (open(left) || open(right)) return
        if (lo[left] > hi[left] || lo[right] > hi[right]) return
        val range = productBounds(lo[left], hi[left], lo[right], hi[right]) ?: return
        if (range.first != Long.MIN_VALUE) {
            tightenLower(result, range.first)
            tightenUpper(result, range.last)
        }
    }
}

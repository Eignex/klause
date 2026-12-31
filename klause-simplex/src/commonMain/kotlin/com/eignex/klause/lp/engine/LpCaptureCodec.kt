package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.magnitudeBitLength

@InternalKlauseApi
class CaptureWriter(
    private val valueLimit: Int = Int.MAX_VALUE,
    private val byteLimit: Int = Int.MAX_VALUE,
) {
    private var data = ByteArray(256)
    private var size = 0
    private var values = 0
    private val rationalStrings = HashMap<BigInt, String>()

    fun toByteArray(): ByteArray = data.copyOf(size)
    fun bytes(value: ByteArray) = value.forEach { byte(it.toInt()) }
    fun bool(value: Boolean) {
        countValue()
        byte(if (value) 1 else 0)
    }

    fun int(value: Int) {
        countValue()
        long(value.toLong(), 4)
    }

    fun long(value: Long) {
        countValue()
        long(value, 8)
    }

    private fun countValue() {
        if (values == valueLimit) throw CaptureBudgetExceeded()
        values++
    }

    fun string(value: String) {
        if (value.length > byteLimit - size) throw CaptureBudgetExceeded()
        val bytes = value.encodeToByteArray()
        int(bytes.size)
        bytes(bytes)
    }

    fun rationalPart(value: BigInt) {
        if (byteLimit != Int.MAX_VALUE && value.magnitudeBitLength().toLong() > (byteLimit - size).toLong() * 4L) {
            throw CaptureBudgetExceeded()
        }
        string(rationalStrings.getOrPut(value) { value.toString() })
    }

    fun ints(value: IntArray) {
        int(value.size)
        value.forEach(::int)
    }

    fun longs(value: LongArray) {
        int(value.size)
        value.forEach(::long)
    }

    fun bools(value: BooleanArray) {
        int(value.size)
        value.forEach(::bool)
    }

    inline fun <T : Any> nullable(value: T?, write: (T) -> Unit) {
        bool(value != null)
        if (value != null) write(value)
    }

    private fun byte(value: Int) {
        ensure(1)
        data[size++] = value.toByte()
    }

    private fun long(value: Long, bytes: Int) {
        ensure(bytes)
        for (shift in (bytes - 1) * 8 downTo 0 step 8) data[size++] = (value ushr shift).toByte()
    }

    private fun ensure(extra: Int) {
        val required = size.toLong() + extra.toLong()
        if (required > byteLimit) throw CaptureBudgetExceeded()
        require(required <= Int.MAX_VALUE) { "LP capture exceeds the maximum encodable size" }
        if (required <= data.size.toLong()) return
        var next = data.size
        while (next.toLong() < required) next = minOf(Int.MAX_VALUE.toLong(), next.toLong() * 2L).toInt()
        data = data.copyOf(next)
    }
}

// The double view records the IEEE bits presented to the engine, without reconstructing source rationals.
private const val LONG_EXACT = 1
private const val IEEE754_BITS_SOURCE_RATIONAL_ABSENT = 2

private fun CaptureWriter.doubleBits(values: DoubleArray) {
    int(values.size)
    values.forEach { long(it.toRawBits()) }
}

private fun CaptureWriter.model(value: LpModel) {
    int(value.n)
    int(value.m)
    ints(value.csc.colPtr)
    ints(value.csc.rowIdx)
    longs(value.csc.colVal)
    longs(value.rhs)
    longs(value.cost)
    longs(value.lower)
    bools(value.hasLower)
    longs(value.upper)
    bools(value.hasUpper)
    longs(value.loShift)
    long(value.objConstant)
    int(senseWireCode(value.sense))
    ints(value.tag)
    bools(value.rowGlobal)
    bools(value.rowStrict)
    int(value.rowPremises.size)
    value.rowPremises.forEach { premise ->
        nullable(premise) {
            ints(it.vars)
            bools(it.isUpper)
            longs(it.thresholds)
            ints(it.boolLits)
        }
    }
    longs(value.flippedRhs)
    bools(value.colContinuous)
    int(if (value.doubleView == null) LONG_EXACT else IEEE754_BITS_SOURCE_RATIONAL_ABSENT)
    nullable(value.doubleView) {
        ints(it.colPtr)
        ints(it.rowIdx)
        doubleBits(it.colVal)
        doubleBits(it.rhs)
        doubleBits(it.cost)
        doubleBits(it.lower)
        bools(it.hasLower)
        doubleBits(it.upper)
        bools(it.hasUpper)
        long(it.objConstant.toRawBits())
        doubleBits(it.loShift)
        bool(it.inexactCoefficients)
        exactShifts(it.shifts.value)
    }
}

private fun senseWireCode(sense: Sense): Int = when (sense) {
    Sense.MINIMIZE -> 1
    Sense.MAXIMIZE -> 2
}

@InternalKlauseApi
fun CaptureWriter.exactState(state: LpExactState) {
    exactModel(state.baseModel)
    long(state.matrixRevision)
    long(state.boundRevision)
    long(state.objectiveRevision)
    long(state.popRevision)
    long(state.rowRevision)
    long(state.rows.lastId)
    int(state.rows.size)
    state.rows.entries().forEach {
        long(it.id)
        int(it.depth ?: -1)
        bool(it.active)
        int(it.suspendedAt ?: -1)
    }
    ints(state.scopes.toIntArray())
    ints(state.changedColumns.toIntArray())
    int(state.assertions.size)
    state.assertions.forEach {
        int(it.column)
        bool(it.upper)
        exactSide(it.side)
        long(it.witness)
        int(it.depth)
    }
}

internal class CaptureBudgetExceeded : RuntimeException()

private fun CaptureWriter.exactShifts(shifts: LpExactShifts) {
    ints(shifts.rows)
    shifts.rhs.forEach { fraction(it) }
    ints(shifts.columns)
    shifts.upper.forEach { fraction(it) }
    ints(shifts.lowerColumns)
    shifts.lower.forEach { fraction(it) }
}

private fun CaptureWriter.fraction(value: BigFraction) {
    rationalPart(value.num)
    rationalPart(value.den)
}

private fun CaptureWriter.exactNumber(number: ExactLpNumber) {
    bool(number.ieeeBits != null)
    if (number.ieeeBits != null) {
        long(number.ieeeBits)
    } else {
        fraction(number.value)
    }
}

private fun CaptureWriter.exactPremises(premises: ExactLpPremises?) = nullable(premises) { cited ->
    val bounds = cited.boundEntries()
    int(bounds.size)
    bounds.forEach {
        int(it.variable)
        bool(it.upper)
        exactNumber(it.threshold)
    }
    ints(cited.literalEntries().toIntArray())
}

private fun CaptureWriter.exactSide(side: ExactLpSide?) = nullable(side) {
    exactNumber(it.number)
    bool(it.strict)
    exactPremises(it.premises)
}

private fun CaptureWriter.exactColumn(column: ExactLpColumn) {
    exactSide(column.bounds.lower)
    exactSide(column.bounds.upper)
    exactNumber(column.origin)
    bool(column.integral)
    int(column.tag)
}

private fun CaptureWriter.exactObjectivePayload(objective: ExactLpObjective) {
    int(objective.size)
    repeat(objective.size) { exactNumber(objective.cost(it)) }
    exactNumber(objective.constant)
    exactNumber(objective.scale)
    exactNumber(objective.externalConstant)
    int(senseWireCode(objective.sense))
}

@InternalKlauseApi
fun CaptureWriter.exactModel(model: ExactLpModel) {
    int(model.n)
    repeat(model.n) { column ->
        val entries = model.entries(column)
        int(entries.size)
        entries.forEach {
            int(it.row)
            exactNumber(it.number)
        }
    }
    int(model.m)
    repeat(model.m) { exactNumber(model.rhs(it)) }
    int(model.numVars)
    repeat(model.numVars) { exactColumn(model.column(it)) }
    repeat(model.m) {
        val row = model.row(it)
        bool(row.global)
        bool(row.strict)
        exactPremises(row.premises)
    }
    exactObjectivePayload(model.objective)
}

@InternalKlauseApi
fun exactLpStateKey(model: LpModel): ByteArray? {
    model.exactState?.let { return LpExactCapture.stateKey(it) }
    var size = model.n.toLong() * 16 + model.m.toLong() * 16 + model.csc.colVal.size.toLong() * 3
    model.doubleView?.let { size += it.colVal.size.toLong() * 3 }
    for (premises in model.rowPremises) {
        if (premises != null) {
            size += premises.vars.size.toLong() * 3 + premises.boolLits.size
        }
    }
    if (size > MAX_EXACT_STATE_KEY_VALUES) return null
    val captured = model.captureOrNull() ?: return null
    return CaptureWriter().apply { model(captured) }.toByteArray()
}

@InternalKlauseApi
fun exactLpStateKey(model: ExactLpModel): ByteArray? {
    if (model.keySize > MAX_EXACT_STATE_KEY_VALUES) return null
    val state = LpExactState(model)
    if (state.toWorkingModel() == null) return null
    return LpExactCapture.stateKey(state)
}

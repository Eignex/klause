package com.eignex.klause.formats.nl

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.outwardAddLower
import com.eignex.klause.arithmetic.nonlinear.outwardAddUpper
import com.eignex.util.io.ByteSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.round

/** Outcome of checking a candidate point directly against an original AMPL NL source. */
sealed interface AmplNlWitnessCheck {
    /** Every declared bound, integrality requirement, algebraic row, and logical constraint holds. */
    data class Accepted(
        /** Direct objective evaluation from the original NL source, or null for satisfaction models. */
        val objective: Double?,
        /** Largest observed bound or row violation across all checked constraints. */
        val maxViolation: Double,
    ) : AmplNlWitnessCheck

    /** At least one original NL constraint, bound, or domain requirement failed. */
    data class Rejected(
        /** Human-readable diagnostic naming the first violated original constraint or bound. */
        val reason: String,
        /** Observed violation magnitude (positive infinity for domain or logical failures). */
        val maxViolation: Double,
    ) : AmplNlWitnessCheck

    /** The original NL source contains a construct outside direct witness evaluation. */
    data class Unsupported(
        /** Reason direct evaluation declined the source. */
        val reason: String,
    ) : AmplNlWitnessCheck
}

internal object AmplNlWitnessChecker {

    fun check(
        source: CharSource,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck {
        val lines = NlLines(source.lineSequence())
        val header = lines.readHeader(allowBinary = false)
        return checkRecords(lines, header, values, absoluteTolerance, relativeTolerance)
    }

    fun check(
        source: ByteSource,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck = checkBytes(NlBytes(source::next), values, absoluteTolerance, relativeTolerance)

    fun checkBytes(
        bytes: ByteArray,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck {
        var remaining: ByteArray? = bytes
        return checkBytes(NlBytes { remaining.also { remaining = null } }, values, absoluteTolerance, relativeTolerance)
    }

    private fun checkBytes(
        bytes: NlBytes,
        values: DoubleArray,
        absoluteTolerance: Double,
        relativeTolerance: Double,
    ): AmplNlWitnessCheck {
        val lines = NlLines(bytes.lines())
        val header = lines.readHeader(allowBinary = true)
        val records = header.binary?.let { NlBinaryRecords(bytes, it) } ?: lines
        return checkRecords(records, header, values, absoluteTolerance, relativeTolerance)
    }

    fun check(
        text: String,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck = check(StringCharSource(text), values, absoluteTolerance, relativeTolerance)

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun checkRecords(
        records: NlRecords,
        header: NlHeader,
        values: DoubleArray,
        absTol: Double,
        relTol: Double,
    ): AmplNlWitnessCheck {
        if (values.size != header.variables) {
            return AmplNlWitnessCheck.Rejected(
                "coordinate count ${values.size} does not match header variable count ${header.variables}",
                Double.POSITIVE_INFINITY,
            )
        }
        for (j in values.indices) {
            if (!values[j].isFinite()) {
                return AmplNlWitnessCheck.Rejected("variable x$j is non-finite", Double.POSITIVE_INFINITY)
            }
        }

        val commonLimit = header.variables + header.commonExpressions
        val commonExprs = HashMap<Int, DirectCommon>()
        val bodies = HashMap<Int, DirectExpr>()
        val logicals = HashMap<Int, DirectExpr>()
        val jacobian = HashMap<Int, List<Pair<Int, Double>>>()
        var objectiveExpr: DirectExpr? = null
        var gradient: List<Pair<Int, Double>> = emptyList()
        var rowBounds: List<DirectBound>? = null
        var varBounds: List<DirectBound>? = null
        var hasColumnCounts = false

        fun readTerms(count: Int, allowCommon: Boolean, jacOffsets: Boolean): List<Pair<Int, Double>> {
            val out = ArrayList<Pair<Int, Double>>(count)
            val kind = if (jacOffsets) NlRecordKind.TERM_WITH_OFFSET else NlRecordKind.TERM
            repeat(count) {
                val term = records.read("linear term", kind)
                val hasOffset = jacOffsets && (header.binary != null || term.fields.size == 3)
                val coeffField = if (hasOffset) 2 else 1
                val idx = term.index(0, if (allowCommon) commonLimit else header.variables)
                val coeff = term.fraction(coeffField, exact = false).toDouble()
                out.add(idx to coeff)
            }
            return out
        }

        fun readBoundBlock(count: Int, isRow: Boolean): List<DirectBound> {
            val list = ArrayList<DirectBound>(count)
            repeat(count) {
                val rec = records.read("bound", NlRecordKind.BOUND)
                val code = rec.count(0)
                val bound = when (code) {
                    0 -> DirectBound.Range(
                        rec.fraction(1, false).toDouble(),
                        rec.fraction(2, false).toDouble(),
                    )
                    1 -> DirectBound.Range(Double.NEGATIVE_INFINITY, rec.fraction(1, false).toDouble())
                    2 -> DirectBound.Range(rec.fraction(1, false).toDouble(), Double.POSITIVE_INFINITY)
                    3 -> DirectBound.Range(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY)
                    4 -> {
                        val v = rec.fraction(1, false).toDouble()
                        DirectBound.Range(v, v)
                    }
                    5 -> if (isRow) {
                        val flags = rec.count(1)
                        val col = rec.count(2) - 1
                        DirectBound.Complementarity(col, (flags and 1) != 0, (flags and 2) != 0)
                    } else {
                        return@readBoundBlock emptyList()
                    }
                    else -> return@readBoundBlock emptyList()
                }
                list.add(bound)
            }
            return list
        }

        while (true) {
            val rec = records.next() ?: break
            when (rec.tag) {
                'V' -> {
                    val idx = rec.recordIndex(commonLimit)
                    val linear = readTerms(rec.count(1), allowCommon = true, jacOffsets = false)
                    rec.count(2)
                    val expr = parseExpr(records) ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in V$idx")
                    commonExprs[idx] = DirectCommon(linear, expr)
                }
                'C' -> {
                    val idx = rec.recordIndex(header.rows)
                    bodies[idx] = parseExpr(records) ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in C$idx")
                }
                'O' -> {
                    rec.recordIndex(header.objectives)
                    objectiveExpr = parseExpr(records) ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in O")
                }
                'L' -> {
                    val idx = rec.recordIndex(header.logicalRows)
                    logicals[idx] = parseExpr(records) ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in L$idx")
                }
                'J' -> {
                    val idx = rec.recordIndex(header.rows)
                    jacobian[idx] = readTerms(rec.count(1), allowCommon = false, jacOffsets = !hasColumnCounts)
                }
                'G' -> {
                    rec.recordIndex(header.objectives)
                    gradient = readTerms(rec.count(1), allowCommon = false, jacOffsets = false)
                }
                'r' -> rowBounds = readBoundBlock(header.rows, isRow = true)
                'b' -> varBounds = readBoundBlock(header.variables, isRow = false)
                'k' -> {
                    hasColumnCounts = true
                    val cnt = rec.fields.first().substring(1).toIntOrNull() ?: 0
                    repeat(cnt) { records.read("column count", NlRecordKind.WORD) }
                }
                'x', 'd' -> {
                    val cnt = rec.fields.first().substring(1).toIntOrNull() ?: 0
                    repeat(cnt) { records.read("initial guess", NlRecordKind.TERM) }
                }
                'S' -> {
                    val cnt = rec.count(1)
                    val kind = if ((rec.count(0) and 4) == 0) NlRecordKind.INTEGER_TERM else NlRecordKind.TERM
                    repeat(cnt) { records.read("suffix", kind) }
                }
                'F' -> return AmplNlWitnessCheck.Unsupported("external NL functions are not supported")
                else -> return AmplNlWitnessCheck.Unsupported("unsupported NL section '${rec.tag}'")
            }
        }

        // 1. Check variable integrality and declared variable bounds.
        var maxViol = 0.0
        val vBounds = varBounds
        for (j in 0 until header.variables) {
            val v = values[j]
            if (header.isInteger(j)) {
                val dist = abs(v - round(v))
                if (dist > absTol) {
                    return AmplNlWitnessCheck.Rejected("integer variable x$j = $v violates integrality", dist)
                }
                maxViol = maxOf(maxViol, dist)
            }
            val b = vBounds?.getOrNull(j) as? DirectBound.Range ?: continue
            val loSlack = absTol + relTol * maxOf(abs(v), if (b.lower.isFinite()) abs(b.lower) else 0.0)
            val hiSlack = absTol + relTol * maxOf(abs(v), if (b.upper.isFinite()) abs(b.upper) else 0.0)
            if (b.lower.isFinite() && v < b.lower - loSlack) {
                return AmplNlWitnessCheck.Rejected("x$j = $v < lower bound ${b.lower}", b.lower - v)
            }
            if (b.upper.isFinite() && v > b.upper + hiSlack) {
                return AmplNlWitnessCheck.Rejected("x$j = $v > upper bound ${b.upper}", v - b.upper)
            }
            if (b.lower.isFinite() && v < b.lower) maxViol = maxOf(maxViol, b.lower - v)
            if (b.upper.isFinite() && v > b.upper) maxViol = maxOf(maxViol, v - b.upper)
        }

        // 2. Evaluate common expressions in ascending index order.
        val coordBoxes = Array(commonLimit) { idx ->
            if (idx < header.variables) RealBox.point(values[idx]) else RealBox.EMPTY
        }
        val coordNegZero = BooleanArray(commonLimit) { idx ->
            idx < header.variables && values[idx].toRawBits() == Long.MIN_VALUE
        }
        for (idx in header.variables until commonLimit) {
            val def = commonExprs[idx] ?: continue
            val eval = evalExpr(def.expr, coordBoxes, coordNegZero)
                ?: return AmplNlWitnessCheck.Rejected("common expression V$idx is undefined at point", Double.POSITIVE_INFINITY)
            var box = eval.box
            for ((col, c) in def.linear) {
                if (c != 0.0) box = box.plusOutward(RealBox.point(c).timesOutward(coordBoxes[col]))
            }
            if (box.isEmpty || !box.isBounded) {
                return AmplNlWitnessCheck.Rejected("common expression V$idx is non-finite", Double.POSITIVE_INFINITY)
            }
            coordBoxes[idx] = box
            coordNegZero[idx] = eval.negativeZero && def.linear.isEmpty()
        }

        // 3. Check algebraic rows C_i + J_i against r_i.
        val rBounds = rowBounds
        for (i in 0 until header.rows) {
            val body = bodies[i]
            var activity = if (body != null) {
                val res = evalExpr(body, coordBoxes, coordNegZero)
                    ?: return AmplNlWitnessCheck.Rejected("row C$i is undefined at point", Double.POSITIVE_INFINITY)
                res.box
            } else RealBox.ZERO
            for ((col, c) in jacobian[i].orEmpty()) {
                if (c != 0.0) activity = activity.plusOutward(RealBox.point(c).timesOutward(coordBoxes[col]))
            }
            if (activity.isEmpty || !activity.isBounded) {
                return AmplNlWitnessCheck.Rejected("row C$i is non-finite", Double.POSITIVE_INFINITY)
            }
            val rb = rBounds?.getOrNull(i) ?: continue
            when (rb) {
                is DirectBound.Range -> {
                    val mag = maxOf(abs(activity.lower), abs(activity.upper))
                    if (rb.lower.isFinite()) {
                        val slack = absTol + relTol * maxOf(mag, abs(rb.lower))
                        if (activity.upper < rb.lower - slack) {
                            return AmplNlWitnessCheck.Rejected(
                                "row $i activity [${activity.lower}, ${activity.upper}] < lower ${rb.lower}",
                                rb.lower - activity.upper,
                            )
                        }
                        if (activity.upper < rb.lower) maxViol = maxOf(maxViol, rb.lower - activity.upper)
                    }
                    if (rb.upper.isFinite()) {
                        val slack = absTol + relTol * maxOf(mag, abs(rb.upper))
                        if (activity.lower > rb.upper + slack) {
                            return AmplNlWitnessCheck.Rejected(
                                "row $i activity [${activity.lower}, ${activity.upper}] > upper ${rb.upper}",
                                activity.lower - rb.upper,
                            )
                        }
                        if (activity.lower > rb.upper) maxViol = maxOf(maxViol, activity.lower - rb.upper)
                    }
                }
                is DirectBound.Complementarity -> {
                    val v = values[rb.column]
                    val vb = vBounds?.getOrNull(rb.column) as? DirectBound.Range
                    val atLower = rb.lower && vb != null && vb.lower.isFinite() && abs(v - vb.lower) <= absTol
                    val atUpper = rb.upper && vb != null && vb.upper.isFinite() && abs(v - vb.upper) <= absTol
                    val actLo = activity.lower
                    val actHi = activity.upper
                    val ok = when {
                        rb.lower && rb.upper -> (atLower && actHi >= -absTol) || (atUpper && actLo <= absTol) ||
                            (actLo <= absTol && actHi >= -absTol)
                        rb.lower -> (atLower && actHi >= -absTol) || (actLo <= absTol && actHi >= -absTol)
                        rb.upper -> (atUpper && actLo <= absTol) || (actLo <= absTol && actHi >= -absTol)
                        else -> true
                    }
                    if (!ok) {
                        return AmplNlWitnessCheck.Rejected("complementarity row $i violated", Double.POSITIVE_INFINITY)
                    }
                }
            }
        }

        // 4. Check logical constraints L_k.
        for (k in 0 until header.logicalRows) {
            val expr = logicals[k] ?: continue
            val res = evalCondition(expr, coordBoxes, coordNegZero, absTol)
                ?: return AmplNlWitnessCheck.Rejected("logical constraint L$k is undefined", Double.POSITIVE_INFINITY)
            if (!res) {
                return AmplNlWitnessCheck.Rejected("logical constraint L$k evaluated to false", Double.POSITIVE_INFINITY)
            }
        }

        // 5. Evaluate objective O_0 + G_0 directly.
        val objVal = if (header.objectives > 0 && objectiveExpr != null) {
            val res = evalExpr(objectiveExpr, coordBoxes, coordNegZero)
                ?: return AmplNlWitnessCheck.Rejected("objective is undefined at point", Double.POSITIVE_INFINITY)
            var box = res.box
            for ((col, c) in gradient) {
                if (c != 0.0) box = box.plusOutward(RealBox.point(c).timesOutward(coordBoxes[col]))
            }
            if (box.isEmpty || !box.isBounded) {
                return AmplNlWitnessCheck.Rejected("objective is non-finite", Double.POSITIVE_INFINITY)
            }
            box.midpoint()
        } else null

        return AmplNlWitnessCheck.Accepted(objVal, maxViol)
    }

    private sealed interface DirectBound {
        data class Range(val lower: Double, val upper: Double) : DirectBound
        data class Complementarity(val column: Int, val lower: Boolean, val upper: Boolean) : DirectBound
    }

    private class DirectCommon(val linear: List<Pair<Int, Double>>, val expr: DirectExpr)

    private sealed interface DirectExpr {
        data class Const(val value: Double, val negZero: Boolean) : DirectExpr
        data class Var(val index: Int) : DirectExpr
        data class Op(val opcode: Int, val args: List<DirectExpr>) : DirectExpr
        data class Piecewise(val slopes: DoubleArray, val breaks: DoubleArray, val operand: DirectExpr) : DirectExpr
    }

    private data class DirectVal(val box: RealBox, val negativeZero: Boolean = false)

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun parseExpr(records: NlRecords): DirectExpr? {
        val line = records.read("NL expression", NlRecordKind.EXPRESSION)
        return when (line.tag) {
            'n' -> {
                val d = line.taggedFraction(exact = false).toDouble()
                DirectExpr.Const(d, d == 0.0 && line.taggedNegative())
            }
            'v' -> DirectExpr.Var(line.fields.first().substring(1).toInt())
            'o' -> {
                val opcode = line.fields.first().substring(1).toIntOrNull() ?: return null
                if (opcode == 64) {
                    val count = records.read("piecewise count", NlRecordKind.WORD).count(0)
                    val slopes = DoubleArray(count)
                    val breaks = DoubleArray(count - 1)
                    for (i in 0 until count - 1) {
                        val s = records.read("pl slope", NlRecordKind.EXPRESSION)
                        val b = records.read("pl break", NlRecordKind.EXPRESSION)
                        slopes[i] = s.taggedFraction(false).toDouble()
                        breaks[i] = b.taggedFraction(false).toDouble()
                    }
                    val lastSlope = records.read("pl last slope", NlRecordKind.EXPRESSION)
                    slopes[count - 1] = lastSlope.taggedFraction(false).toDouble()
                    val op = parseExpr(records) ?: return null
                    return DirectExpr.Piecewise(slopes, breaks, op)
                }
                val arity = when (opcode) {
                    13, 15, 16, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 82, 85 -> 1
                    0, 1, 2, 3, 5, 6, 20, 21, 22, 23, 24, 28, 29, 30, 48 -> 2
                    35 -> 3
                    11, 12, 54, 59, 60, 70, 71, 74 -> records.read("variadic arity", NlRecordKind.WORD).count(0)
                    else -> return null
                }
                val args = ArrayList<DirectExpr>(arity)
                repeat(arity) { args.add(parseExpr(records) ?: return null) }
                DirectExpr.Op(opcode, args)
            }
            else -> null
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun evalExpr(expr: DirectExpr, coords: Array<RealBox>, negZero: BooleanArray): DirectVal? = when (expr) {
        is DirectExpr.Const -> DirectVal(RealBox.point(expr.value), expr.negZero)
        is DirectExpr.Var -> DirectVal(coords[expr.index], negZero[expr.index])
        is DirectExpr.Piecewise -> {
            val xVal = evalExpr(expr.operand, coords, negZero) ?: return null
            val x = xVal.box.midpoint()
            var acc = expr.slopes[0] * x
            for (i in expr.breaks.indices) {
                val bp = expr.breaks[i]
                val ds = expr.slopes[i + 1] - expr.slopes[i]
                val hinge = maxOf(x - bp, 0.0) - maxOf(-bp, 0.0)
                acc += ds * hinge
            }
            DirectVal(RealBox.point(acc))
        }
        is DirectExpr.Op -> when (expr.opcode) {
            0, 54 -> {
                var acc = RealBox.ZERO
                for (a in expr.args) {
                    val v = evalExpr(a, coords, negZero) ?: return null
                    acc = acc.plusOutward(v.box)
                }
                DirectVal(acc)
            }
            1 -> {
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                DirectVal(a.box.minusOutward(b.box))
            }
            2 -> {
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                DirectVal(a.box.timesOutward(b.box))
            }
            3 -> {
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                val q = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Quotient, listOf(a.box, b.box))
                if (q.isEmpty) null else DirectVal(q)
            }
            5 -> {
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                val p = if (b.box.isPoint && b.box.lower == b.box.lower.toInt().toDouble()) {
                    NonlinearFunctionTable.forwardNumerical(NonlinearOperator.IntPower(b.box.lower.toInt()), listOf(a.box))
                } else {
                    NonlinearFunctionTable.forwardNumerical(NonlinearOperator.VariablePower, listOf(a.box, b.box))
                }
                if (p.isEmpty) null else DirectVal(p)
            }
            6 -> {
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                val diff = a.box.minusOutward(b.box)
                DirectVal(RealBox(maxOf(0.0, diff.lower), maxOf(0.0, diff.upper)))
            }
            11 -> {
                val vals = expr.args.map { (evalExpr(it, coords, negZero) ?: return null).box }
                DirectVal(NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Minimum(vals.size), vals))
            }
            12 -> {
                val vals = expr.args.map { (evalExpr(it, coords, negZero) ?: return null).box }
                DirectVal(NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Maximum(vals.size), vals))
            }
            13 -> {
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                DirectVal(RealBox(kotlin.math.floor(a.box.lower), kotlin.math.floor(a.box.upper)))
            }
            15 -> {
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                DirectVal(NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Abs, listOf(a.box)))
            }
            16 -> {
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                DirectVal(a.box.negate(), a.box.isPoint && a.box.lower == 0.0 && !a.negativeZero)
            }
            35 -> {
                val cond = evalCondition(expr.args[0], coords, negZero, 1e-7) ?: return null
                evalExpr(if (cond) expr.args[1] else expr.args[2], coords, negZero)
            }
            37 -> evalUnary(NonlinearOperator.Tanh, expr.args[0], coords, negZero)
            38 -> evalUnary(NonlinearOperator.Tan, expr.args[0], coords, negZero)
            39 -> evalUnary(NonlinearOperator.Sqrt, expr.args[0], coords, negZero)
            40 -> evalUnary(NonlinearOperator.Sinh, expr.args[0], coords, negZero)
            41 -> evalUnary(NonlinearOperator.Sin, expr.args[0], coords, negZero)
            42 -> evalUnary(NonlinearOperator.LogBase(BigFraction.ofLong(10L)), expr.args[0], coords, negZero)
            43 -> evalUnary(NonlinearOperator.Log, expr.args[0], coords, negZero)
            44 -> evalUnary(NonlinearOperator.Exp, expr.args[0], coords, negZero)
            45 -> evalUnary(NonlinearOperator.Cosh, expr.args[0], coords, negZero)
            46 -> evalUnary(NonlinearOperator.Cos, expr.args[0], coords, negZero)
            47 -> evalUnary(NonlinearOperator.Atanh, expr.args[0], coords, negZero)
            48 -> {
                val y = evalExpr(expr.args[0], coords, negZero) ?: return null
                val x = evalExpr(expr.args[1], coords, negZero) ?: return null
                val op = NonlinearOperator.Atan2(negativeZeroOrdinate = y.negativeZero, negativeZeroAbscissa = x.negativeZero)
                val img = NonlinearFunctionTable.forwardNumerical(op, listOf(y.box, x.box))
                if (img.isEmpty) null else DirectVal(img)
            }
            49 -> evalUnary(NonlinearOperator.Atan, expr.args[0], coords, negZero)
            50 -> evalUnary(NonlinearOperator.Asinh, expr.args[0], coords, negZero)
            51 -> evalUnary(NonlinearOperator.Asin, expr.args[0], coords, negZero)
            52 -> evalUnary(NonlinearOperator.Acosh, expr.args[0], coords, negZero)
            53 -> evalUnary(NonlinearOperator.Acos, expr.args[0], coords, negZero)
            59 -> {
                var count = 0.0
                for (a in expr.args) {
                    val c = evalCondition(a, coords, negZero, 1e-7) ?: return null
                    if (c) count += 1.0
                }
                DirectVal(RealBox.point(count))
            }
            60 -> {
                val target = evalExpr(expr.args[0], coords, negZero) ?: return null
                var count = 0.0
                for (i in 1 until expr.args.size) {
                    val v = evalExpr(expr.args[i], coords, negZero) ?: return null
                    val diff = v.box.minusOutward(target.box)
                    if (diff.lower <= 1e-7 && diff.upper >= -1e-7) count += 1.0
                }
                DirectVal(RealBox.point(count))
            }
            82 -> evalUnary(NonlinearOperator.Square, expr.args[0], coords, negZero)
            85 -> evalUnary(NonlinearOperator.Logistic, expr.args[0], coords, negZero)
            else -> null
        }
    }

    private fun evalUnary(
        op: NonlinearOperator,
        arg: DirectExpr,
        coords: Array<RealBox>,
        negZero: BooleanArray,
    ): DirectVal? {
        val v = evalExpr(arg, coords, negZero) ?: return null
        val img = NonlinearFunctionTable.forwardNumerical(op, listOf(v.box))
        return if (img.isEmpty || !img.isBounded) null else DirectVal(img)
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun evalCondition(
        expr: DirectExpr,
        coords: Array<RealBox>,
        negZero: BooleanArray,
        tol: Double,
    ): Boolean? = when (expr) {
        is DirectExpr.Const -> expr.value != 0.0
        is DirectExpr.Var -> coords[expr.index].let { it.lower > 0.0 || it.upper < 0.0 }
        is DirectExpr.Piecewise -> evalExpr(expr, coords, negZero)?.box?.let { it.lower > 0.0 || it.upper < 0.0 }
        is DirectExpr.Op -> when (expr.opcode) {
            20 -> {
                val a = evalCondition(expr.args[0], coords, negZero, tol) ?: return null
                val b = evalCondition(expr.args[1], coords, negZero, tol) ?: return null
                a || b
            }
            21 -> {
                val a = evalCondition(expr.args[0], coords, negZero, tol) ?: return null
                val b = evalCondition(expr.args[1], coords, negZero, tol) ?: return null
                a && b
            }
            22 -> { // <
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                a.box.lower < b.box.upper
            }
            23 -> { // <=
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                a.box.lower <= outwardAddUpper(b.box.upper, tol)
            }
            24 -> { // ==
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                val diff = a.box.minusOutward(b.box)
                diff.lower <= tol && diff.upper >= -tol
            }
            28 -> { // >=
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                a.box.upper >= outwardAddLower(b.box.lower, -tol)
            }
            29 -> { // >
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                a.box.upper > b.box.lower
            }
            30 -> { // !=
                val a = evalExpr(expr.args[0], coords, negZero) ?: return null
                val b = evalExpr(expr.args[1], coords, negZero) ?: return null
                val diff = a.box.minusOutward(b.box)
                diff.lower > 0.0 || diff.upper < 0.0
            }
            34 -> evalCondition(expr.args[0], coords, negZero, tol)?.not()
            70 -> expr.args.all { evalCondition(it, coords, negZero, tol) ?: return null }
            71 -> expr.args.any { evalCondition(it, coords, negZero, tol) ?: return null }
            74 -> {
                val vals = expr.args.map { (evalExpr(it, coords, negZero) ?: return null).box }
                for (i in vals.indices) {
                    for (j in i + 1 until vals.size) {
                        val diff = vals[i].minusOutward(vals[j])
                        if (diff.lower <= 0.0 && diff.upper >= 0.0) return false
                    }
                }
                true
            }
            else -> evalExpr(expr, coords, negZero)?.box?.let { it.lower > 0.0 || it.upper < 0.0 }
        }
    }
}

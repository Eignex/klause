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
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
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
            repeat(count) { index ->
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
                if (!isRow && index in header.binaryColumns && bound is DirectBound.Range) {
                    list.add(DirectBound.Range(maxOf(0.0, bound.lower), minOf(1.0, bound.upper)))
                } else {
                    list.add(bound)
                }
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
                    val expr =
                        parseExpr(records) ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in V$idx")
                    commonExprs[idx] = DirectCommon(linear, expr)
                }
                'C' -> {
                    val idx = rec.recordIndex(header.rows)
                    bodies[idx] =
                        parseExpr(records) ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in C$idx")
                }
                'O' -> {
                    rec.recordIndex(header.objectives)
                    objectiveExpr =
                        parseExpr(records) ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in O")
                }
                'L' -> {
                    val idx = rec.recordIndex(header.logicalRows)
                    logicals[idx] =
                        parseExpr(records) ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in L$idx")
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
                val nearest = if (j in header.binaryColumns) round(v).coerceIn(0.0, 1.0) else round(v)
                val dist = abs(v - nearest)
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

        // A free row imposes no domain restrictions, including through its common expressions.
        val rBounds = rowBounds.orEmpty()
        if (rBounds.size != header.rows) return AmplNlWitnessCheck.Unsupported("missing or invalid row bounds")
        val required = BooleanArray(header.commonExpressions)
        if (required.isNotEmpty()) {
            fun mark(index: Int) {
                if (index in header.variables until commonLimit) required[index - header.variables] = true
            }
            for ((i, body) in bodies) {
                if (!rBounds[i].isFree) body.visitVariables(::mark)
            }
            for (expr in logicals.values) expr.visitVariables(::mark)
            objectiveExpr?.visitVariables(::mark)
            // Definitions refer to earlier coordinates, so one reverse pass includes transitive uses.
            for (idx in commonLimit - 1 downTo header.variables) {
                if (!required[idx - header.variables]) continue
                val def = commonExprs[idx] ?: continue
                def.expr.visitVariables(::mark)
                for ((col, coefficient) in def.linear) if (coefficient != 0.0) mark(col)
            }
        }

        // 2. Evaluate common expressions in ascending index order.
        val coordBoxes = Array(commonLimit) { idx ->
            if (idx < header.variables) RealBox.point(values[idx]) else RealBox.EMPTY
        }
        val coordExact = Array<BigFraction?>(commonLimit) { idx ->
            if (idx < header.variables) BigFraction.ofDouble(values[idx])?.bounded() else null
        }
        val coordNegZero = Array<Boolean?>(commonLimit) { idx ->
            idx < header.variables && values[idx].toRawBits() == Long.MIN_VALUE
        }
        for (idx in header.variables until commonLimit) {
            if (!required[idx - header.variables]) continue
            val def = commonExprs[idx] ?: continue
            val eval = when (val res = evalExpr(def.expr, coordBoxes, coordExact, coordNegZero, absTol)) {
                is EvalResult.Value -> res.value
                EvalResult.Indeterminate -> return AmplNlWitnessCheck.Unsupported(
                    "common expression V$idx is indeterminate under outward enclosures",
                )
                EvalResult.Undefined -> return AmplNlWitnessCheck.Rejected(
                    "common expression V$idx is undefined at point",
                    Double.POSITIVE_INFINITY,
                )
            }
            var box = eval.box
            var exact = eval.exact
            for ((col, c) in def.linear) {
                if (c != 0.0) {
                    box = box.plusOutward(RealBox.point(c).timesOutward(coordBoxes[col]))
                    exact = exactAdd(exact, exactMul(BigFraction.ofDouble(c), coordExact[col]))
                }
            }
            if (box.isEmpty || !box.isBounded) {
                return AmplNlWitnessCheck.Rejected("common expression V$idx is non-finite", Double.POSITIVE_INFINITY)
            }
            coordBoxes[idx] = box
            coordExact[idx] = exact
            coordNegZero[idx] = if (def.linear.isEmpty()) {
                eval.negativeZero
            } else {
                val mayZero = exact?.isZero ?: (box.lower <= 0.0 && box.upper >= 0.0)
                if (mayZero) null else false
            }
        }

        // 3. Check algebraic rows C_i + J_i against r_i.
        val absTolFrac = BigFraction.ofDouble(absTol) ?: BigFraction.ZERO
        val relTolFrac = BigFraction.ofDouble(relTol) ?: BigFraction.ZERO
        for (i in 0 until header.rows) {
            val rb = rBounds[i]
            if (rb.isFree) continue
            val body = bodies[i]
            val bodyVal = if (body != null) {
                when (val res = evalExpr(body, coordBoxes, coordExact, coordNegZero, absTol)) {
                    is EvalResult.Value -> res.value
                    EvalResult.Indeterminate -> return AmplNlWitnessCheck.Unsupported(
                        "row C$i is indeterminate under outward enclosures",
                    )
                    EvalResult.Undefined -> return AmplNlWitnessCheck.Rejected(
                        "row C$i is undefined at point",
                        Double.POSITIVE_INFINITY,
                    )
                }
            } else DirectVal(RealBox.ZERO, BigFraction.ZERO)
            var activity = bodyVal.box
            var exactAct = bodyVal.exact
            for ((col, c) in jacobian[i].orEmpty()) {
                if (c != 0.0) {
                    activity = activity.plusOutward(RealBox.point(c).timesOutward(coordBoxes[col]))
                    exactAct = exactAdd(exactAct, exactMul(BigFraction.ofDouble(c), coordExact[col]))
                }
            }
            if (activity.isEmpty || !activity.isBounded) {
                return AmplNlWitnessCheck.Rejected("row C$i is non-finite", Double.POSITIVE_INFINITY)
            }
            when (rb) {
                is DirectBound.Range -> {
                    val rangeRes = checkAlgebraicRange(
                        i,
                        activity,
                        exactAct,
                        rb,
                        absTol,
                        relTol,
                        absTolFrac,
                        relTolFrac,
                    )
                    if (rangeRes.failure != null) return rangeRes.failure
                    maxViol = maxOf(maxViol, rangeRes.violation)
                }
                is DirectBound.Complementarity -> {
                    val v = values[rb.column]
                    val vb = vBounds?.getOrNull(rb.column) as? DirectBound.Range
                    val atLower = rb.lower && vb != null && vb.lower.isFinite() && abs(v - vb.lower) <= absTol
                    val atUpper = rb.upper && vb != null && vb.upper.isFinite() && abs(v - vb.upper) <= absTol
                    val zeroVal = DirectVal(RealBox.ZERO, BigFraction.ZERO)
                    val actVal = DirectVal(activity, exactAct)
                    val actNonneg = compareLe(zeroVal, actVal, absTol)
                    val actNonpos = compareLe(actVal, zeroVal, absTol)
                    val actZero = kleeneAnd(actNonneg, actNonpos)
                    val compTruth = when {
                        rb.lower && rb.upper -> kleeneOr(
                            kleeneOr(
                                if (atLower) actNonneg else CondTruth.FALSE,
                                if (atUpper) actNonpos else CondTruth.FALSE,
                            ),
                            actZero,
                        )
                        rb.lower -> kleeneOr(if (atLower) actNonneg else CondTruth.FALSE, actZero)
                        rb.upper -> kleeneOr(if (atUpper) actNonpos else CondTruth.FALSE, actZero)
                        else -> actZero
                    }
                    when (compTruth) {
                        CondTruth.TRUE -> Unit
                        CondTruth.FALSE, CondTruth.UNDEFINED -> return AmplNlWitnessCheck.Rejected(
                            "complementarity row $i violated",
                            Double.POSITIVE_INFINITY,
                        )
                        CondTruth.INDETERMINATE -> return AmplNlWitnessCheck.Unsupported(
                            "complementarity row $i is indeterminate under outward enclosures",
                        )
                    }
                }
            }
        }

        // 4. Check logical constraints L_k without feasibility slack.
        for (k in 0 until header.logicalRows) {
            val expr = logicals[k] ?: continue
            when (evalCondition(expr, coordBoxes, coordExact, coordNegZero, 0.0)) {
                CondTruth.TRUE -> Unit
                CondTruth.FALSE -> return AmplNlWitnessCheck.Rejected(
                    "logical constraint L$k evaluated to false",
                    Double.POSITIVE_INFINITY,
                )
                CondTruth.UNDEFINED -> return AmplNlWitnessCheck.Rejected(
                    "logical constraint L$k is undefined",
                    Double.POSITIVE_INFINITY,
                )
                CondTruth.INDETERMINATE -> return AmplNlWitnessCheck.Unsupported(
                    "logical constraint L$k is indeterminate under outward enclosures",
                )
            }
        }

        // 5. Evaluate objective O_0 + G_0 directly.
        val objVal = if (header.objectives > 0 && objectiveExpr != null) {
            val res = when (val ev = evalExpr(objectiveExpr, coordBoxes, coordExact, coordNegZero, absTol)) {
                is EvalResult.Value -> ev.value
                EvalResult.Indeterminate -> return AmplNlWitnessCheck.Unsupported(
                    "objective is indeterminate under outward enclosures",
                )
                EvalResult.Undefined -> return AmplNlWitnessCheck.Rejected(
                    "objective is undefined at point",
                    Double.POSITIVE_INFINITY,
                )
            }
            var box = res.box
            var exactObj = res.exact
            for ((col, c) in gradient) {
                if (c != 0.0) {
                    box = box.plusOutward(RealBox.point(c).timesOutward(coordBoxes[col]))
                    exactObj = exactAdd(exactObj, exactMul(BigFraction.ofDouble(c), coordExact[col]))
                }
            }
            if (box.isEmpty || !box.isBounded) {
                return AmplNlWitnessCheck.Rejected("objective is non-finite", Double.POSITIVE_INFINITY)
            }
            if (exactObj != null) {
                val exactDouble = exactObj.toDouble()
                if (!exactDouble.isFinite()) {
                    return AmplNlWitnessCheck.Rejected("objective is non-finite", Double.POSITIVE_INFINITY)
                }
                exactDouble
            } else {
                val objMag = maxOf(abs(box.lower), abs(box.upper))
                val allowedWidth = 2.0 * maxOf(absTol, relTol * objMag, 1e-12 * maxOf(1.0, objMag))
                if (box.width > allowedWidth) {
                    return AmplNlWitnessCheck.Unsupported(
                        "objective enclosure [${box.lower}, ${box.upper}] is too wide to report reliably",
                    )
                }
                box.midpoint()
            }
        } else null

        return AmplNlWitnessCheck.Accepted(objVal, maxViol)
    }

    private data class RangeCheckResult(val failure: AmplNlWitnessCheck?, val violation: Double)

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    private fun checkAlgebraicRange(
        rowIndex: Int,
        activity: RealBox,
        exactAct: BigFraction?,
        rb: DirectBound.Range,
        absTol: Double,
        relTol: Double,
        absTolFrac: BigFraction,
        relTolFrac: BigFraction,
    ): RangeCheckResult {
        var viol = 0.0
        val mag = maxOf(abs(activity.lower), abs(activity.upper))
        if (rb.lower.isFinite()) {
            val loFrac = BigFraction.ofDouble(rb.lower)
            if (exactAct != null && loFrac != null) {
                val actMag = if (exactAct.signum() < 0) exactAct.negated() else exactAct
                val loMag = if (loFrac.signum() < 0) loFrac.negated() else loFrac
                val scale = if (actMag >= loMag) actMag else loMag
                val slackFrac = absTolFrac + relTolFrac * scale
                if (exactAct < loFrac - slackFrac) {
                    val diff = (loFrac - exactAct).toDouble()
                    return RangeCheckResult(
                        AmplNlWitnessCheck.Rejected("row $rowIndex activity $exactAct < lower ${rb.lower}", diff),
                        diff,
                    )
                }
                if (exactAct < loFrac) viol = maxOf(viol, (loFrac - exactAct).toDouble())
            } else {
                val slack = absTol + relTol * maxOf(mag, abs(rb.lower))
                val limit = outwardAddLower(rb.lower, -slack)
                if (activity.upper < limit) {
                    val diff = rb.lower - activity.upper
                    return RangeCheckResult(
                        AmplNlWitnessCheck.Rejected(
                            "row $rowIndex activity [${activity.lower}, ${activity.upper}] < lower ${rb.lower}",
                            diff,
                        ),
                        diff,
                    )
                }
                if (activity.lower < limit) {
                    return RangeCheckResult(
                        AmplNlWitnessCheck.Unsupported(
                            "row $rowIndex lower bound is indeterminate under outward enclosures",
                        ),
                        0.0,
                    )
                }
                if (activity.lower < rb.lower) viol = maxOf(viol, rb.lower - activity.lower)
            }
        }
        if (rb.upper.isFinite()) {
            val hiFrac = BigFraction.ofDouble(rb.upper)
            if (exactAct != null && hiFrac != null) {
                val actMag = if (exactAct.signum() < 0) exactAct.negated() else exactAct
                val hiMag = if (hiFrac.signum() < 0) hiFrac.negated() else hiFrac
                val scale = if (actMag >= hiMag) actMag else hiMag
                val slackFrac = absTolFrac + relTolFrac * scale
                if (exactAct > hiFrac + slackFrac) {
                    val diff = (exactAct - hiFrac).toDouble()
                    return RangeCheckResult(
                        AmplNlWitnessCheck.Rejected("row $rowIndex activity $exactAct > upper ${rb.upper}", diff),
                        diff,
                    )
                }
                if (exactAct > hiFrac) viol = maxOf(viol, (exactAct - hiFrac).toDouble())
            } else {
                val slack = absTol + relTol * maxOf(mag, abs(rb.upper))
                val limit = outwardAddUpper(rb.upper, slack)
                if (activity.lower > limit) {
                    val diff = activity.lower - rb.upper
                    return RangeCheckResult(
                        AmplNlWitnessCheck.Rejected(
                            "row $rowIndex activity [${activity.lower}, ${activity.upper}] > upper ${rb.upper}",
                            diff,
                        ),
                        diff,
                    )
                }
                if (activity.upper > limit) {
                    return RangeCheckResult(
                        AmplNlWitnessCheck.Unsupported(
                            "row $rowIndex upper bound is indeterminate under outward enclosures",
                        ),
                        0.0,
                    )
                }
                if (activity.upper > rb.upper) viol = maxOf(viol, activity.upper - rb.upper)
            }
        }
        return RangeCheckResult(null, viol)
    }

    private sealed interface DirectBound {
        val isFree: Boolean
            get() = this is Range && lower == Double.NEGATIVE_INFINITY && upper == Double.POSITIVE_INFINITY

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

    private fun DirectExpr.visitVariables(visit: (Int) -> Unit) {
        when (this) {
            is DirectExpr.Const -> Unit
            is DirectExpr.Var -> visit(index)
            is DirectExpr.Op -> args.forEach { it.visitVariables(visit) }
            is DirectExpr.Piecewise -> operand.visitVariables(visit)
        }
    }

    private data class DirectVal(
        val box: RealBox,
        val exact: BigFraction? = null,
        val negativeZero: Boolean? = false,
    )

    private fun DirectVal.isCertainZero(): Boolean =
        exact?.isZero ?: (box.isPoint && box.lower == 0.0)

    private fun DirectVal.mayBeZero(): Boolean =
        exact?.isZero ?: (box.lower <= 0.0 && box.upper >= 0.0)

    private fun DirectVal.signNegative(): Boolean? = when {
        exact != null -> when {
            exact.signum() < 0 -> true
            exact.signum() > 0 -> false
            else -> negativeZero
        }
        box.upper < 0.0 -> true
        box.lower > 0.0 -> false
        box.isPoint && box.lower == 0.0 -> negativeZero
        else -> null
    }

    private fun DirectVal.negatedZeroSign(): Boolean? = when {
        isCertainZero() -> negativeZero?.not()
        mayBeZero() -> null
        else -> false
    }

    private fun allNegativeZero(signs: List<Boolean?>, resultMayBeZero: Boolean): Boolean? {
        if (!resultMayBeZero) return false
        var allTrue = true
        for (s in signs) {
            if (s == false) return false
            if (s == null) allTrue = false
        }
        return if (allTrue) true else null
    }

    private fun productZeroSign(a: DirectVal, b: DirectVal, resultMayBeZero: Boolean): Boolean? {
        if (!resultMayBeZero) return false
        val sa = a.signNegative()
        val sb = b.signNegative()
        return if (sa != null && sb != null) sa != sb else null
    }

    private sealed interface EvalResult {
        data class Value(val value: DirectVal) : EvalResult
        data object Indeterminate : EvalResult
        data object Undefined : EvalResult
    }

    private enum class CondTruth { TRUE, FALSE, INDETERMINATE, UNDEFINED }

    private fun BigFraction.bounded(): BigFraction? =
        takeIf { num.magnitudeBitLength() <= 4096 && den.magnitudeBitLength() <= 4096 }

    private fun exactAdd(a: BigFraction?, b: BigFraction?): BigFraction? =
        if (a != null && b != null) (a + b).bounded() else null

    private fun exactSub(a: BigFraction?, b: BigFraction?): BigFraction? =
        if (a != null && b != null) (a - b).bounded() else null

    private fun exactMul(a: BigFraction?, b: BigFraction?): BigFraction? =
        if (a != null && b != null) (a * b).bounded() else null

    private fun exactDiv(a: BigFraction?, b: BigFraction?): BigFraction? =
        if (a != null && b != null && !b.isZero) (a * b.reciprocal()).bounded() else null

    private fun exactIntPower(base: BigFraction?, exp: Int): BigFraction? {
        if (base == null || exp < -1024 || exp > 1024) return null
        if (exp == 0) return BigFraction.ONE
        if (exp < 0) {
            if (base.isZero) return null
            return exactIntPower(base.reciprocal(), -exp)
        }
        var res = BigFraction.ONE
        var b = base
        var e = exp
        while (e > 0) {
            if ((e and 1) != 0) res = exactMul(res, b) ?: return null
            e = e ushr 1
            if (e > 0) b = exactMul(b, b) ?: return null
        }
        return res
    }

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
                    13, 15, 16, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 79, 82, 85 -> 1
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

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun evalExpr(
        expr: DirectExpr,
        coords: Array<RealBox>,
        exactCoords: Array<BigFraction?>,
        negZero: Array<Boolean?>,
        tol: Double,
    ): EvalResult = when (expr) {
        is DirectExpr.Const -> EvalResult.Value(
            DirectVal(RealBox.point(expr.value), BigFraction.ofDouble(expr.value)?.bounded(), expr.negZero),
        )
        is DirectExpr.Var -> EvalResult.Value(
            DirectVal(coords[expr.index], exactCoords[expr.index], negZero[expr.index]),
        )
        is DirectExpr.Piecewise -> {
            val xRes = evalExpr(expr.operand, coords, exactCoords, negZero, tol)
            val xVal = (xRes as? EvalResult.Value)?.value ?: return xRes
            var boxAcc = RealBox.point(expr.slopes[0]).timesOutward(xVal.box)
            for (i in expr.breaks.indices) {
                val bp = expr.breaks[i]
                val dsBox = RealBox.point(expr.slopes[i + 1]).minusOutward(RealBox.point(expr.slopes[i]))
                val xMinusBp = xVal.box.minusOutward(RealBox.point(bp))
                val posXMinusBp = RealBox(maxOf(xMinusBp.lower, 0.0), maxOf(xMinusBp.upper, 0.0))
                val zeroShift = RealBox.point(maxOf(-bp, 0.0))
                val hingeBox = posXMinusBp.minusOutward(zeroShift)
                boxAcc = boxAcc.plusOutward(dsBox.timesOutward(hingeBox))
            }
            val exactAcc: BigFraction? = evalPiecewiseExact(expr, xVal.exact)
            val nz = if (exactAcc?.isZero ?: (boxAcc.lower <= 0.0 && boxAcc.upper >= 0.0)) null else false
            EvalResult.Value(DirectVal(boxAcc, exactAcc, nz))
        }
        is DirectExpr.Op -> when (expr.opcode) {
            0, 54 -> {
                var acc = RealBox.ZERO
                var exact: BigFraction? = BigFraction.ZERO
                val signs = ArrayList<Boolean?>(expr.args.size)
                for (a in expr.args) {
                    val r = evalExpr(a, coords, exactCoords, negZero, tol)
                    val v = (r as? EvalResult.Value)?.value ?: return r
                    acc = acc.plusOutward(v.box)
                    exact = exactAdd(exact, v.exact)
                    signs.add(if (v.isCertainZero()) v.negativeZero else if (v.mayBeZero()) null else false)
                }
                val mayZero = exact?.isZero ?: (acc.lower <= 0.0 && acc.upper >= 0.0)
                EvalResult.Value(DirectVal(acc, exact, allNegativeZero(signs, mayZero)))
            }
            1 -> evalBinary(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { a, b ->
                val diff = a.box.minusOutward(b.box)
                val ex = exactSub(a.exact, b.exact)
                val mayZero = ex?.isZero ?: (diff.lower <= 0.0 && diff.upper >= 0.0)
                val aZeroSign = if (a.isCertainZero()) a.negativeZero else if (a.mayBeZero()) null else false
                val nz = allNegativeZero(listOf(aZeroSign, b.negatedZeroSign()), mayZero)
                EvalResult.Value(DirectVal(diff, ex, nz))
            }
            2 -> evalBinary(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { a, b ->
                val prod = a.box.timesOutward(b.box)
                val ex = exactMul(a.exact, b.exact)
                val mayZero = ex?.isZero ?: (prod.lower <= 0.0 && prod.upper >= 0.0)
                EvalResult.Value(DirectVal(prod, ex, productZeroSign(a, b, mayZero)))
            }
            3 -> evalBinary(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { a, b ->
                if (b.exact != null) {
                    if (b.exact.isZero) return@evalBinary EvalResult.Undefined
                } else if (b.box.lower <= 0.0 && b.box.upper >= 0.0) {
                    return@evalBinary if (b.box.isPoint) EvalResult.Undefined else EvalResult.Indeterminate
                }
                val q = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Quotient, listOf(a.box, b.box))
                if (q.isEmpty) {
                    EvalResult.Undefined
                } else if (!q.isBounded) {
                    EvalResult.Indeterminate
                } else {
                    val ex = exactDiv(a.exact, b.exact)
                    val mayZero = ex?.isZero ?: (q.lower <= 0.0 && q.upper >= 0.0)
                    EvalResult.Value(DirectVal(q, ex, productZeroSign(a, b, mayZero)))
                }
            }
            5 -> evalBinary(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { a, b ->
                evalPower(a, b)
            }
            6 -> evalBinary(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { a, b ->
                val diff = a.box.minusOutward(b.box)
                val exDiff = exactSub(a.exact, b.exact)?.let { if (it.signum() > 0) it else BigFraction.ZERO }
                val resBox = RealBox(maxOf(0.0, diff.lower), maxOf(0.0, diff.upper))
                val mayZero = exDiff?.isZero ?: (resBox.lower <= 0.0 && resBox.upper >= 0.0)
                val aZeroSign = if (a.isCertainZero()) a.negativeZero else if (a.mayBeZero()) null else false
                val nz = allNegativeZero(listOf(aZeroSign, b.negatedZeroSign()), mayZero)
                EvalResult.Value(DirectVal(resBox, exDiff, nz))
            }
            11 -> {
                val vals = ArrayList<RealBox>(expr.args.size)
                val items = ArrayList<DirectVal>(expr.args.size)
                var exactMin: BigFraction? = null
                var allExact = true
                for (arg in expr.args) {
                    val r = evalExpr(arg, coords, exactCoords, negZero, tol)
                    val v = (r as? EvalResult.Value)?.value ?: return r
                    vals.add(v.box)
                    items.add(v)
                    if (allExact && v.exact != null) {
                        exactMin = if (exactMin == null || v.exact < exactMin) v.exact else exactMin
                    } else allExact = false
                }
                val resBox = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Minimum(vals.size), vals)
                val ex = if (allExact) exactMin else null
                val nz = extremumZeroSign(items, resBox, ex)
                EvalResult.Value(DirectVal(resBox, ex, nz))
            }
            12 -> {
                val vals = ArrayList<RealBox>(expr.args.size)
                val items = ArrayList<DirectVal>(expr.args.size)
                var exactMax: BigFraction? = null
                var allExact = true
                for (arg in expr.args) {
                    val r = evalExpr(arg, coords, exactCoords, negZero, tol)
                    val v = (r as? EvalResult.Value)?.value ?: return r
                    vals.add(v.box)
                    items.add(v)
                    if (allExact && v.exact != null) {
                        exactMax = if (exactMax == null || v.exact > exactMax) v.exact else exactMax
                    } else allExact = false
                }
                val resBox = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Maximum(vals.size), vals)
                val ex = if (allExact) exactMax else null
                val nz = extremumZeroSign(items, resBox, ex)
                EvalResult.Value(DirectVal(resBox, ex, nz))
            }
            13 -> {
                val r = evalExpr(expr.args[0], coords, exactCoords, negZero, tol)
                val a = (r as? EvalResult.Value)?.value ?: return r
                val ex = a.exact?.let { BigFraction.of(-it.negated().ceilInteger(), BIG_ONE) }
                EvalResult.Value(DirectVal(RealBox(kotlin.math.floor(a.box.lower), kotlin.math.floor(a.box.upper)), ex))
            }
            15 -> {
                val r = evalExpr(expr.args[0], coords, exactCoords, negZero, tol)
                val a = (r as? EvalResult.Value)?.value ?: return r
                val ex = a.exact?.let { if (it.signum() < 0) it.negated() else it }
                val resBox = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Abs, listOf(a.box))
                val nz = if (a.isCertainZero()) a.negativeZero else if (a.mayBeZero()) null else false
                EvalResult.Value(DirectVal(resBox, ex, nz))
            }
            16 -> {
                val r = evalExpr(expr.args[0], coords, exactCoords, negZero, tol)
                val a = (r as? EvalResult.Value)?.value ?: return r
                EvalResult.Value(DirectVal(a.box.negate(), a.exact?.negated(), a.negatedZeroSign()))
            }
            35 -> when (evalCondition(expr.args[0], coords, exactCoords, negZero, 0.0)) {
                CondTruth.TRUE -> evalExpr(expr.args[1], coords, exactCoords, negZero, tol)
                CondTruth.FALSE -> evalExpr(expr.args[2], coords, exactCoords, negZero, tol)
                CondTruth.INDETERMINATE -> EvalResult.Indeterminate
                CondTruth.UNDEFINED -> EvalResult.Undefined
            }
            37 -> evalUnary(NonlinearOperator.Tanh, expr.args[0], coords, exactCoords, negZero, tol)
            38 -> evalUnary(NonlinearOperator.Tan, expr.args[0], coords, exactCoords, negZero, tol)
            39 -> evalUnary(NonlinearOperator.Sqrt, expr.args[0], coords, exactCoords, negZero, tol)
            40 -> evalUnary(NonlinearOperator.Sinh, expr.args[0], coords, exactCoords, negZero, tol)
            41 -> evalUnary(NonlinearOperator.Sin, expr.args[0], coords, exactCoords, negZero, tol)
            42 -> evalUnary(
                NonlinearOperator.LogBase(BigFraction.ofLong(10L)),
                expr.args[0],
                coords,
                exactCoords,
                negZero,
                tol,
            )
            43 -> evalUnary(NonlinearOperator.Log, expr.args[0], coords, exactCoords, negZero, tol)
            44 -> evalUnary(NonlinearOperator.Exp, expr.args[0], coords, exactCoords, negZero, tol)
            45 -> evalUnary(NonlinearOperator.Cosh, expr.args[0], coords, exactCoords, negZero, tol)
            46 -> evalUnary(NonlinearOperator.Cos, expr.args[0], coords, exactCoords, negZero, tol)
            47 -> evalUnary(NonlinearOperator.Atanh, expr.args[0], coords, exactCoords, negZero, tol)
            48 -> evalBinary(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { y, x ->
                val op = NonlinearOperator.Atan2(
                    negativeZeroOrdinate = y.negativeZero,
                    negativeZeroAbscissa = x.negativeZero,
                )
                val img = NonlinearFunctionTable.forwardNumerical(op, listOf(y.box, x.box))
                if (img.isEmpty) EvalResult.Undefined else EvalResult.Value(DirectVal(img))
            }
            49 -> evalUnary(NonlinearOperator.Atan, expr.args[0], coords, exactCoords, negZero, tol)
            50 -> evalUnary(NonlinearOperator.Asinh, expr.args[0], coords, exactCoords, negZero, tol)
            51 -> evalUnary(NonlinearOperator.Asin, expr.args[0], coords, exactCoords, negZero, tol)
            52 -> evalUnary(NonlinearOperator.Acosh, expr.args[0], coords, exactCoords, negZero, tol)
            53 -> evalUnary(NonlinearOperator.Acos, expr.args[0], coords, exactCoords, negZero, tol)
            59 -> {
                var count = 0L
                for (a in expr.args) {
                    when (evalCondition(a, coords, exactCoords, negZero, 0.0)) {
                        CondTruth.TRUE -> count++
                        CondTruth.FALSE -> Unit
                        CondTruth.INDETERMINATE -> return EvalResult.Indeterminate
                        CondTruth.UNDEFINED -> return EvalResult.Undefined
                    }
                }
                EvalResult.Value(DirectVal(RealBox.point(count.toDouble()), BigFraction.ofLong(count)))
            }
            60 -> {
                val tr = evalExpr(expr.args[0], coords, exactCoords, negZero, tol)
                val target = (tr as? EvalResult.Value)?.value ?: return tr
                var count = 0L
                for (i in 1 until expr.args.size) {
                    val vr = evalExpr(expr.args[i], coords, exactCoords, negZero, tol)
                    val v = (vr as? EvalResult.Value)?.value ?: return vr
                    when (compareEq(v, target, 0.0)) {
                        CondTruth.TRUE -> count++
                        CondTruth.FALSE -> Unit
                        CondTruth.INDETERMINATE -> return EvalResult.Indeterminate
                        CondTruth.UNDEFINED -> return EvalResult.Undefined
                    }
                }
                EvalResult.Value(DirectVal(RealBox.point(count.toDouble()), BigFraction.ofLong(count)))
            }
            82 -> {
                val r = evalExpr(expr.args[0], coords, exactCoords, negZero, tol)
                val a = (r as? EvalResult.Value)?.value ?: return r
                val img = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Square, listOf(a.box))
                if (img.isEmpty || !img.isBounded) EvalResult.Undefined
                else EvalResult.Value(DirectVal(img, exactMul(a.exact, a.exact)))
            }
            79, 85 -> evalUnary(NonlinearOperator.Logistic, expr.args[0], coords, exactCoords, negZero, tol)
            else -> EvalResult.Undefined
        }
    }

    @Suppress("ReturnCount")
    private fun evalPiecewiseExact(expr: DirectExpr.Piecewise, xExact: BigFraction?): BigFraction? {
        val xv = xExact ?: return null
        val s0 = BigFraction.ofDouble(expr.slopes[0]) ?: return null
        var acc: BigFraction? = exactMul(s0, xv)
        for (i in expr.breaks.indices) {
            val bp = BigFraction.ofDouble(expr.breaks[i]) ?: return null
            val sCur = BigFraction.ofDouble(expr.slopes[i]) ?: return null
            val sNext = BigFraction.ofDouble(expr.slopes[i + 1]) ?: return null
            val ds = exactSub(sNext, sCur) ?: return null
            val diff = exactSub(xv, bp) ?: return null
            val leftHinge = if (diff.signum() > 0) diff else BigFraction.ZERO
            val negBp = bp.negated()
            val rightHinge = if (negBp.signum() > 0) negBp else BigFraction.ZERO
            val hinge = exactSub(leftHinge, rightHinge) ?: return null
            acc = exactAdd(acc, exactMul(ds, hinge))
            if (acc == null) return null
        }
        return acc
    }

    private inline fun evalBinary(
        left: DirectExpr,
        right: DirectExpr,
        coords: Array<RealBox>,
        exactCoords: Array<BigFraction?>,
        negZero: Array<Boolean?>,
        tol: Double,
        combine: (DirectVal, DirectVal) -> EvalResult,
    ): EvalResult {
        val lr = evalExpr(left, coords, exactCoords, negZero, tol)
        val a = (lr as? EvalResult.Value)?.value ?: return lr
        val rr = evalExpr(right, coords, exactCoords, negZero, tol)
        val b = (rr as? EvalResult.Value)?.value ?: return rr
        return combine(a, b)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun evalPower(a: DirectVal, b: DirectVal): EvalResult {
        val isIntegerExp = when {
            b.exact != null -> b.exact.den == BIG_ONE
            b.box.isPoint && b.box.lower.isFinite() && abs(b.box.lower) <= 9007199254740992.0 ->
                floor(b.box.lower) == b.box.lower
            else -> false
        }
        if (isIntegerExp) {
            val intExp = when {
                b.exact != null -> if (b.exact.num.fitsLong()) {
                    b.exact.num.toLongExact().takeIf { it in Int.MIN_VALUE..Int.MAX_VALUE }?.toInt()
                } else {
                    null
                }
                b.box.lower in Int.MIN_VALUE.toDouble()..Int.MAX_VALUE.toDouble() -> b.box.lower.toInt()
                else -> null
            }
            val expNegative = b.exact?.let { it.signum() < 0 } ?: (b.box.lower < 0.0)
            if (expNegative) {
                if (a.exact != null && a.exact.isZero) return EvalResult.Undefined
                if (a.exact == null && a.box.lower <= 0.0 && a.box.upper >= 0.0) {
                    return if (a.box.isPoint) EvalResult.Undefined else EvalResult.Indeterminate
                }
            }
            if (intExp != null) {
                val p = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.IntPower(intExp), listOf(a.box))
                if (p.isEmpty) return EvalResult.Undefined
                if (!p.isBounded) return EvalResult.Indeterminate
                val ex = exactIntPower(a.exact, intExp)
                val nz = if (intExp > 0 && (intExp and 1) == 1 && a.mayBeZero()) a.negativeZero else false
                return EvalResult.Value(DirectVal(p, ex, nz))
            }
            // Large integer exponent outside Int range: preserve negative-base integer semantics.
            val p = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.VariablePower, listOf(a.box, b.box))
            if (p.isEmpty) return EvalResult.Undefined
            if (!p.isBounded) return EvalResult.Indeterminate
            val exactLarge = if (a.exact != null && b.exact != null) {
                val even = (b.exact.num.toString().last().digitToInt() and 1) == 0
                when {
                    a.exact.isZero -> BigFraction.ZERO
                    a.exact == BigFraction.ONE -> BigFraction.ONE
                    a.exact == BigFraction.MINUS_ONE -> if (even) BigFraction.ONE else BigFraction.MINUS_ONE
                    else -> null
                }
            } else {
                null
            }
            val nz = if (!expNegative && a.mayBeZero()) {
                val odd = b.exact?.let { (it.num.toString().last().digitToInt() and 1) == 1 }
                    ?: (abs(b.box.lower) <= 1e15 && b.box.lower % 2.0 != 0.0)
                if (odd) a.negativeZero else false
            } else {
                false
            }
            return EvalResult.Value(DirectVal(p, exactLarge, nz))
        }
        // Non-integer or non-point exponent: certify base >= 0 (and base > 0 when exponent < 0).
        val expMayBeInteger = b.exact == null && ceil(b.box.lower) <= floor(b.box.upper)
        if (a.exact != null) {
            if (a.exact.signum() < 0) return if (expMayBeInteger) EvalResult.Indeterminate else EvalResult.Undefined
            if (a.exact.isZero) {
                if (b.exact != null && b.exact.signum() < 0) return EvalResult.Undefined
                if (b.exact == null && b.box.upper < 0.0) return EvalResult.Undefined
                if (b.exact == null && b.box.lower < 0.0) return EvalResult.Indeterminate
            }
        } else {
            if (a.box.upper < 0.0) return if (expMayBeInteger) EvalResult.Indeterminate else EvalResult.Undefined
            if (a.box.lower < 0.0) return EvalResult.Indeterminate
            if (a.box.lower == 0.0 && b.box.lower < 0.0) return EvalResult.Indeterminate
        }
        val p = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.VariablePower, listOf(a.box, b.box))
        if (p.isEmpty) return EvalResult.Undefined
        if (!p.isBounded) return EvalResult.Indeterminate
        val nz = if (a.negativeZero == false) false else if (p.lower <= 0.0 && p.upper >= 0.0) null else false
        return EvalResult.Value(DirectVal(p, null, nz))
    }

    private fun extremumZeroSign(
        items: List<DirectVal>,
        resBox: RealBox,
        resExact: BigFraction?,
    ): Boolean? {
        val mayZero = resExact?.isZero ?: (resBox.lower <= 0.0 && resBox.upper >= 0.0)
        if (!mayZero) return false
        var sawTrue = false
        var sawFalse = false
        for (item in items) {
            if (!item.mayBeZero()) continue
            when (item.negativeZero) {
                true -> sawTrue = true
                false -> sawFalse = true
                null -> return null
            }
        }
        return when {
            sawTrue && !sawFalse -> true
            sawFalse && !sawTrue -> false
            else -> null
        }
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun evalUnary(
        op: NonlinearOperator,
        arg: DirectExpr,
        coords: Array<RealBox>,
        exactCoords: Array<BigFraction?>,
        negZero: Array<Boolean?>,
        tol: Double,
    ): EvalResult {
        val r = evalExpr(arg, coords, exactCoords, negZero, tol)
        val v = (r as? EvalResult.Value)?.value ?: return r
        // Certify domain membership before calling the propagation-oriented table, which clips undefined tails.
        val domainError = checkUnaryDomain(op, v)
        if (domainError != null) return domainError
        val img = NonlinearFunctionTable.forwardNumerical(op, listOf(v.box))
        if (img.isEmpty) return EvalResult.Undefined
        if (!img.isBounded) return EvalResult.Indeterminate
        val preservesZeroSign = op == NonlinearOperator.Tanh || op == NonlinearOperator.Tan ||
            op == NonlinearOperator.Sqrt || op == NonlinearOperator.Sinh || op == NonlinearOperator.Sin ||
            op == NonlinearOperator.Atan || op == NonlinearOperator.Asin
        val nz = if (preservesZeroSign && img.lower <= 0.0 && img.upper >= 0.0) {
            if (v.isCertainZero()) v.negativeZero else null
        } else {
            false
        }
        return EvalResult.Value(DirectVal(img, null, nz))
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun checkUnaryDomain(op: NonlinearOperator, v: DirectVal): EvalResult? {
        val ex = v.exact
        return when (op) {
            NonlinearOperator.Sqrt -> when {
                ex != null -> if (ex.signum() < 0) EvalResult.Undefined else null
                v.box.upper < 0.0 -> EvalResult.Undefined
                v.box.lower < 0.0 -> EvalResult.Indeterminate
                else -> null
            }
            NonlinearOperator.Log, is NonlinearOperator.LogBase -> when {
                ex != null -> if (ex.signum() <= 0) EvalResult.Undefined else null
                v.box.upper <= 0.0 -> EvalResult.Undefined
                v.box.lower <= 0.0 -> EvalResult.Indeterminate
                else -> null
            }
            NonlinearOperator.Asin, NonlinearOperator.Acos -> when {
                ex != null -> if (ex < BigFraction.MINUS_ONE || ex > BigFraction.ONE) EvalResult.Undefined else null
                v.box.upper < -1.0 || v.box.lower > 1.0 -> EvalResult.Undefined
                v.box.lower < -1.0 || v.box.upper > 1.0 -> EvalResult.Indeterminate
                else -> null
            }
            NonlinearOperator.Acosh -> when {
                ex != null -> if (ex < BigFraction.ONE) EvalResult.Undefined else null
                v.box.upper < 1.0 -> EvalResult.Undefined
                v.box.lower < 1.0 -> EvalResult.Indeterminate
                else -> null
            }
            NonlinearOperator.Atanh -> when {
                ex != null -> if (ex <= BigFraction.MINUS_ONE || ex >= BigFraction.ONE) EvalResult.Undefined else null
                v.box.upper <= -1.0 || v.box.lower >= 1.0 -> EvalResult.Undefined
                v.box.lower <= -1.0 || v.box.upper >= 1.0 -> EvalResult.Indeterminate
                else -> null
            }
            else -> null
        }
    }

    private fun truthOfValue(v: DirectVal): CondTruth {
        if (v.exact != null) return if (v.exact.isZero) CondTruth.FALSE else CondTruth.TRUE
        return when {
            v.box.lower > 0.0 || v.box.upper < 0.0 -> CondTruth.TRUE
            v.box.isPoint && v.box.lower == 0.0 -> CondTruth.FALSE
            else -> CondTruth.INDETERMINATE
        }
    }

    private fun compareLt(a: DirectVal, b: DirectVal): CondTruth {
        if (a.exact != null && b.exact != null) {
            return if (a.exact < b.exact) CondTruth.TRUE else CondTruth.FALSE
        }
        return when {
            a.box.upper < b.box.lower -> CondTruth.TRUE
            a.box.lower >= b.box.upper -> CondTruth.FALSE
            else -> CondTruth.INDETERMINATE
        }
    }

    private fun compareLe(a: DirectVal, b: DirectVal, tol: Double): CondTruth {
        if (a.exact != null && b.exact != null) {
            val tf = BigFraction.ofDouble(tol) ?: BigFraction.ZERO
            return if (a.exact <= b.exact + tf) CondTruth.TRUE else CondTruth.FALSE
        }
        return when {
            a.box.upper <= outwardAddUpper(b.box.lower, tol) -> CondTruth.TRUE
            a.box.lower > outwardAddUpper(b.box.upper, tol) -> CondTruth.FALSE
            else -> CondTruth.INDETERMINATE
        }
    }

    private fun compareEq(a: DirectVal, b: DirectVal, tol: Double): CondTruth {
        if (a.exact != null && b.exact != null) {
            val tf = BigFraction.ofDouble(tol) ?: BigFraction.ZERO
            val d = a.exact - b.exact
            return if (d >= tf.negated() && d <= tf) CondTruth.TRUE else CondTruth.FALSE
        }
        val diff = a.box.minusOutward(b.box)
        return when {
            diff.lower >= -tol && diff.upper <= tol -> CondTruth.TRUE
            diff.lower > tol || diff.upper < -tol -> CondTruth.FALSE
            else -> CondTruth.INDETERMINATE
        }
    }

    private fun compareNe(a: DirectVal, b: DirectVal): CondTruth {
        if (a.exact != null && b.exact != null) {
            return if (a.exact != b.exact) CondTruth.TRUE else CondTruth.FALSE
        }
        return when {
            a.box.upper < b.box.lower || a.box.lower > b.box.upper -> CondTruth.TRUE
            a.box.isPoint && b.box.isPoint && a.box.lower == b.box.lower -> CondTruth.FALSE
            else -> CondTruth.INDETERMINATE
        }
    }

    private fun kleeneAnd(a: CondTruth, b: CondTruth): CondTruth = when {
        a == CondTruth.UNDEFINED || b == CondTruth.UNDEFINED -> CondTruth.UNDEFINED
        a == CondTruth.FALSE || b == CondTruth.FALSE -> CondTruth.FALSE
        a == CondTruth.INDETERMINATE || b == CondTruth.INDETERMINATE -> CondTruth.INDETERMINATE
        else -> CondTruth.TRUE
    }

    private fun kleeneOr(a: CondTruth, b: CondTruth): CondTruth = when {
        a == CondTruth.UNDEFINED || b == CondTruth.UNDEFINED -> CondTruth.UNDEFINED
        a == CondTruth.TRUE || b == CondTruth.TRUE -> CondTruth.TRUE
        a == CondTruth.INDETERMINATE || b == CondTruth.INDETERMINATE -> CondTruth.INDETERMINATE
        else -> CondTruth.FALSE
    }

    private fun kleeneNot(a: CondTruth): CondTruth = when (a) {
        CondTruth.TRUE -> CondTruth.FALSE
        CondTruth.FALSE -> CondTruth.TRUE
        CondTruth.INDETERMINATE -> CondTruth.INDETERMINATE
        CondTruth.UNDEFINED -> CondTruth.UNDEFINED
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun evalCondition(
        expr: DirectExpr,
        coords: Array<RealBox>,
        exactCoords: Array<BigFraction?>,
        negZero: Array<Boolean?>,
        tol: Double,
    ): CondTruth = when (expr) {
        is DirectExpr.Const -> if (expr.value != 0.0) CondTruth.TRUE else CondTruth.FALSE
        is DirectExpr.Var -> truthOfValue(DirectVal(coords[expr.index], exactCoords[expr.index], negZero[expr.index]))
        is DirectExpr.Piecewise -> when (val r = evalExpr(expr, coords, exactCoords, negZero, tol)) {
            is EvalResult.Value -> truthOfValue(r.value)
            EvalResult.Indeterminate -> CondTruth.INDETERMINATE
            EvalResult.Undefined -> CondTruth.UNDEFINED
        }
        is DirectExpr.Op -> when (expr.opcode) {
            20, 71 -> evalShortCircuitOr(expr.args, coords, exactCoords, negZero, tol)
            21, 70 -> evalShortCircuitAnd(expr.args, coords, exactCoords, negZero, tol)
            22 -> evalCompare(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol, ::compareLt)
            23 -> evalCompare(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { a, b ->
                compareLe(a, b, tol)
            }
            24 -> evalCompare(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { a, b ->
                compareEq(a, b, tol)
            }
            28 -> evalCompare(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { a, b ->
                compareLe(b, a, tol)
            }
            29 -> evalCompare(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol) { a, b -> compareLt(b, a) }
            30 -> evalCompare(expr.args[0], expr.args[1], coords, exactCoords, negZero, tol, ::compareNe)
            34 -> kleeneNot(evalCondition(expr.args[0], coords, exactCoords, negZero, tol))
            74 -> {
                val vals = ArrayList<DirectVal>(expr.args.size)
                for (arg in expr.args) {
                    when (val r = evalExpr(arg, coords, exactCoords, negZero, tol)) {
                        is EvalResult.Value -> vals.add(r.value)
                        EvalResult.Indeterminate -> return CondTruth.INDETERMINATE
                        EvalResult.Undefined -> return CondTruth.UNDEFINED
                    }
                }
                var acc = CondTruth.TRUE
                for (i in vals.indices) {
                    for (j in i + 1 until vals.size) {
                        acc = kleeneAnd(acc, compareNe(vals[i], vals[j]))
                    }
                }
                acc
            }
            else -> when (val r = evalExpr(expr, coords, exactCoords, negZero, tol)) {
                is EvalResult.Value -> truthOfValue(r.value)
                EvalResult.Indeterminate -> CondTruth.INDETERMINATE
                EvalResult.Undefined -> CondTruth.UNDEFINED
            }
        }
    }

    private fun evalShortCircuitOr(
        args: List<DirectExpr>,
        coords: Array<RealBox>,
        exactCoords: Array<BigFraction?>,
        negZero: Array<Boolean?>,
        tol: Double,
    ): CondTruth {
        for (arg in args) {
            when (val r = evalCondition(arg, coords, exactCoords, negZero, tol)) {
                CondTruth.TRUE, CondTruth.UNDEFINED, CondTruth.INDETERMINATE -> return r
                CondTruth.FALSE -> Unit
            }
        }
        return CondTruth.FALSE
    }

    private fun evalShortCircuitAnd(
        args: List<DirectExpr>,
        coords: Array<RealBox>,
        exactCoords: Array<BigFraction?>,
        negZero: Array<Boolean?>,
        tol: Double,
    ): CondTruth {
        for (arg in args) {
            when (val r = evalCondition(arg, coords, exactCoords, negZero, tol)) {
                CondTruth.FALSE, CondTruth.UNDEFINED, CondTruth.INDETERMINATE -> return r
                CondTruth.TRUE -> Unit
            }
        }
        return CondTruth.TRUE
    }

    private inline fun evalCompare(
        left: DirectExpr,
        right: DirectExpr,
        coords: Array<RealBox>,
        exactCoords: Array<BigFraction?>,
        negZero: Array<Boolean?>,
        tol: Double,
        compare: (DirectVal, DirectVal) -> CondTruth,
    ): CondTruth {
        val lr = evalExpr(left, coords, exactCoords, negZero, tol)
        val a = when (lr) {
            is EvalResult.Value -> lr.value
            EvalResult.Indeterminate -> return CondTruth.INDETERMINATE
            EvalResult.Undefined -> return CondTruth.UNDEFINED
        }
        val rr = evalExpr(right, coords, exactCoords, negZero, tol)
        val b = when (rr) {
            is EvalResult.Value -> rr.value
            EvalResult.Indeterminate -> return CondTruth.INDETERMINATE
            EvalResult.Undefined -> return CondTruth.UNDEFINED
        }
        return compare(a, b)
    }
}

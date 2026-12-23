package com.eignex.klause.formats.nl

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.outwardAddLower
import com.eignex.klause.arithmetic.nonlinear.outwardAddUpper
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.lowering.PolynomialQuadraticLifting
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.negate
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.product
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.sum
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.util.io.ByteSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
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
    ): AmplNlWitnessCheck = checkRecords(source.readNlInput(), values, absoluteTolerance, relativeTolerance)

    fun check(
        source: ByteSource,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck =
        checkRecords(NlBytes(source::next).readNlInput(), values, absoluteTolerance, relativeTolerance)

    fun checkBytes(
        bytes: ByteArray,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck = checkRecords(bytes.nlBytes().readNlInput(), values, absoluteTolerance, relativeTolerance)

    fun check(
        text: String,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck = check(StringCharSource(text), values, absoluteTolerance, relativeTolerance)

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun checkRecords(
        input: NlInput,
        values: DoubleArray,
        absTol: Double,
        relTol: Double,
    ): AmplNlWitnessCheck {
        val header = input.header
        val records = input.records
        // As in the reader, zero tolerance reads the written decimals and any other the binary64 numbers they round to.
        val exactLiterals = absTol == 0.0 && relTol == 0.0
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
        val jacobian = HashMap<Int, List<Pair<Int, BigFraction>>>()
        var objectiveExpr: DirectExpr? = null
        var gradient: List<Pair<Int, BigFraction>> = emptyList()
        var rowBounds: List<DirectBound>? = null
        var varBounds: List<DirectBound>? = null
        var hasColumnCounts = false

        fun readTerms(count: Int, allowCommon: Boolean, jacOffsets: Boolean): List<Pair<Int, BigFraction>> =
            records.readTerms(count, header.binary != null, jacOffsets) { term, field ->
                val index = term.index(0, if (allowCommon) commonLimit else header.variables)
                index to term.fraction(field, exactLiterals)
            }

        fun readBoundBlock(count: Int, isRow: Boolean): List<DirectBound> {
            val list = ArrayList<DirectBound>(count)
            repeat(count) { index ->
                val record = records.read("bound", NlRecordKind.BOUND)
                val code = record.count(0)
                if (code == 5 && !isRow) return emptyList()
                val bounds = record.readBounds(code, exactLiterals) ?: return emptyList()
                val pair = bounds.complementarity
                if (pair != null) {
                    list += DirectBound.Complementarity(pair.column, pair.lower, pair.upper)
                } else {
                    list += if (!isRow && index in header.binaryColumns) {
                        DirectBound.Range(
                            bounds.lower?.let { larger(it, BigFraction.ZERO) } ?: BigFraction.ZERO,
                            bounds.upper?.let { smaller(it, BigFraction.ONE) } ?: BigFraction.ONE,
                        )
                    } else {
                        DirectBound.Range(bounds.lower, bounds.upper)
                    }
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
                        parseExpr(records, exactLiterals)
                            ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in V$idx")
                    commonExprs[idx] = DirectCommon(linear, expr)
                }
                'C' -> {
                    val idx = rec.recordIndex(header.rows)
                    bodies[idx] =
                        parseExpr(records, exactLiterals)
                            ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in C$idx")
                }
                'O' -> {
                    rec.recordIndex(header.objectives)
                    objectiveExpr =
                        parseExpr(records, exactLiterals)
                            ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in O")
                }
                'L' -> {
                    val idx = rec.recordIndex(header.logicalRows)
                    logicals[idx] =
                        parseExpr(records, exactLiterals)
                            ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in L$idx")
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
                'k', 'K' -> {
                    hasColumnCounts = true
                    records.skipColumnCounts(rec, header)
                }
                'x', 'd' -> records.skipGuess(rec, header, exactLiterals)
                'S' -> {
                    if (!rec.isAdvisorySuffix()) {
                        return AmplNlWitnessCheck.Unsupported("unsupported NL suffix '${rec.fields[2]}'")
                    }
                    records.skipSuffix(rec, header, exactLiterals)
                }
                'F' -> return AmplNlWitnessCheck.Unsupported("external NL functions are not supported")
                else -> return AmplNlWitnessCheck.Unsupported("unsupported NL section '${rec.tag}'")
            }
        }

        // 1. Check variable integrality and declared variable bounds.
        val tolerance = DirectTolerance(absTol, relTol)
        var maxViol = 0.0
        val vBounds = varBounds
        for (j in 0 until header.variables) {
            val v = values[j]
            if (header.isInteger(j)) {
                val nearest = if (j in header.binaryColumns) round(v).coerceIn(0.0, 1.0) else round(v)
                if (v != nearest) {
                    return AmplNlWitnessCheck.Rejected(
                        "integer variable x$j = $v violates integrality",
                        abs(v - nearest),
                    )
                }
            }
            val b = vBounds?.getOrNull(j) as? DirectBound.Range ?: continue
            val exact = checkNotNull(BigFraction.ofDouble(v))
            b.lower?.let { lower ->
                val miss = lower - exact
                if (miss > tolerance.slack(lower)) {
                    return AmplNlWitnessCheck.Rejected("x$j = $v < lower bound ${lower.toDouble()}", miss.toDouble())
                }
                maxViol = maxOf(maxViol, miss.toDouble())
            }
            b.upper?.let { upper ->
                val miss = exact - upper
                if (miss > tolerance.slack(upper)) {
                    return AmplNlWitnessCheck.Rejected("x$j = $v > upper bound ${upper.toDouble()}", miss.toDouble())
                }
                maxViol = maxOf(maxViol, miss.toDouble())
            }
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
                for ((col, coefficient) in def.linear) if (!coefficient.isZero) mark(col)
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
                if (!c.isZero) {
                    box = box.plusOutward(enclosure(c).timesOutward(coordBoxes[col]))
                    exact = exactAdd(exact, exactMul(c, coordExact[col]))
                }
            }
            if (exact == null && !box.isBounded) {
                return AmplNlWitnessCheck.Unsupported("common expression V$idx has no finite enclosure")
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
        fun evaluate(expr: DirectExpr): DirectVal? =
            (evalExpr(expr, coordBoxes, coordExact, coordNegZero, absTol) as? EvalResult.Value)?.value
        // The forms only size the slack, which zero tolerance does not have.
        val forms = if (exactLiterals) null else DirectRowForms(commonLimit, ::evaluate)
        try {
            for (idx in header.variables until commonLimit) {
                if (required[idx - header.variables]) commonExprs[idx]?.let { forms?.define(idx, it) }
            }
            for (i in 0 until header.rows) {
                // A complementarity row carries no scaled slack, and a free row's body is never evaluated.
                if (rBounds[i] is DirectBound.Complementarity) forms?.add(null, emptyList())
                else forms?.add(bodies[i].takeUnless { rBounds[i].isFree }, jacobian[i].orEmpty())
            }
        } catch (declined: PolynomialSourceRepresentationDeclined) {
            return AmplNlWitnessCheck.Unsupported(declined.message ?: "row tolerances cannot be fixed")
        }
        val rowScale = if (tolerance.absolute.isZero) null else forms?.scale()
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
                if (!c.isZero) {
                    activity = activity.plusOutward(enclosure(c).timesOutward(coordBoxes[col]))
                    exactAct = exactAdd(exactAct, exactMul(c, coordExact[col]))
                }
            }
            if (exactAct == null && !activity.isBounded) {
                return AmplNlWitnessCheck.Unsupported("row C$i has no finite enclosure")
            }
            when (rb) {
                is DirectBound.Range -> {
                    val rangeRes = checkAlgebraicRange(
                        i,
                        activity,
                        exactAct,
                        rb,
                        tolerance,
                        absoluteRowSlack(tolerance.absolute, rowScale?.exponent(i) ?: 0),
                        forms?.offset(i) ?: BigFraction.ZERO,
                        if (forms == null || tolerance.relative.isZero) BigFraction.ZERO
                        else forms.magnitude(i),
                    )
                    if (rangeRes.failure != null) return rangeRes.failure
                    maxViol = maxOf(maxViol, rangeRes.violation)
                }
                is DirectBound.Complementarity -> {
                    val v = values[rb.column]
                    val vb = vBounds?.getOrNull(rb.column) as? DirectBound.Range
                    val atLower = rb.lower && vb != null && tolerance.atBound(v, vb.lower)
                    val atUpper = rb.upper && vb != null && tolerance.atBound(v, vb.upper)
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
                if (!c.isZero) {
                    box = box.plusOutward(enclosure(c).timesOutward(coordBoxes[col]))
                    exactObj = exactAdd(exactObj, exactMul(c, coordExact[col]))
                }
            }
            if (exactObj == null && !box.isBounded) {
                return AmplNlWitnessCheck.Unsupported("objective has no finite enclosure")
            }
            if (exactObj != null) {
                val exactDouble = exactObj.toDouble()
                if (!exactDouble.isFinite()) {
                    return AmplNlWitnessCheck.Unsupported("objective is outside the binary64 range")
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

    // Zero tolerance is exact. Otherwise bounds admit `max(absolute, relative * abs(bound))`; a row reads the absolute
    // part at its equilibrated scale and the relative part against its activity as well.
    private class DirectTolerance(absolute: Double, relative: Double) {
        val absolute: BigFraction = BigFraction.ofDouble(absolute) ?: BigFraction.ZERO
        val relative: BigFraction = BigFraction.ofDouble(relative) ?: BigFraction.ZERO

        fun slack(
            bound: BigFraction,
            magnitude: BigFraction = BigFraction.ZERO,
            floor: BigFraction = absolute,
        ): BigFraction {
            val scaled = relative * larger(bound.magnitude(), magnitude)
            return larger(floor, scaled)
        }

        fun atBound(value: Double, bound: BigFraction?): Boolean {
            val point = BigFraction.ofDouble(value) ?: return false
            return bound != null && (point - bound).magnitude() <= slack(bound)
        }
    }

    // Rows as source capture forms them, which is where the contract reads a row's scale, constant and term
    // activities: a term's column decides which coefficients combine or cancel. The shared lifting assigns the columns;
    // every column is still evaluated from the NL expressions. The constant shifts the bounds, so it never widens the
    // relative slack.
    private class DirectRowForms(commonLimit: Int, private val evaluate: (DirectExpr) -> DirectVal?) {
        private val graph = QuadraticSourceBuilder(
            LinearSourceProblem(List(commonLimit) { LinearSourceVariable("x$it", integer = false) }, emptyList()),
        )
        private val lifting = PolynomialQuadraticLifting(graph, ExecutionControl.Never)
        private val rows = ArrayList<LinearSourceRow>()
        private val offsets = ArrayList<BigFraction>()

        // Expression coordinates past the NL file's own map to columns; each function occurrence gets a new one.
        private val columns = HashMap<Int, Int>()
        private var nextCoordinate = commonLimit
        private val functions = HashMap<Int, DirectExpr>()
        private val captured by lazy { graph.finish(rows, objective = null) }
        private val values: List<DirectVal?> by lazy { evaluateColumns() }

        fun define(common: Int, definition: DirectCommon) {
            columns[common] = lifting.coordinate(capture(definition.expr, definition.linear))
        }

        fun add(body: DirectExpr?, linear: List<Pair<Int, BigFraction>>) {
            if (body == null) {
                rows += LinearSourceRow(linear.map(::linearTerm))
                offsets += BigFraction.ZERO
            } else {
                val row = capture(body, linear)
                rows += LinearSourceRow(row.terms(ExecutionControl.Never))
                offsets += row.constant
            }
        }

        fun offset(row: Int): BigFraction = offsets[row]

        fun scale(): ToleranceRowScale =
            checkNotNull(captured.linearized.toleranceRowScale(ExecutionControl.Never))

        // Rounded toward zero where a term has only an enclosure, so the relative slack is never overstated.
        fun magnitude(row: Int): BigFraction {
            var total = BigFraction.ZERO
            for (term in rows[row].termValues) {
                val value = values[term.column] ?: continue
                val least = value.exact?.magnitude()
                    ?: BigFraction.ofDouble(maxOf(value.box.lower, -value.box.upper, 0.0))
                    ?: continue
                total += term.coefficient.fraction().magnitude() * least
            }
            return total
        }

        private fun evaluateColumns(): List<DirectVal?> {
            val definitions = captured.definitions.associateBy { it.result }
            val evaluated = ArrayList<DirectVal?>()
            for (column in captured.linearized.variableValues.indices) {
                evaluated += when (val definition = definitions[column]) {
                    null -> evaluate(functions[column] ?: DirectExpr.Var(column))
                    is QuadraticSourceDefinition.Product ->
                        multiplied(evaluated[definition.left], evaluated[definition.right])
                    is QuadraticSourceDefinition.Affine -> {
                        val constant = definition.constant.fraction()
                        definition.terms.fold<LinearSourceTerm, DirectVal?>(exactly(constant)) { sum, term ->
                            added(sum, multiplied(exactly(term.coefficient.fraction()), evaluated[term.column]))
                        }
                    }
                    else -> null
                }
            }
            return evaluated
        }

        private fun exactly(value: BigFraction): DirectVal = DirectVal(enclosure(value), value.bounded())

        private fun multiplied(left: DirectVal?, right: DirectVal?): DirectVal? =
            if (left == null || right == null) null
            else DirectVal(left.box.timesOutward(right.box), exactMul(left.exact, right.exact))

        private fun added(left: DirectVal?, right: DirectVal?): DirectVal? =
            if (left == null || right == null) null
            else DirectVal(left.box.plusOutward(right.box), exactAdd(left.exact, right.exact))

        private fun linearTerm(term: Pair<Int, BigFraction>): LinearSourceTerm =
            LinearSourceTerm(term.first, SemanticRational.of(term.second.num, term.second.den))

        private fun capture(
            expr: DirectExpr,
            linear: List<Pair<Int, BigFraction>> = emptyList(),
        ): PolynomialQuadraticLifting.Affine =
            lifting.capture(combineNlTerms(expression(expr), linear.map(::linearTerm))) { columns[it] ?: it }

        private fun expression(expr: DirectExpr): PolynomialExpression = when (expr) {
            is DirectExpr.Const -> constant(expr.value)
            is DirectExpr.Var -> PolynomialExpression.Variable(SourceRealId(expr.index))
            is DirectExpr.Piecewise -> piecewise(expr)
            is DirectExpr.Op -> operation(expr)
        }

        private fun operation(expr: DirectExpr.Op): PolynomialExpression {
            val args = expr.args
            return when (expr.opcode) {
                0, 54 -> sum(args.map(::expression))
                1 -> sum(listOf(expression(args[0]), negate(expression(args[1]))))
                2 -> product(listOf(expression(args[0]), expression(args[1])))
                3 -> quotient(expression(args[0]), expression(args[1]), expr)
                5 -> power(expr)
                11, 12 -> if (args.size == 1) expression(args[0]) else function(expr)
                16 -> negate(expression(args[0]))
                35 -> selection(expr)
                39 -> if (fixed(expression(args[0]))?.isZero == true) ZERO else function(expr)
                47 -> {
                    val above = function(DirectExpr.Op(LOG, listOf(DirectExpr.Op(0, listOf(UNIT, args[0])))))
                    val below = function(DirectExpr.Op(LOG, listOf(DirectExpr.Op(1, listOf(UNIT, args[0])))))
                    product(listOf(HALF, sum(listOf(above, negate(below)))))
                }
                48 -> if (isZeroAngle(args[0], args[1])) ZERO else function(expr)
                59 -> sum(args.map { condition ->
                    when (fixedTruth(condition)) {
                        true -> ONE
                        false -> ZERO
                        null -> function(DirectExpr.Op(59, listOf(condition)))
                    }
                })
                60 -> sum(args.drop(1).map { function(DirectExpr.Op(60, listOf(args[0], it))) })
                82 -> raised(expression(args[0]), 2)
                else -> function(expr)
            }
        }

        private fun piecewise(expr: DirectExpr.Piecewise): PolynomialExpression {
            val operand = expression(expr.operand)
            val slopes = expr.slopes
            val terms = arrayListOf(product(listOf(constant(slopes[0]), operand)))
            for (i in expr.breaks.indices) {
                val shift = DirectExpr.Const(expr.breaks[i], negZero = false)
                val hinge = function(DirectExpr.Op(POSITIVE_DIFFERENCE, listOf(expr.operand, shift)))
                val anchored = sum(listOf(hinge, constant(smaller(expr.breaks[i], BigFraction.ZERO))))
                terms += product(listOf(constant(slopes[i + 1] - slopes[i]), anchored))
            }
            return sum(terms)
        }

        private fun quotient(
            numerator: PolynomialExpression,
            denominator: PolynomialExpression,
            written: DirectExpr,
        ): PolynomialExpression {
            val divisor = fixed(denominator)
            return if (divisor == null || divisor.isZero) function(written)
            else product(listOf(numerator, constant(divisor.reciprocal())))
        }

        private fun power(expr: DirectExpr.Op): PolynomialExpression {
            val base = expression(expr.args[0])
            val fixedBase = fixed(base)
            if (fixedBase == BigFraction.ONE) return ONE
            val exponent = fixed(expression(expr.args[1])) ?: return function(expr)
            val degree = exponent.magnitude()
            return when {
                exponent.isZero -> ONE
                fixedBase?.isZero == true -> ZERO
                exponent.isInteger && exponent.signum() > 0 -> raised(base, degree)
                exponent.isInteger -> quotient(ONE, raised(base, degree), expr)
                exponent.signum() > 0 && exponent.denominatorLongOrNull() == 2L ->
                    raised(function(DirectExpr.Op(ROOT, listOf(expr.args[0]))), BigFraction.of(exponent.num, BIG_ONE))
                else -> function(expr)
            }
        }

        private fun raised(base: PolynomialExpression, degree: BigFraction): PolynomialExpression {
            degree.toLongExactOrNull()?.takeIf { it <= Int.MAX_VALUE }?.let { return raised(base, it.toInt()) }
            return degree.num.toString().fold<PolynomialExpression>(ONE) { value, digit ->
                product(listOf(raised(value, 10), raised(base, digit.digitToInt())))
            }
        }

        private fun raised(base: PolynomialExpression, degree: Int): PolynomialExpression {
            val bits = (fixed(base) ?: BigFraction.ONE).maxBitLength() - 1L
            if (bits * degree > MAX_CONSTANT_BITS) {
                throw PolynomialSourceRepresentationDeclined("constant power is too large to fix its row's tolerance")
            }
            return when (degree) {
                0 -> ONE
                1 -> base
                else -> PolynomialExpression.Power(base, degree)
            }
        }

        private fun selection(expr: DirectExpr.Op): PolynomialExpression {
            val (condition, whenTrue, whenFalse) = expr.args
            fixedTruth(condition)?.let { return expression(if (it) whenTrue else whenFalse) }
            val selected = lifting.coordinate(capture(whenTrue))
            return if (selected == lifting.coordinate(capture(whenFalse))) coordinate(selected) else function(expr)
        }

        // Only the shape of a condition fixes it. A comparison stays open even between constants, as in source capture.
        private fun fixedTruth(expr: DirectExpr): Boolean? {
            if (expr !is DirectExpr.Op) return null
            return when (expr.opcode) {
                20, 71 -> fixedJunction(expr.args, absorbing = true)
                21, 70 -> fixedJunction(expr.args, absorbing = false)
                34 -> fixedTruth(expr.args[0])?.not()
                74 -> true.takeIf { expr.args.size < 2 }
                else -> null
            }
        }

        private fun fixedJunction(args: List<DirectExpr>, absorbing: Boolean): Boolean? {
            val truths = args.map(::fixedTruth)
            return if (absorbing in truths) absorbing else (!absorbing).takeIf { null !in truths }
        }

        private fun isZeroAngle(ordinate: DirectExpr, abscissa: DirectExpr): Boolean =
            fixed(expression(ordinate))?.isZero == true && fixed(expression(abscissa)) != null &&
                evaluate(abscissa)?.signNegative() == false

        private fun function(expr: DirectExpr): PolynomialExpression {
            val column = graph.realColumn()
            functions[column] = expr
            return coordinate(column)
        }

        private fun coordinate(column: Int): PolynomialExpression {
            val id = nextCoordinate++
            columns[id] = column
            return PolynomialExpression.Variable(SourceRealId(id))
        }

        private fun fixed(expr: PolynomialExpression): BigFraction? =
            if (expr.isFixed()) lifting.capture(expr) { it }.constant else null

        private fun PolynomialExpression.isFixed(): Boolean = when (this) {
            is PolynomialExpression.Constant -> true
            is PolynomialExpression.Variable -> false
            is PolynomialExpression.Power -> base.isFixed()
            is PolynomialExpression.Sum -> operands.all { it.isFixed() }
            is PolynomialExpression.Product -> operands.all { it.isFixed() }
        }

        private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun checkAlgebraicRange(
        rowIndex: Int,
        activity: RealBox,
        exactAct: BigFraction?,
        rb: DirectBound.Range,
        tolerance: DirectTolerance,
        floor: BigFraction,
        offset: BigFraction,
        magnitude: BigFraction,
    ): RangeCheckResult {
        val least = exactAct ?: checkNotNull(BigFraction.ofDouble(activity.lower))
        val greatest = exactAct ?: checkNotNull(BigFraction.ofDouble(activity.upper))
        var viol = 0.0
        fun side(
            name: String,
            bound: BigFraction,
            leastMiss: BigFraction,
            greatestMiss: BigFraction,
        ): AmplNlWitnessCheck? {
            val slack = tolerance.slack(bound - offset, magnitude, floor)
            if (leastMiss > slack) {
                val shown = exactAct?.toString() ?: "[${activity.lower}, ${activity.upper}]"
                return AmplNlWitnessCheck.Rejected(
                    "row $rowIndex activity $shown violates its $name bound ${bound.toDouble()}",
                    leastMiss.toDouble(),
                )
            }
            if (greatestMiss > slack) {
                return AmplNlWitnessCheck.Unsupported(
                    "row $rowIndex $name bound is indeterminate under outward enclosures",
                )
            }
            viol = maxOf(viol, greatestMiss.toDouble())
            return null
        }
        val failure = rb.lower?.let { side("lower", it, it - greatest, it - least) }
            ?: rb.upper?.let { side("upper", it, least - it, greatest - it) }
        return RangeCheckResult(failure, viol)
    }

    private sealed interface DirectBound {
        val isFree: Boolean
            get() = this is Range && lower == null && upper == null

        // An absent side is null.
        data class Range(val lower: BigFraction?, val upper: BigFraction?) : DirectBound
        data class Complementarity(val column: Int, val lower: Boolean, val upper: Boolean) : DirectBound
    }

    private class DirectCommon(val linear: List<Pair<Int, BigFraction>>, val expr: DirectExpr)

    private sealed interface DirectExpr {
        data class Const(val value: BigFraction, val negZero: Boolean) : DirectExpr
        data class Var(val index: Int) : DirectExpr
        data class Op(val opcode: Int, val args: List<DirectExpr>) : DirectExpr
        data class Piecewise(
            val slopes: List<BigFraction>,
            val breaks: List<BigFraction>,
            val operand: DirectExpr,
        ) : DirectExpr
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

    // A point only for a binary64 value, and never across zero. A decimal can lie outside the binary64 range.
    private fun enclosure(value: BigFraction): RealBox {
        val near = value.toDouble()
        val sign = value.signum()
        return when {
            BigFraction.ofDouble(near) == value -> RealBox.point(near)
            sign > 0 -> RealBox(near.nextDown().coerceAtLeast(0.0), near.nextUp())
            else -> RealBox(near.nextDown(), near.nextUp().coerceAtMost(0.0))
        }
    }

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
        takeIf { maxBitLength() <= 4096 }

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

    private fun parseExpr(records: NlRecords, exactLiterals: Boolean): DirectExpr? {
        return records.readExpression<DirectExpr>(
            arity = { _, opcode ->
                when (opcode) {
                    null, 62, 63, 66, 67, 68, 69, 72, 73, 75 -> return null
                    13, 85 -> 1
                    else -> records.operandCount(opcode, validate = false) ?: return null
                }
            },
            leaf = { line, coefficient ->
                when {
                    coefficient || line.tag in "nsl" -> {
                        val value = line.taggedFraction(exactLiterals)
                        DirectExpr.Const(value, value.isZero && line.taggedNegative())
                    }
                    line.tag == 'v' -> DirectExpr.Var(line.fields.first().substring(1).toInt())
                    else -> return null
                }
            },
            operation = { frame ->
                if (frame.opcode == 64) {
                    val count = frame.arity / 2
                    val slopes = ArrayList<BigFraction>(count)
                    val breaks = ArrayList<BigFraction>(count - 1)
                    for (index in 0 until frame.values.lastIndex) {
                        val value = (frame.values[index] as? DirectExpr.Const)?.value ?: return null
                        if (index % 2 == 0) slopes += value else breaks += value
                    }
                    DirectExpr.Piecewise(slopes, breaks, frame.values.last())
                } else DirectExpr.Op(frame.opcode, frame.values)
            },
        )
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
            DirectVal(enclosure(expr.value), expr.value.bounded(), expr.negZero),
        )
        is DirectExpr.Var -> EvalResult.Value(
            DirectVal(coords[expr.index], exactCoords[expr.index], negZero[expr.index]),
        )
        is DirectExpr.Piecewise -> {
            val xRes = evalExpr(expr.operand, coords, exactCoords, negZero, tol)
            val xVal = (xRes as? EvalResult.Value)?.value ?: return xRes
            var boxAcc = enclosure(expr.slopes[0]).timesOutward(xVal.box)
            for (i in expr.breaks.indices) {
                val bp = expr.breaks[i]
                val dsBox = enclosure(expr.slopes[i + 1]).minusOutward(enclosure(expr.slopes[i]))
                val xMinusBp = xVal.box.minusOutward(enclosure(bp))
                val posXMinusBp = RealBox(maxOf(xMinusBp.lower, 0.0), maxOf(xMinusBp.upper, 0.0))
                val zeroShift = enclosure(larger(bp.negated(), BigFraction.ZERO))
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
                val ex = exactDiv(a.exact, b.exact)
                if (ex != null) {
                    return@evalBinary EvalResult.Value(DirectVal(enclosure(ex), ex, productZeroSign(a, b, ex.isZero)))
                }
                val q = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Quotient, listOf(a.box, b.box))
                if (q.isEmpty) {
                    EvalResult.Undefined
                } else if (!q.isBounded) {
                    EvalResult.Indeterminate
                } else {
                    EvalResult.Value(DirectVal(q, null, productZeroSign(a, b, q.lower <= 0.0 && q.upper >= 0.0)))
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
                val ex = a.exact?.floor()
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
                val ex = exactMul(a.exact, a.exact)
                if (ex != null) return EvalResult.Value(DirectVal(enclosure(ex), ex))
                val img = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Square, listOf(a.box))
                when {
                    img.isEmpty -> EvalResult.Undefined
                    !img.isBounded -> EvalResult.Indeterminate
                    else -> EvalResult.Value(DirectVal(img))
                }
            }
            79, 85 -> evalUnary(NonlinearOperator.Logistic, expr.args[0], coords, exactCoords, negZero, tol)
            else -> EvalResult.Undefined
        }
    }

    @Suppress("ReturnCount")
    private fun evalPiecewiseExact(expr: DirectExpr.Piecewise, xExact: BigFraction?): BigFraction? {
        val xv = xExact ?: return null
        var acc: BigFraction? = exactMul(expr.slopes[0], xv)
        for (i in expr.breaks.indices) {
            val bp = expr.breaks[i]
            val ds = exactSub(expr.slopes[i + 1], expr.slopes[i]) ?: return null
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
            b.exact != null -> b.exact.isInteger
            b.box.isPoint && b.box.lower.isFinite() && abs(b.box.lower) <= MAX_EXACT_INTEGER_DOUBLE ->
                floor(b.box.lower) == b.box.lower
            else -> false
        }
        if (isIntegerExp) {
            val intExp = when {
                b.exact != null -> b.exact.toLongExactOrNull()?.takeIf { it in Int.MIN_VALUE..Int.MAX_VALUE }?.toInt()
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
                val nz = if (intExp > 0 && (intExp and 1) == 1 && a.mayBeZero()) a.negativeZero else false
                val ex = exactIntPower(a.exact, intExp)
                if (ex != null) return EvalResult.Value(DirectVal(enclosure(ex), ex, nz))
                val p = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.IntPower(intExp), listOf(a.box))
                if (p.isEmpty) return EvalResult.Undefined
                if (!p.isBounded) return EvalResult.Indeterminate
                return EvalResult.Value(DirectVal(p, null, nz))
            }
            // Large integer exponent outside Int range: preserve negative-base integer semantics.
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
            if (exactLarge != null) return EvalResult.Value(DirectVal(enclosure(exactLarge), exactLarge, nz))
            // An exponent known only to an interval leaves the parity, and with it the sign, open.
            if (a.box.lower < 0.0 && !b.box.isPoint) return EvalResult.Indeterminate
            val p = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.VariablePower, listOf(a.box, b.box))
            if (p.isEmpty) return EvalResult.Undefined
            if (!p.isBounded) return EvalResult.Indeterminate
            return EvalResult.Value(DirectVal(p, null, nz))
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
            a.box.upper <= outwardAddLower(b.box.lower, tol) -> CondTruth.TRUE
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
        is DirectExpr.Const -> if (expr.value.isZero) CondTruth.FALSE else CondTruth.TRUE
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

    private const val POSITIVE_DIFFERENCE = 6
    private const val ROOT = 39
    private const val LOG = 43
    private const val MAX_CONSTANT_BITS = 1L shl 20
    private val ZERO = constant(BigFraction.ZERO)
    private val ONE = constant(BigFraction.ONE)
    private val HALF = constant(BigFraction.of(1L, 2L))
    private val UNIT = DirectExpr.Const(BigFraction.ONE, negZero = false)
}

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this

private fun smaller(left: BigFraction, right: BigFraction): BigFraction = if (left <= right) left else right

private fun larger(left: BigFraction, right: BigFraction): BigFraction = if (left >= right) left else right

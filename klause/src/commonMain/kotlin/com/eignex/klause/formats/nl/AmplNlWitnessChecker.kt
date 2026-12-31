package com.eignex.klause.formats.nl

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.ir.children
import com.eignex.klause.ir.semantic
import com.eignex.klause.lowering.PolynomialQuadraticLifting
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.negate
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.product
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.sum
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.solver.validation.BandSide
import com.eignex.klause.solver.validation.EnclosedArithmetic
import com.eignex.klause.solver.validation.EnclosedEvalResult
import com.eignex.klause.solver.validation.EnclosedValue
import com.eignex.klause.solver.validation.EnclosureBandCheck
import com.eignex.klause.solver.validation.KleeneTruth
import com.eignex.klause.solver.validation.RationalTolerance
import com.eignex.klause.solver.validation.boundedExact
import com.eignex.klause.solver.validation.checkEnclosedAllDifferent
import com.eignex.klause.solver.validation.checkKleeneComplementarity
import com.eignex.klause.solver.validation.compareEnclosedEq
import com.eignex.klause.solver.validation.compareEnclosedLe
import com.eignex.klause.solver.validation.compareEnclosedNe
import com.eignex.klause.solver.validation.isDeclaredInteger
import com.eignex.klause.solver.validation.kleeneNot
import com.eignex.klause.solver.validation.truthOfEnclosed
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.foldTree
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.io.StringCharSource
import com.eignex.util.numbers.BigFraction
import kotlin.coroutines.cancellation.CancellationException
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

    fun checkBytes(
        bytes: ByteArray,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): AmplNlWitnessCheck = checkRecords(
        bytes.nlBytes().readNlInput(), values, absoluteTolerance, relativeTolerance, cancellation,
    )

    fun check(
        text: String,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): AmplNlWitnessCheck = checkRecords(
        StringCharSource(text).readNlInput(), values, absoluteTolerance, relativeTolerance, cancellation,
    )

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun checkRecords(
        input: NlInput,
        values: DoubleArray,
        absTol: Double,
        relTol: Double,
        cancellation: ExecutionControl,
    ): AmplNlWitnessCheck {
        fun checkpoint(units: Long = 1L) {
            if (cancellation.stoppedAfter(units)) throw CancellationException("AMPL NL witness check interrupted")
        }
        checkpoint(0L)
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
                checkpoint()
                val index = term.index(0, if (allowCommon) commonLimit else header.variables)
                index to term.fraction(field, exactLiterals, ::checkpoint)
            }

        fun readBoundBlock(count: Int, isRow: Boolean): List<DirectBound> {
            val list = ArrayList<DirectBound>(count)
            repeat(count) { index ->
                checkpoint()
                val record = records.read("bound", NlRecordKind.BOUND)
                val code = record.count(0)
                if (code == 5 && !isRow) return emptyList()
                val bounds = record.readBounds(code, exactLiterals, ::checkpoint) ?: return emptyList()
                val pair = bounds.complementarity
                if (pair != null) {
                    list += DirectBound.Complementarity(pair.column, pair.lower, pair.upper)
                } else {
                    list += if (!isRow && index in header.binaryColumns) {
                        DirectBound.Range(
                            bounds.lower?.let { maxOf(it, BigFraction.ZERO) } ?: BigFraction.ZERO,
                            bounds.upper?.let { minOf(it, BigFraction.ONE) } ?: BigFraction.ONE,
                        )
                    } else {
                        DirectBound.Range(bounds.lower, bounds.upper)
                    }
                }
            }
            return list
        }

        fun parseExprOrNull(): DirectExpr? = parseExpr(records, exactLiterals, ::checkpoint)

        while (true) {
            checkpoint()
            val rec = records.next() ?: break
            when (rec.tag) {
                'V' -> {
                    val idx = rec.recordIndex(commonLimit)
                    val linear = readTerms(rec.count(1), allowCommon = true, jacOffsets = false)
                    rec.count(2)
                    val expr = parseExprOrNull()
                        ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in V$idx")
                    commonExprs[idx] = DirectCommon(linear, expr)
                }
                'C' -> {
                    val idx = rec.recordIndex(header.rows)
                    bodies[idx] = parseExprOrNull()
                        ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in C$idx")
                }
                'O' -> {
                    rec.recordIndex(header.objectives)
                    objectiveExpr = parseExprOrNull()
                        ?: return AmplNlWitnessCheck.Unsupported("unsupported NL opcode in O")
                }
                'L' -> {
                    val idx = rec.recordIndex(header.logicalRows)
                    logicals[idx] = parseExprOrNull()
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
        val tolerance = RationalTolerance.of(absTol, relTol)
        var maxViol = 0.0
        val vBounds = varBounds
        for (j in 0 until header.variables) {
            val v = values[j]
            val exact = checkNotNull(BigFraction.ofDouble(v))
            val binary = j in header.binaryColumns
            if (header.isInteger(j) && !exact.isDeclaredInteger(binary)) {
                val nearest = if (binary) round(v).coerceIn(0.0, 1.0) else round(v)
                return AmplNlWitnessCheck.Rejected(
                    "integer variable x$j = $v violates integrality",
                    abs(v - nearest),
                )
            }
            val b = vBounds?.getOrNull(j) as? DirectBound.Range ?: continue
            when (val checked = tolerance.checkBand(exact, exact, b.lower, b.upper)) {
                is EnclosureBandCheck.Accepted -> maxViol = maxOf(maxViol, checked.maxViolation.toDouble())
                is EnclosureBandCheck.Rejected -> {
                    val relation = if (checked.side == BandSide.LOWER) "< lower" else "> upper"
                    return AmplNlWitnessCheck.Rejected(
                        "x$j = $v $relation bound ${checked.bound.toDouble()}",
                        checked.leastViolation.toDouble(),
                    )
                }
                is EnclosureBandCheck.Indeterminate -> error("exact coordinate cannot be indeterminate")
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
                if (!rBounds[i].isFree) body.visitVariables(::checkpoint, ::mark)
            }
            for (expr in logicals.values) expr.visitVariables(::checkpoint, ::mark)
            objectiveExpr?.visitVariables(::checkpoint, ::mark)
            // Definitions refer to earlier coordinates, so one reverse pass includes transitive uses.
            for (idx in commonLimit - 1 downTo header.variables) {
                if (!required[idx - header.variables]) continue
                val def = commonExprs[idx] ?: continue
                def.expr.visitVariables(::checkpoint, ::mark)
                for ((col, coefficient) in def.linear) if (!coefficient.isZero) mark(col)
            }
        }

        // 2. Prepare point coordinates; common expressions evaluate lazily when reached.
        val coordBoxes = Array(commonLimit) { idx ->
            if (idx < header.variables) RealBox.point(values[idx]) else RealBox.EMPTY
        }
        val coordExact = Array<BigFraction?>(commonLimit) { idx ->
            if (idx < header.variables) BigFraction.ofDouble(values[idx])?.boundedExact() else null
        }
        val coordNegZero = Array<Boolean?>(commonLimit) { idx ->
            idx < header.variables && values[idx].toRawBits() == Long.MIN_VALUE
        }
        val arithmetic = EnclosedArithmetic(exactLiterals, ::checkpoint)
        val point = DirectPoint(
            coordBoxes, coordExact, coordNegZero, arithmetic, header.variables, commonExprs,
        )

        // 3. Check algebraic rows C_i + J_i against r_i.
        fun evaluate(expr: DirectExpr): EnclosedValue? =
            (evalExpr(expr, point) as? EnclosedEvalResult.Value)?.value
        // The forms only size the slack, which zero tolerance does not have.
        val forms = if (exactLiterals) null else DirectRowForms(commonLimit, ::evaluate, cancellation)
        fun <T> guardRowForms(block: () -> T): Result<T> = try {
            Result.success(block())
        } catch (interrupted: PolynomialSourceInterrupted) {
            throw CancellationException("AMPL NL witness check interrupted", interrupted)
        } catch (declined: PolynomialSourceRepresentationDeclined) {
            Result.failure(declined)
        }
        val rowScale = guardRowForms {
            for (idx in header.variables until commonLimit) {
                if (required[idx - header.variables]) commonExprs[idx]?.let { forms?.define(idx, it) }
            }
            for (i in 0 until header.rows) {
                // A complementarity row carries no scaled slack, and a free row's body is never evaluated.
                if (rBounds[i] is DirectBound.Complementarity) forms?.add(null, emptyList())
                else forms?.add(bodies[i].takeUnless { rBounds[i].isFree }, jacobian[i].orEmpty())
            }
            if (tolerance.absolute.isZero) null else forms?.scale()
        }.getOrElse {
            return AmplNlWitnessCheck.Unsupported(it.message ?: "row tolerances cannot be fixed")
        }
        fun checkTruth(
            truth: KleeneTruth,
            subject: String,
            falseReason: String,
            undefinedReason: String = falseReason,
        ): AmplNlWitnessCheck? = when (truth) {
            KleeneTruth.TRUE -> null
            KleeneTruth.FALSE -> AmplNlWitnessCheck.Rejected(falseReason, Double.POSITIVE_INFINITY)
            KleeneTruth.UNDEFINED -> AmplNlWitnessCheck.Rejected(undefinedReason, Double.POSITIVE_INFINITY)
            KleeneTruth.INDETERMINATE ->
                AmplNlWitnessCheck.Unsupported("$subject is indeterminate under outward enclosures")
        }

        for (i in 0 until header.rows) {
            checkpoint()
            val rb = rBounds[i]
            if (rb.isFree) continue
            val activity = evalWithLinear(bodies[i], jacobian[i].orEmpty(), point, { "row C$i" }) { return it }
            when (rb) {
                is DirectBound.Range -> {
                    val magnitude = guardRowForms {
                        if (forms == null || tolerance.relative.isZero) BigFraction.ZERO else forms.magnitude(i)
                    }.getOrElse {
                        return AmplNlWitnessCheck.Unsupported(it.message ?: "row tolerances cannot be fixed")
                    }
                    val least = activity.exact ?: checkNotNull(BigFraction.ofDouble(activity.box.lower))
                    val greatest = activity.exact ?: checkNotNull(BigFraction.ofDouble(activity.box.upper))
                    val floor = tolerance.rowSlack(rowScale?.exponent(i) ?: 0)
                    val offset = forms?.offset(i) ?: BigFraction.ZERO
                    val checked = tolerance.checkBand(least, greatest, rb.lower, rb.upper, floor, offset, magnitude)
                    when (checked) {
                        is EnclosureBandCheck.Accepted -> maxViol = maxOf(maxViol, checked.maxViolation.toDouble())
                        is EnclosureBandCheck.Rejected -> {
                            val side = if (checked.side == BandSide.LOWER) "lower" else "upper"
                            val shown = activity.exact?.toString() ?: "[${activity.box.lower}, ${activity.box.upper}]"
                            return AmplNlWitnessCheck.Rejected(
                                "row $i activity $shown violates its $side bound ${checked.bound.toDouble()}",
                                checked.leastViolation.toDouble(),
                            )
                        }
                        is EnclosureBandCheck.Indeterminate -> {
                            val side = if (checked.side == BandSide.LOWER) "lower" else "upper"
                            return AmplNlWitnessCheck.Unsupported(
                                "row $i $side bound is indeterminate under outward enclosures",
                            )
                        }
                    }
                }
                is DirectBound.Complementarity -> {
                    val vb = vBounds?.getOrNull(rb.column) as? DirectBound.Range
                    val coord = checkNotNull(BigFraction.ofDouble(values[rb.column]))
                    val truth = checkKleeneComplementarity(
                        coord, vb?.lower?.takeIf { rb.lower }, vb?.upper?.takeIf { rb.upper },
                        activity, tolerance, absTol,
                    )
                    checkTruth(truth, "complementarity row $i", "complementarity row $i violated")?.let { return it }
                }
            }
        }

        // 4. Check logical constraints L_k without feasibility slack.
        for (k in 0 until header.logicalRows) {
            checkpoint()
            val expr = logicals[k] ?: continue
            checkTruth(
                evalCondition(expr, point),
                "logical constraint L$k",
                "logical constraint L$k evaluated to false",
                "logical constraint L$k is undefined",
            )?.let { return it }
        }

        // 5. Evaluate objective O_0 + G_0 directly.
        val objVal = if (header.objectives > 0 && objectiveExpr != null) {
            val (box, exactObj) = evalWithLinear(objectiveExpr, gradient, point, { "objective" }) { return it }
            if (exactObj != null) {
                val exactDouble = exactObj.toDouble()
                if (!exactDouble.isFinite()) {
                    return AmplNlWitnessCheck.Unsupported("objective is outside the binary64 range")
                }
                exactDouble
            } else {
                val objMag = box.farthestMagnitude()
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

    // Rows as source capture forms them, which is where the contract reads a row's scale, constant and term
    // activities: a term's column decides which coefficients combine or cancel. The shared lifting assigns the columns;
    // every column is still evaluated from the NL expressions. The constant shifts the bounds, so it never widens the
    // relative slack.
    private class DirectRowForms(
        commonLimit: Int,
        private val evaluate: (DirectExpr) -> EnclosedValue?,
        private val stop: ExecutionControl,
    ) {
        private val graph = QuadraticSourceBuilder(
            LinearSourceProblem(List(commonLimit) { LinearSourceVariable("x$it", integer = false) }, emptyList()),
        )
        private val lifting = PolynomialQuadraticLifting(graph, stop)
        private val rowArithmetic = EnclosedArithmetic(exactLiterals = false, checkpoint = {})
        private val rows = ArrayList<LinearSourceRow>()
        private val offsets = ArrayList<BigFraction>()

        // Expression coordinates past the NL file's own map to columns; each function occurrence gets a new one.
        private val columns = HashMap<Int, Int>()
        private var nextCoordinate = commonLimit
        private val functions = HashMap<Int, DirectExpr>()
        private val captured by lazy { graph.finish(rows, objective = null) }
        private val values: List<EnclosedValue?> by lazy { evaluateColumns() }

        fun define(common: Int, definition: DirectCommon) {
            columns[common] = lifting.coordinate(capture(definition.expr, definition.linear))
        }

        fun add(body: DirectExpr?, linear: List<Pair<Int, BigFraction>>) {
            if (body == null) {
                rows += LinearSourceRow(linear.map(::linearTerm))
                offsets += BigFraction.ZERO
            } else {
                val row = capture(body, linear)
                rows += LinearSourceRow(row.terms(stop))
                offsets += row.constant
            }
        }

        fun offset(row: Int): BigFraction = offsets[row]

        fun scale(): ToleranceRowScale =
            captured.linearized.toleranceRowScale(stop) ?: throw PolynomialSourceInterrupted()

        // Rounded toward zero where a term has only an enclosure, so the relative slack is never overstated.
        fun magnitude(row: Int): BigFraction {
            var total = BigFraction.ZERO
            for (term in rows[row].termValues) {
                val value = values[term.column] ?: continue
                val least = value.exact?.abs() ?: BigFraction.ofDouble(value.box.nearestMagnitude()) ?: continue
                total += term.coefficient.fraction().abs() * least
            }
            return total
        }

        private fun evaluateColumns(): List<EnclosedValue?> {
            val definitions = captured.definitions.associateBy { it.result }
            val evaluated = ArrayList<EnclosedValue?>()
            for (column in captured.linearized.variableValues.indices) {
                evaluated += when (val definition = definitions[column]) {
                    null -> evaluate(functions[column] ?: DirectExpr.Var(column))
                    is QuadraticSourceDefinition.Product -> {
                        val left = evaluated[definition.left]
                        val right = evaluated[definition.right]
                        if (left == null || right == null) null
                        else EnclosedValue(
                            left.box.timesOutward(right.box),
                            rowArithmetic.exactMul(left.exact, right.exact),
                        )
                    }
                    is QuadraticSourceDefinition.Affine ->
                        definition.terms.fold<LinearSourceTerm, EnclosedValue?>(
                            rowArithmetic.constant(definition.constant.fraction()),
                        ) { sum, term ->
                            val value = evaluated[term.column]
                            if (sum == null || value == null) null
                            else {
                                val c = term.coefficient.fraction()
                                EnclosedValue(
                                    rowArithmetic.addScaledBox(sum.box, c, value.box),
                                    rowArithmetic.addScaledExact(sum.exact, c, value.exact),
                                )
                            }
                        }
                    else -> null
                }
            }
            return evaluated
        }

        private fun linearTerm(term: Pair<Int, BigFraction>): LinearSourceTerm =
            LinearSourceTerm(term.first, term.second.semantic())

        private fun capture(
            expr: DirectExpr,
            linear: List<Pair<Int, BigFraction>> = emptyList(),
        ): PolynomialQuadraticLifting.Affine =
            lifting.capture(combineNlTerms(expression(expr), linear.map(::linearTerm))) { columns[it] ?: it }

        private class FormFrame(val expr: DirectExpr, val inputs: List<DirectExpr>) {
            val values = ArrayList<PolynomialExpression>(inputs.size)
            var fixedFirst: BigFraction? = null
            var selected: Int? = null
        }

        private fun expression(root: DirectExpr): PolynomialExpression {
            val stack = ArrayDeque<FormFrame>()
            stack.addLast(frame(root))
            while (true) {
                stop.polynomialSourceCheckpoint(1L)
                val top = stack.last()
                val next = nextInput(top)
                if (next != null) {
                    stack.addLast(frame(next))
                    continue
                }
                stack.removeLast()
                val value = when (val expr = top.expr) {
                    is DirectExpr.Const -> constant(expr.value)
                    is DirectExpr.Var -> PolynomialExpression.Variable(SourceRealId(expr.index))
                    is DirectExpr.Piecewise -> piecewise(expr, top.values.single())
                    is DirectExpr.Op -> operation(expr, top)
                }
                if (stack.isEmpty()) return value
                stack.last().values.add(value)
            }
        }

        private fun frame(expr: DirectExpr): FormFrame {
            val inputs = when (expr) {
                is DirectExpr.Piecewise -> listOf(expr.operand)
                is DirectExpr.Op -> when (expr.opcode) {
                    0, 1, 2, 3, 5, 16, 39, 48, 54, 82 -> expr.args
                    11, 12 -> if (expr.args.size == 1) expr.args else emptyList()
                    35 -> when (fixedTruth(expr.args[0])) {
                        true -> listOf(expr.args[1])
                        false -> listOf(expr.args[2])
                        null -> expr.args.subList(1, 3)
                    }
                    else -> emptyList()
                }
                else -> emptyList()
            }
            return FormFrame(expr, inputs)
        }

        // A fixed first operand can make the second irrelevant. For an open selection, capture each
        // branch before visiting the next so that function columns keep their source order.
        private fun nextInput(frame: FormFrame): DirectExpr? {
            val index = frame.values.size
            val next = frame.inputs.getOrNull(index)
            if (next != null && index == 1 && frame.expr is DirectExpr.Op) {
                val first = frame.values[0]
                when (frame.expr.opcode) {
                    5 -> {
                        frame.fixedFirst = fixed(first)
                        if (frame.fixedFirst == BigFraction.ONE) return null
                    }
                    35 -> frame.selected = branchColumn(first)
                    48 -> if (fixed(first)?.isZero != true) return null
                }
            }
            return next
        }

        private fun branchColumn(value: PolynomialExpression): Int =
            lifting.coordinate(lifting.capture(value) { columns[it] ?: it })

        private fun operation(expr: DirectExpr.Op, frame: FormFrame): PolynomialExpression {
            val args = expr.args
            val values = frame.values
            return when (expr.opcode) {
                0, 54 -> sum(values, stop)
                1 -> sum(listOf(values[0], negate(values[1], stop)), stop)
                2 -> product(values, stop)
                3 -> quotient(values[0], values[1], expr)
                5 -> if (values.size == 1) ONE else power(expr, values[0], frame.fixedFirst, values[1])
                11, 12 -> values.singleOrNull() ?: function(expr)
                16 -> negate(values[0], stop)
                35 -> {
                    val selected = frame.selected
                    when {
                        selected == null -> values.single()
                        selected == branchColumn(values[1]) -> coordinate(selected)
                        else -> function(expr)
                    }
                }
                39 -> if (fixed(values[0])?.isZero == true) ZERO else function(expr)
                47 -> {
                    val above = function(DirectExpr.Op(LOG, listOf(DirectExpr.Op(0, listOf(UNIT, args[0])))))
                    val below = function(DirectExpr.Op(LOG, listOf(DirectExpr.Op(1, listOf(UNIT, args[0])))))
                    product(listOf(HALF, sum(listOf(above, negate(below)))))
                }
                48 -> if (values.size == 2 && fixed(values[1]) != null && evaluate(args[1])?.signNegative() == false) {
                    ZERO
                } else function(expr)
                59 -> sum(args.map { condition ->
                    when (fixedTruth(condition)) {
                        true -> ONE
                        false -> ZERO
                        null -> function(DirectExpr.Op(59, listOf(condition)))
                    }
                }, stop)
                60 -> sum(args.drop(1).map {
                    stop.polynomialSourceCheckpoint(1L)
                    function(DirectExpr.Op(60, listOf(args[0], it)))
                }, stop)
                82 -> raised(values[0], 2)
                else -> function(expr)
            }
        }

        private fun piecewise(expr: DirectExpr.Piecewise, operand: PolynomialExpression): PolynomialExpression {
            val slopes = expr.slopes
            val terms = arrayListOf(product(listOf(constant(slopes[0]), operand)))
            for (i in expr.breaks.indices) {
                stop.polynomialSourceCheckpoint(1L)
                val shift = DirectExpr.Const(expr.breaks[i], negZero = false)
                val hinge = function(DirectExpr.Op(POSITIVE_DIFFERENCE, listOf(expr.operand, shift)))
                val anchored = sum(listOf(hinge, constant(minOf(expr.breaks[i], BigFraction.ZERO))))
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

        private fun power(
            expr: DirectExpr.Op,
            base: PolynomialExpression,
            fixedBase: BigFraction?,
            exponentForm: PolynomialExpression,
        ): PolynomialExpression {
            val exponent = fixed(exponentForm) ?: return function(expr)
            val degree = exponent.abs()
            return when {
                exponent.isZero -> ONE
                fixedBase?.isZero == true -> ZERO
                exponent.isInteger && exponent.signum() > 0 -> raised(base, degree)
                exponent.isInteger -> quotient(ONE, raised(base, degree), expr)
                exponent.signum() > 0 && exponent.denominatorLongOrNull() == 2L ->
                    raised(function(DirectExpr.Op(ROOT, listOf(expr.args[0]))), BigFraction.ofInteger(exponent.num))
                else -> function(expr)
            }
        }

        private fun raised(base: PolynomialExpression, degree: BigFraction): PolynomialExpression {
            degree.toLongExactOrNull()?.takeIf { it <= Int.MAX_VALUE }?.let { return raised(base, it.toInt()) }
            return degree.num.toString().fold<PolynomialExpression>(ONE) { value, digit ->
                stop.polynomialSourceCheckpoint(1L)
                product(listOf(raised(value, 10), raised(base, digit.digitToInt())))
            }
        }

        private fun raised(base: PolynomialExpression, degree: Int): PolynomialExpression = when (degree) {
            0 -> ONE
            1 -> base
            else -> PolynomialExpression.Power(base, degree)
        }

        // Only the shape of a condition fixes it. A comparison stays open even between constants, as in source capture.
        private fun fixedTruth(expr: DirectExpr): Boolean? = foldTree<DirectExpr, Boolean?>(
            expr,
            { stop.polynomialSourceCheckpoint(1L) },
            { node ->
                if (node !is DirectExpr.Op) emptyList() else when (node.opcode) {
                    20, 21, 34, 70, 71 -> node.args
                    else -> emptyList()
                }
            },
        ) { node, truths ->
            if (node !is DirectExpr.Op) return@foldTree null
            when (node.opcode) {
                20, 71 -> fixedJunction(truths, absorbing = true)
                21, 70 -> fixedJunction(truths, absorbing = false)
                34 -> truths.single()?.not()
                74 -> true.takeIf { node.args.size < 2 }
                else -> null
            }
        }

        private fun fixedJunction(truths: List<Boolean?>, absorbing: Boolean): Boolean? =
            if (absorbing in truths) absorbing else (!absorbing).takeIf { null !in truths }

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

        private fun PolynomialExpression.isFixed(): Boolean {
            val pending = ArrayDeque<PolynomialExpression>()
            pending.addLast(this)
            while (pending.isNotEmpty()) {
                stop.polynomialSourceCheckpoint(1L)
                val node = pending.removeLast()
                if (node is PolynomialExpression.Variable) return false
                pending.addAll(node.children().asReversed())
            }
            return true
        }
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

    private fun DirectExpr.visitVariables(checkpoint: (Long) -> Unit, visit: (Int) -> Unit) {
        val pending = ArrayDeque<DirectExpr>()
        pending.addLast(this)
        while (pending.isNotEmpty()) {
            checkpoint(1L)
            when (val expr = pending.removeLast()) {
                is DirectExpr.Const -> Unit
                is DirectExpr.Var -> visit(expr.index)
                is DirectExpr.Op -> pending.addAll(expr.args.asReversed())
                is DirectExpr.Piecewise -> pending.addLast(expr.operand)
            }
        }
    }

    // Enclosures of the coordinates, with their exact values and zero signs where known.
    private class DirectPoint(
        val boxes: Array<RealBox>,
        val exact: Array<BigFraction?>,
        val negativeZero: Array<Boolean?>,
        val arithmetic: EnclosedArithmetic,
        val varCount: Int,
        val commonExprs: Map<Int, DirectCommon>,
    ) {
        val commonResults: Array<EnclosedEvalResult?> = arrayOfNulls(boxes.size - varCount)
        fun value(index: Int) = EnclosedValue(boxes[index], exact[index], negativeZero[index])
    }

    // The value of [expr] plus its [linear] part. [refuse] receives the outcome when [subject] has no usable value.
    private inline fun evalWithLinear(
        expr: DirectExpr?,
        linear: List<Pair<Int, BigFraction>>,
        point: DirectPoint,
        subject: () -> String,
        refuse: (AmplNlWitnessCheck) -> Nothing,
    ): EnclosedValue {
        val base = expr?.let { evalExpr(it, point) } ?: EnclosedEvalResult.Value(EnclosedValue.ZERO)
        val result = if (base is EnclosedEvalResult.Value && linear.isNotEmpty()) {
            var box = base.value.box
            var total = base.value.exact
            val arith = point.arithmetic
            var failed: EnclosedEvalResult? = null
            for ((col, c) in linear) {
                if (!c.isZero) {
                    val termRes = evalExpr(DirectExpr.Var(col), point)
                    val termVal = (termRes as? EnclosedEvalResult.Value)?.value
                    if (termVal == null) {
                        failed = termRes
                        break
                    }
                    box = arith.addScaledBox(box, c, termVal.box)
                    total = arith.addScaledExact(total, c, termVal.exact)
                }
            }
            failed ?: EnclosedEvalResult.Value(arith.sumValue(box, total))
        } else base
        val value = when (result) {
            is EnclosedEvalResult.Value -> result.value
            EnclosedEvalResult.Indeterminate -> refuse(
                AmplNlWitnessCheck.Unsupported("${subject()} is indeterminate under outward enclosures"),
            )
            EnclosedEvalResult.Undefined -> refuse(
                AmplNlWitnessCheck.Rejected("${subject()} is undefined at point", Double.POSITIVE_INFINITY),
            )
        }
        if (value.exact == null && !value.box.isBounded) {
            refuse(AmplNlWitnessCheck.Unsupported("${subject()} has no finite enclosure"))
        }
        return value
    }

    private fun parseExpr(
        records: NlRecords,
        exactLiterals: Boolean,
        checkpoint: (Long) -> Unit,
    ): DirectExpr? {
        return records.readExpression<DirectExpr>(
            arity = { _, opcode ->
                checkpoint(1L)
                when (opcode) {
                    null, 62, 63, 66, 67, 68, 69, 72, 73, 75 -> return null
                    13, 85 -> 1
                    else -> records.operandCount(opcode, validate = false) ?: return null
                }
            },
            leaf = { line, coefficient ->
                checkpoint(1L)
                when {
                    coefficient || line.tag in "nsl" -> {
                        val value = line.taggedFraction(exactLiterals, checkpoint)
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

    private sealed interface EvalFrame {
        class CommonBody(val index: Int, val def: DirectCommon) : EvalFrame
        class CommonLinear(
            val index: Int,
            val linear: List<Pair<Int, BigFraction>>,
            var cursor: Int,
            var box: RealBox,
            var exact: BigFraction?,
        ) : EvalFrame
        class Piecewise(val expr: DirectExpr.Piecewise) : EvalFrame
        class EagerOp(
            val opcode: Int,
            val args: List<DirectExpr>,
            var nextIndex: Int,
            val values: ArrayList<EnclosedValue>,
        ) : EvalFrame
        class IfBranch(val thenExpr: DirectExpr, val elseExpr: DirectExpr) : EvalFrame
        sealed class Count(val args: List<DirectExpr>) : EvalFrame {
            var nextIndex = 1
            var count = 0L
        }
        class CountCond(args: List<DirectExpr>) : Count(args)
        class CountEq(args: List<DirectExpr>, var target: EnclosedValue? = null) : Count(args)
        class ShortCircuit(val args: List<DirectExpr>, var nextIndex: Int, val neutral: KleeneTruth) : EvalFrame
        data object NotCond : EvalFrame
        class Compare(val opcode: Int, val right: DirectExpr, var left: EnclosedValue? = null) : EvalFrame
        class AllDiff(val args: List<DirectExpr>, var nextIndex: Int, val values: ArrayList<EnclosedValue>) : EvalFrame
        data object TruthOfExpr : EvalFrame
    }

    private fun evalExpr(root: DirectExpr, point: DirectPoint): EnclosedEvalResult =
        evaluateIterative(rootExpr = root, rootCond = null, point = point) as EnclosedEvalResult

    private fun evalCondition(root: DirectExpr, point: DirectPoint): KleeneTruth =
        evaluateIterative(rootExpr = null, rootCond = root, point = point) as KleeneTruth

    private fun nextNonZeroTerm(linear: List<Pair<Int, BigFraction>>, from: Int): Int {
        for (i in from until linear.size) {
            if (!linear[i].second.isZero) return i
        }
        return -1
    }

    private fun countResult(count: Long): EnclosedEvalResult =
        EnclosedEvalResult.Value(EnclosedValue(RealBox.point(count.toDouble()), BigFraction.ofLong(count)))

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun evaluateIterative(rootExpr: DirectExpr?, rootCond: DirectExpr?, point: DirectPoint): Any {
        val frames = ArrayDeque<EvalFrame>()
        val activeCommons = HashSet<Int>()
        val arith = point.arithmetic
        var currentExpr = rootExpr
        var currentCond = rootCond
        var exprResult: EnclosedEvalResult? = null
        var condResult: KleeneTruth? = null

        fun finishCommon(index: Int, result: EnclosedEvalResult) {
            activeCommons.remove(index)
            val slot = index - point.varCount
            point.commonResults[slot] = result
            if (result is EnclosedEvalResult.Value) {
                point.boxes[index] = result.value.box
                point.exact[index] = result.value.exact
                point.negativeZero[index] = result.value.negativeZero
            }
            exprResult = result
        }

        fun finishCommonValue(index: Int, value: EnclosedValue) {
            val enclosed = value.exact != null || value.box.isBounded
            finishCommon(index, if (enclosed) EnclosedEvalResult.Value(value) else EnclosedEvalResult.Indeterminate)
        }

        // The argument to decide after one with [truth], or null once the count has its result.
        fun tally(frame: EvalFrame.Count, truth: KleeneTruth): DirectExpr? {
            if (truth == KleeneTruth.TRUE) frame.count++
            val decided = truth == KleeneTruth.TRUE || truth == KleeneTruth.FALSE
            if (decided && frame.nextIndex < frame.args.size) return frame.args[frame.nextIndex++]
            frames.removeLast()
            exprResult = when (truth) {
                KleeneTruth.INDETERMINATE -> EnclosedEvalResult.Indeterminate
                KleeneTruth.UNDEFINED -> EnclosedEvalResult.Undefined
                else -> countResult(frame.count)
            }
            return null
        }

        while (true) {
            arith.checkpoint(1L)
            val expr = currentExpr
            val cond = currentCond
            val res = exprResult
            if (expr != null) {
                currentExpr = null
                when (expr) {
                    is DirectExpr.Const -> exprResult = EnclosedEvalResult.Value(
                        arith.constant(expr.value, expr.negZero),
                    )
                    is DirectExpr.Var -> if (expr.index < point.varCount) {
                        exprResult = EnclosedEvalResult.Value(point.value(expr.index))
                    } else {
                        val slot = expr.index - point.varCount
                        if (slot !in point.commonResults.indices) {
                            exprResult = EnclosedEvalResult.Undefined
                        } else {
                            val cached = point.commonResults[slot]
                            if (cached != null) {
                                exprResult = cached
                            } else if (!activeCommons.add(expr.index)) {
                                exprResult = EnclosedEvalResult.Undefined
                            } else {
                                val def = point.commonExprs[expr.index]
                                if (def == null) {
                                    finishCommon(expr.index, EnclosedEvalResult.Undefined)
                                } else {
                                    frames.addLast(EvalFrame.CommonBody(expr.index, def))
                                    currentExpr = def.expr
                                }
                            }
                        }
                    }
                    is DirectExpr.Piecewise -> {
                        frames.addLast(EvalFrame.Piecewise(expr))
                        currentExpr = expr.operand
                    }
                    is DirectExpr.Op -> when (expr.opcode) {
                        35 -> {
                            frames.addLast(EvalFrame.IfBranch(expr.args[1], expr.args[2]))
                            currentCond = expr.args[0]
                        }
                        59 -> if (expr.args.isEmpty()) {
                            exprResult = countResult(0L)
                        } else {
                            frames.addLast(EvalFrame.CountCond(expr.args))
                            currentCond = expr.args[0]
                        }
                        60 -> if (expr.args.isEmpty()) {
                            exprResult = EnclosedEvalResult.Undefined
                        } else {
                            frames.addLast(EvalFrame.CountEq(expr.args))
                            currentExpr = expr.args[0]
                        }
                        0, 1, 2, 3, 5, 6, 11, 12, 13, 15, 16,
                        37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
                        79, 82, 85,
                        -> if (expr.args.isNotEmpty()) {
                            frames.addLast(
                                EvalFrame.EagerOp(expr.opcode, expr.args, nextIndex = 1, ArrayList(expr.args.size)),
                            )
                            currentExpr = expr.args[0]
                        } else if (expr.opcode == 0 || expr.opcode == 54) {
                            exprResult = EnclosedEvalResult.Value(EnclosedValue.ZERO)
                        } else {
                            exprResult = EnclosedEvalResult.Undefined
                        }
                        else -> exprResult = EnclosedEvalResult.Undefined
                    }
                }
            } else if (cond != null) {
                currentCond = null
                when (cond) {
                    is DirectExpr.Const -> condResult = if (cond.value.isZero) KleeneTruth.FALSE else KleeneTruth.TRUE
                    is DirectExpr.Var, is DirectExpr.Piecewise -> {
                        frames.addLast(EvalFrame.TruthOfExpr)
                        currentExpr = cond
                    }
                    is DirectExpr.Op -> when (cond.opcode) {
                        20, 71 -> if (cond.args.isEmpty()) {
                            condResult = KleeneTruth.FALSE
                        } else {
                            frames.addLast(EvalFrame.ShortCircuit(cond.args, nextIndex = 1, KleeneTruth.FALSE))
                            currentCond = cond.args[0]
                        }
                        21, 70 -> if (cond.args.isEmpty()) {
                            condResult = KleeneTruth.TRUE
                        } else {
                            frames.addLast(EvalFrame.ShortCircuit(cond.args, nextIndex = 1, KleeneTruth.TRUE))
                            currentCond = cond.args[0]
                        }
                        22, 23, 24, 28, 29, 30 -> {
                            frames.addLast(EvalFrame.Compare(cond.opcode, cond.args[1]))
                            currentExpr = cond.args[0]
                        }
                        34 -> {
                            frames.addLast(EvalFrame.NotCond)
                            currentCond = cond.args[0]
                        }
                        74 -> if (cond.args.isEmpty()) {
                            condResult = KleeneTruth.TRUE
                        } else {
                            frames.addLast(EvalFrame.AllDiff(cond.args, nextIndex = 1, ArrayList(cond.args.size)))
                            currentExpr = cond.args[0]
                        }
                        else -> {
                            frames.addLast(EvalFrame.TruthOfExpr)
                            currentExpr = cond
                        }
                    }
                }
            } else if (res != null) {
                exprResult = null
                if (frames.isEmpty()) return res
                val value = (res as? EnclosedEvalResult.Value)?.value
                if (value == null) {
                    when (val failed = frames.removeLast()) {
                        is EvalFrame.CommonBody -> finishCommon(failed.index, res)
                        is EvalFrame.CommonLinear -> finishCommon(failed.index, res)
                        is EvalFrame.Piecewise, is EvalFrame.EagerOp, is EvalFrame.CountEq -> exprResult = res
                        else -> condResult = if (res == EnclosedEvalResult.Undefined) {
                            KleeneTruth.UNDEFINED
                        } else {
                            KleeneTruth.INDETERMINATE
                        }
                    }
                    continue
                }
                when (val frame = frames.last()) {
                    is EvalFrame.CommonBody -> {
                        frames.removeLast()
                        val next = nextNonZeroTerm(frame.def.linear, 0)
                        if (next >= 0) {
                            frames.addLast(
                                EvalFrame.CommonLinear(frame.index, frame.def.linear, next, value.box, value.exact),
                            )
                            currentExpr = DirectExpr.Var(frame.def.linear[next].first)
                        } else {
                            val sum = if (frame.def.linear.isEmpty()) value else arith.sumValue(value.box, value.exact)
                            finishCommonValue(frame.index, sum)
                        }
                    }
                    is EvalFrame.CommonLinear -> {
                        val coeff = frame.linear[frame.cursor].second
                        frame.box = arith.addScaledBox(frame.box, coeff, value.box)
                        frame.exact = arith.addScaledExact(frame.exact, coeff, value.exact)
                        val next = nextNonZeroTerm(frame.linear, frame.cursor + 1)
                        if (next >= 0) {
                            frame.cursor = next
                            currentExpr = DirectExpr.Var(frame.linear[next].first)
                        } else {
                            frames.removeLast()
                            finishCommonValue(frame.index, arith.sumValue(frame.box, frame.exact))
                        }
                    }
                    is EvalFrame.Piecewise -> {
                        frames.removeLast()
                        exprResult = arith.evalPiecewise(frame.expr.slopes, frame.expr.breaks, value)
                    }
                    is EvalFrame.EagerOp -> {
                        frame.values.add(value)
                        if (frame.nextIndex < frame.args.size) {
                            currentExpr = frame.args[frame.nextIndex++]
                        } else {
                            frames.removeLast()
                            exprResult = applyEagerOp(frame.opcode, frame.values, arith)
                        }
                    }
                    is EvalFrame.CountEq -> {
                        val target = frame.target
                        if (target == null) frame.target = value
                        val matched = if (target == null) KleeneTruth.FALSE else compareEnclosedEq(value, target)
                        currentExpr = tally(frame, matched)
                    }
                    is EvalFrame.Compare -> {
                        val a = frame.left
                        if (a == null) {
                            frame.left = value
                            currentExpr = frame.right
                        } else {
                            frames.removeLast()
                            condResult = when (frame.opcode) {
                                22 -> kleeneNot(compareEnclosedLe(value, a))
                                23 -> compareEnclosedLe(a, value)
                                24 -> compareEnclosedEq(a, value)
                                28 -> compareEnclosedLe(value, a)
                                29 -> kleeneNot(compareEnclosedLe(a, value))
                                else -> compareEnclosedNe(a, value)
                            }
                        }
                    }
                    is EvalFrame.AllDiff -> {
                        frame.values.add(value)
                        if (frame.nextIndex < frame.args.size) {
                            currentExpr = frame.args[frame.nextIndex++]
                        } else {
                            frames.removeLast()
                            condResult = checkEnclosedAllDifferent(frame.values, arith.checkpoint)
                        }
                    }
                    EvalFrame.TruthOfExpr -> {
                        frames.removeLast()
                        condResult = truthOfEnclosed(value)
                    }
                    else -> error("unexpected expression frame $frame")
                }
            } else {
                val truth = checkNotNull(condResult)
                condResult = null
                if (frames.isEmpty()) return truth
                when (val frame = frames.last()) {
                    is EvalFrame.IfBranch -> {
                        frames.removeLast()
                        when (truth) {
                            KleeneTruth.TRUE -> currentExpr = frame.thenExpr
                            KleeneTruth.FALSE -> currentExpr = frame.elseExpr
                            KleeneTruth.INDETERMINATE -> exprResult = EnclosedEvalResult.Indeterminate
                            KleeneTruth.UNDEFINED -> exprResult = EnclosedEvalResult.Undefined
                        }
                    }
                    is EvalFrame.CountCond -> currentCond = tally(frame, truth)
                    is EvalFrame.ShortCircuit -> if (truth != frame.neutral) {
                        frames.removeLast()
                        condResult = truth
                    } else if (frame.nextIndex < frame.args.size) {
                        currentCond = frame.args[frame.nextIndex++]
                    } else {
                        frames.removeLast()
                        condResult = frame.neutral
                    }
                    EvalFrame.NotCond -> {
                        frames.removeLast()
                        condResult = kleeneNot(truth)
                    }
                    else -> error("unexpected condition frame $frame")
                }
            }
        }
    }

    @Suppress("CyclomaticComplexMethod")
    private fun applyEagerOp(
        opcode: Int,
        values: List<EnclosedValue>,
        arith: EnclosedArithmetic,
    ): EnclosedEvalResult {
        nlUnaryOperator(opcode)?.let { return arith.applyUnary(it, values[0]) }
        return when (opcode) {
            0, 54 -> arith.sum(values)
            1 -> arith.subtract(values[0], values[1])
            2 -> arith.multiply(values[0], values[1])
            3 -> arith.divide(values[0], values[1])
            5 -> arith.evalPower(values[0], values[1])
            6 -> arith.positiveDifference(values[0], values[1])
            11 -> arith.applyExtremum(values, maximum = false)
            12 -> arith.applyExtremum(values, maximum = true)
            13 -> arith.floorOf(values[0])
            15 -> arith.absOf(values[0])
            16 -> arith.negate(values[0])
            48 -> arith.atan2(values[0], values[1])
            82 -> arith.square(values[0])
            else -> EnclosedEvalResult.Undefined
        }
    }

    @Suppress("CyclomaticComplexMethod")
    private fun nlUnaryOperator(opcode: Int): NonlinearOperator? = when (opcode) {
        37 -> NonlinearOperator.Tanh
        38 -> NonlinearOperator.Tan
        39 -> NonlinearOperator.Sqrt
        40 -> NonlinearOperator.Sinh
        41 -> NonlinearOperator.Sin
        42 -> LOG_BASE_10
        43 -> NonlinearOperator.Log
        44 -> NonlinearOperator.Exp
        45 -> NonlinearOperator.Cosh
        46 -> NonlinearOperator.Cos
        47 -> NonlinearOperator.Atanh
        49 -> NonlinearOperator.Atan
        50 -> NonlinearOperator.Asinh
        51 -> NonlinearOperator.Asin
        52 -> NonlinearOperator.Acosh
        53 -> NonlinearOperator.Acos
        79, 85 -> NonlinearOperator.Logistic
        else -> null
    }

    private const val POSITIVE_DIFFERENCE = 6
    private const val ROOT = 39
    private const val LOG = 43
    private val LOG_BASE_10 = NonlinearOperator.LogBase(BigFraction.ofLong(10L))
    private val ZERO = constant(BigFraction.ZERO)
    private val ONE = constant(BigFraction.ONE)
    private val HALF = constant(BigFraction.of(1L, 2L))
    private val UNIT = DirectExpr.Const(BigFraction.ONE, negZero = false)
}

package com.eignex.klause.formats.nl

import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.semantic
import com.eignex.klause.lowering.FunctionSourceLowering
import com.eignex.klause.lowering.PolynomialConditional
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.relation
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction

// Syntax capture validates the document. Direct checking reads the same sections into its own
// expressions and numbers, and may decline a section or opcode without lowering it.
internal abstract class NlSectionReader<E : Any, T, B>(
    input: NlInput,
    protected val exact: Boolean,
    private val validate: Boolean,
) {
    protected val lines = input.records
    protected val header = input.header
    val commonLimit = header.variables + header.commonExpressions
    val bodyRecords = if (validate) LinkedHashMap<Int, E>() else HashMap()
    val logicalRecords = if (validate) LinkedHashMap<Int, E>() else HashMap()
    val jacobian = HashMap<Int, List<T>>()
    var gradient: List<T>? = null
        private set
    var variableBounds: List<B>? = null
        private set
    var rowBounds: List<B>? = null
        private set
    var objectiveRecord: E? = null
        private set
    protected var objectiveSense: ObjectiveSense? = null
        private set

    private val definedCommons = if (validate) IntHashSet() else null

    protected open fun checkpoint() = Unit
    protected abstract fun expression(): E?
    protected abstract fun bound(sides: NlSyntaxBounds, binary: Boolean): B
    protected abstract fun term(column: Int, coefficient: SourceNumber): T
    protected abstract fun common(index: Int, linear: List<T>, negativeZeros: Set<Int>, body: E)

    protected fun isDefined(id: Int): Boolean = id < header.variables || definedCommons?.contains(id) == true

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    fun readSections(): String? {
        var hasColumnCounts = false
        var primalGuess = false
        var dualGuess = false
        while (true) {
            checkpoint()
            val record = lines.next() ?: return null
            when (val tag = record.tag) {
                'b' -> {
                    if (validate && variableBounds != null) record.error("duplicate variable bounds")
                    variableBounds = bounds(record, header.variables, variable = true)
                }
                'r' -> {
                    if (validate && rowBounds != null) record.error("duplicate row bounds")
                    rowBounds = bounds(record, header.rows, variable = false)
                }
                'C', 'L' -> {
                    val index = record.sectionIndex(if (tag == 'C') header.rows else header.logicalRows, 1)
                    val rows = if (tag == 'C') bodyRecords else logicalRecords
                    if (validate && index in rows) {
                        record.error(if (tag == 'C') "duplicate constraint body" else "duplicate logical constraint")
                    }
                    rows[index] = expression() ?: return "unsupported NL opcode in $tag$index"
                }
                'V' -> {
                    val index = record.sectionIndex(commonLimit, 3)
                    if (!readCommon(record, index)) return "unsupported NL opcode in V$index"
                }
                'O' -> {
                    record.sectionIndex(header.objectives, 2)
                    if (validate) objectiveSense = readSense(record)
                    objectiveRecord = expression() ?: return "unsupported NL opcode in O"
                }
                'J' -> {
                    val index = record.sectionIndex(header.rows, 2)
                    if (validate && index in jacobian) record.error("duplicate Jacobian row")
                    jacobian[index] = terms(record.count(1), jacobianOffsets = !hasColumnCounts)
                }
                'G' -> {
                    record.sectionIndex(header.objectives, 2)
                    if (validate && gradient != null) record.error("duplicate objective gradient")
                    gradient = terms(record.count(1), jacobianOffsets = false)
                }
                'k', 'K' -> {
                    if (validate && hasColumnCounts) record.error("duplicate Jacobian column counts")
                    hasColumnCounts = true
                    lines.skipColumnCounts(record, header)
                }
                'x', 'd' -> {
                    val primal = tag == 'x'
                    val duplicate = if (primal) primalGuess else dualGuess
                    if (validate && duplicate) record.error("duplicate initial guess block")
                    if (primal) primalGuess = true else dualGuess = true
                    lines.skipGuess(record, header, exact)
                }
                'S' -> {
                    if (!record.isAdvisorySuffix()) {
                        if (validate) record.error("NL suffix '${record.fields[2]}' is unsupported")
                        return "unsupported NL suffix '${record.fields[2]}'"
                    }
                    lines.skipSuffix(record, header, exact)
                }
                'F' -> {
                    if (validate) record.error("unsupported NL '$tag' record")
                    return "external NL functions are not supported"
                }
                else -> {
                    if (validate) record.error("unknown NL '$tag' record")
                    return "unsupported NL section '$tag'"
                }
            }
        }
    }

    private fun NlLine.sectionIndex(limit: Int, fields: Int): Int {
        if (validate) size(fields)
        return recordIndex(limit)
    }

    private fun readSense(record: NlLine): ObjectiveSense {
        if (objectiveSense != null) record.error("duplicate objective")
        return when (record.count(1)) {
            0 -> ObjectiveSense.MINIMIZE
            1 -> ObjectiveSense.MAXIMIZE
            else -> record.error("invalid objective sense")
        }
    }

    private fun bounds(segment: NlLine, count: Int, variable: Boolean): List<B> {
        if (validate) {
            segment.size(1)
            if (segment.fields.first().length != 1) segment.error("invalid bounds record")
        }
        val bounds = if (validate) ArrayList<B>() else ArrayList(count)
        repeat(count) { index ->
            checkpoint()
            val line = lines.read(if (validate) "bound record" else "bound", NlRecordKind.BOUND)
            val code = if (validate) line.boundCode(variable) else line.count(0)
            if (variable && code == 5) return emptyList()
            val sides = line.readSyntaxBounds(code, exact) ?: return emptyList()
            val pair = sides.complementarity
            if (validate && pair != null && pair.column !in 0 until header.variables) {
                line.error("invalid complementary variable id")
            }
            bounds.add(bound(sides, variable && index in header.binaryColumns))
        }
        return bounds
    }

    private fun NlLine.boundCode(variable: Boolean): Int {
        val code = fields.first()
        when (code) {
            "0" -> size(3)
            "1", "2", "4" -> size(2)
            "3" -> size(1)
            "5" -> {
                if (variable) error("invalid variable bound code")
                size(3)
                if (count(1) > 3) error("invalid complementarity bound flags")
            }
            else -> error("unknown bound code '$code'")
        }
        return code.toInt()
    }

    private fun readCommon(record: NlLine, index: Int): Boolean {
        if (validate && isDefined(index)) record.error("invalid common expression id")
        val negativeZeros = if (validate) HashSet<Int>() else null
        val affine = terms(record.count(1), commonAllowed = true, negativeZeros = negativeZeros)
        record.count(2)
        val body = expression() ?: return false
        definedCommons?.add(index)
        common(index, affine, negativeZeros.orEmpty(), body)
        return true
    }

    private fun terms(
        count: Int,
        commonAllowed: Boolean = false,
        jacobianOffsets: Boolean = false,
        negativeZeros: MutableSet<Int>? = null,
    ): List<T> {
        val seen = if (validate) IntHashSet() else null
        val limit = if (commonAllowed) commonLimit else header.variables
        val terms = ArrayList<T>()
        val kind = if (jacobianOffsets) NlRecordKind.TERM_WITH_OFFSET else NlRecordKind.TERM
        repeat(count) {
            val line = lines.read("linear term", kind)
            val field = if (jacobianOffsets && (header.binary != null || line.fields.size == 3)) 2 else 1
            checkpoint()
            if (validate) line.size(field + 1)
            val column = line.index(0, limit)
            if (seen != null) {
                if (!isDefined(column)) line.error("undefined NL common expression $column")
                if (!seen.add(column)) line.error("duplicate column in a linear term list")
                if (field == 2 && line.longCount(1) >= header.jacobianEntries) {
                    line.error("Jacobian offset is outside the declared range")
                }
            }
            val coefficient = line.number(field, exact)
            if (negativeZeros != null && coefficient.isZero && line.negative(field)) negativeZeros += column
            terms.add(term(column, coefficient))
        }
        return terms
    }
}

internal class NlReader(input: NlInput, private val semantics: EffectiveSourceSemantics) :
    NlSectionReader<NlSyntaxExpr, NlSyntaxTerm, NlSyntaxBounds>(input, !semantics.relaxesFeasibility, validate = true) {
    private val commonRecords = ArrayList<NlCommonRecord>()

    fun read(): NlSyntaxDocument {
        check(readSections() == null)
        val variables = variableBounds ?: if (header.variables == 0) emptyList() else
            nlFormatError("missing variable bounds")
        val bounds = rowBounds ?: if (header.rows == 0) emptyList() else
            nlFormatError("missing row bounds")
        if (jacobian.values.sumOf { it.size.toLong() } != header.jacobianEntries) {
            nlFormatError("Jacobian entry count does not match the header")
        }
        if (gradient.orEmpty().size.toLong() != header.gradientEntries) {
            nlFormatError("objective gradient count does not match the header")
        }
        if (logicalRecords.size != header.logicalRows) {
            nlFormatError("logical row count does not match the header")
        }
        if (commonRecords.size != header.commonExpressions) {
            nlFormatError("common expression count does not match the header")
        }
        if (header.objectives != 0 && objectiveRecord == null) {
            nlFormatError("missing objective definition")
        }
        return NlSyntaxDocument(
            header = header,
            semantics = semantics,
            variableBounds = variables,
            rowBounds = bounds,
            jacobian = jacobian,
            gradient = gradient,
            commonRecords = commonRecords,
            bodyRecords = bodyRecords,
            logicalRecords = logicalRecords,
            objectiveSense = objectiveSense,
            objectiveRecord = objectiveRecord,
        )
    }

    override fun expression(): NlSyntaxExpr = lines.readExpression(
        arity = { line, opcode ->
            line.size(1)
            if (opcode == null) line.error("expected an NL operation number")
            lines.operandCount(opcode, validate = true) ?: line.error("unsupported NL operation $opcode")
        },
        leaf = { line, _ -> readLeaf(line) },
        operation = { frame -> NlSyntaxExpr.Op(frame.line, frame.opcode, frame.values.toList()) },
    )

    private fun readLeaf(line: NlLine): NlSyntaxExpr {
        line.size(1)
        return when (line.tag) {
            'n', 's', 'l' -> {
                if (line.tag != 'n' && line.fields.first().substring(1).toLongOrNull() == null) {
                    line.error("invalid integral NL constant")
                }
                val value = line.taggedNumber(exact)
                val negativeZero = value.isZero && line.taggedNegative()
                NlSyntaxExpr.Const(line, value, negativeZero)
            }

            'v' -> {
                val id = line.recordIndex(commonLimit)
                if (!isDefined(id)) {
                    line.error("undefined NL common expression $id")
                }
                NlSyntaxExpr.Var(line, id)
            }

            else -> line.error("unsupported NL expression '${line.tag}'")
        }
    }

    override fun bound(sides: NlSyntaxBounds, binary: Boolean): NlSyntaxBounds = sides

    override fun term(column: Int, coefficient: SourceNumber): NlSyntaxTerm = NlSyntaxTerm(column, coefficient)

    override fun common(index: Int, linear: List<NlSyntaxTerm>, negativeZeros: Set<Int>, body: NlSyntaxExpr) {
        commonRecords.add(NlCommonRecord(index, linear, negativeZeros, body))
    }
}

internal class NlLowerer(
    private val document: NlSyntaxDocument,
    private val cancellation: ExecutionControl,
) {
    private val header = document.header
    private val semantics = document.semantics
    private val exact = !semantics.relaxesFeasibility
    private val commonLimit = header.variables + header.commonExpressions
    private val bodies = HashMap<Int, NlExpressionValue.Number>(document.bodyRecords.size)
    private val logical = HashMap<Int, NlExpressionValue.Condition>(document.logicalRecords.size)
    private val common = LinkedHashMap<Int, NlExpressionValue.Number>(document.commonRecords.size)
    private val conditionals = ArrayList<PolynomialConditional>()
    private val lowering = PolynomialRealLowering(commonLimit + header.objectives) { conditionals += it }
    private val functions = FunctionSourceLowering(
        lowering, commonLimit + header.objectives, originalBoolCount = 0, cancellation = cancellation,
    )
    private val expressions = NlExpressions(
        exact, header.variables, lowering, functions, common::get, cancellation,
    )
    private var objectiveExpression: NlExpressionValue.Number? = null

    private fun materialize(number: SourceNumber): BigFraction =
        number.toFraction { cancellation.polynomialSourceCheckpoint(it) }

    private fun materializeBounds(bounds: NlSyntaxBounds): NlBounds =
        NlBounds(bounds.lower?.let(::materialize), bounds.upper?.let(::materialize), bounds.complementarity)

    private fun materializeTerms(terms: List<NlSyntaxTerm>?): List<LinearSourceTerm> = terms.orEmpty().map { term ->
        cancellation.polynomialSourceCheckpoint(1L)
        LinearSourceTerm(term.column, materialize(term.coefficient).semantic())
    }

    fun lower(): NlLoweredSource? {
        cancellation.polynomialSourceCheckpoint()
        for (record in document.commonRecords) {
            cancellation.polynomialSourceCheckpoint(1L)
            lowerCommon(record)
        }
        for ((index, expr) in document.bodyRecords) {
            cancellation.polynomialSourceCheckpoint(1L)
            bodies[index] = expressions.number(expr)
        }
        for ((index, expr) in document.logicalRecords) {
            cancellation.polynomialSourceCheckpoint(1L)
            logical[index] = expressions.condition(expr)
        }
        document.objectiveRecord?.let { expr ->
            cancellation.polynomialSourceCheckpoint(1L)
            objectiveExpression = expressions.number(expr)
        }
        return capture()
    }

    private fun lowerCommon(record: NlCommonRecord) {
        val value = expressions.number(record.body)
        val affine = materializeTerms(record.affine)
        val combined = combineNlTerms(value.expression, affine)
        val negativeZero = if (affine.isEmpty()) value.negativeZero
        else commonNegativeZero(value, affine, record.negativeCoefficients)
        val dependencies = buildList {
            add(value.domain)
            for (term in affine) {
                if (term.coefficient == SemanticRational.ZERO) continue
                val target = common[term.column] ?: continue
                if (exact) add(target.domain)
                else if (!target.domain.total) add(NlDomain.Reference(term.column))
            }
        }
        // The defining equality and its domain are required only where the reference is evaluated.
        val coordinate = PolynomialExpression.Variable(SourceRealId(record.id))
        val domain = if (!exact) expressions.domains(dependencies) else {
            NlDomain.Exact(and(dependencies.map { it.formula } + relation(coordinate, PolynomialRelation.EQ, combined)))
        }
        common[record.id] = NlExpressionValue.Number(if (exact) coordinate else combined, domain, negativeZero)
    }

    private fun capture(): NlLoweredSource? {
        val binaryColumns = header.binaryColumns.toSet()
        val declarations = document.variableBounds.mapIndexed { index, rawRange ->
            cancellation.polynomialSourceCheckpoint(1L)
            val range = materializeBounds(rawRange)
            val lower = range.lower?.semantic()
            val upper = range.upper?.semantic()
            if (index in binaryColumns) LinearSourceVariable(
                "x$index", true,
                maxOf(lower ?: SemanticRational.ZERO, SemanticRational.ZERO),
                minOf(upper ?: SemanticRational.ONE, SemanticRational.ONE),
            ) else LinearSourceVariable("x$index", header.isInteger(index), lower, upper)
        }
        val rowBounds = document.rowBounds.map { rawRange ->
            cancellation.polynomialSourceCheckpoint(1L)
            materializeBounds(rawRange)
        }
        for (range in rowBounds) {
            cancellation.polynomialSourceCheckpoint(1L)
            val complementarity = range.complementarity ?: continue
            complementarity.validate(declarations[complementarity.column])
        }
        if (header.affine && (bodies.values.any { expressions.affineConstant(it) == null } ||
                objectiveExpression?.let { expressions.affineConstant(it) == null } == true)
        ) {
            nlFormatError("nonconstant expression in an affine NL model")
        }
        expressions.validateVariablePowerBases(declarations)
        if (!header.affine || rowBounds.any { it.complementarity != null }) {
            if (!exact) return captureNumericalPolynomial(declarations, binaryColumns, rowBounds)
            return capturePolynomial(declarations, rowBounds)
        }
        val rows = rowBounds.mapIndexed { index, range ->
            cancellation.polynomialSourceCheckpoint(1L)
            val offset = bodies[index]?.let { requireNotNull(expressions.affineConstant(it)) } ?: BigFraction.ZERO
            LinearSourceRow(
                materializeTerms(document.jacobian[index]),
                range.lower?.let { (it - offset).semantic() },
                range.upper?.let { (it - offset).semantic() },
            )
        }
        val objective = if (header.objectives == 0) null else {
            val sense = document.objectiveSense ?: nlFormatError("missing objective definition")
            val constant = requireNotNull(objectiveExpression?.let(expressions::affineConstant))
            LinearSourceObjective(materializeTerms(document.gradient), constant.semantic(), sense)
        }
        return NlLoweredSource(
            LinearSourceProblem(declarations, rows, objective, semantics, binaryColumns),
            objective = null,
            sense = objective?.sense,
        )
    }

    private fun captureNumericalPolynomial(
        declarations: List<LinearSourceVariable>,
        binaryColumns: Set<Int>,
        bounds: List<NlBounds>,
    ): NlLoweredSource? {
        val rows = bounds.mapIndexed { id, sides ->
            cancellation.polynomialSourceCheckpoint(1L)
            LinearSourceRow(materializeTerms(document.jacobian[id]), sides.lower?.semantic(), sides.upper?.semantic())
        }
        val cost = document.objectiveSense?.let {
            LinearSourceObjective(materializeTerms(document.gradient), sense = it)
        }
        val affine = LinearSourceProblem(declarations, rows, cost, semantics, binaryColumns)
        val checkAuxiliaries = conditionals.isNotEmpty() || functions.hasFunctions
        val model = NlNumericalBuilder(affine, common, checkAuxiliaries, cancellation).build(
            bodies, bounds, logical.entries.sortedBy { it.key }.map { it.value }, objectiveExpression,
        ) ?: return null
        return NlLoweredSource(model, objective = null, sense = document.objectiveSense)
    }

    private fun capturePolynomial(
        declarations: List<LinearSourceVariable>,
        bounds: List<NlBounds>,
    ): NlLoweredSource {
        val model = NlPolynomialModel(declarations, header.commonExpressions, lowering)
        for ((index, range) in bounds.withIndex()) {
            cancellation.polynomialSourceCheckpoint(1L)
            if (range.lower == null && range.upper == null && range.complementarity == null) continue
            val expression = bodies[index]
            expression?.let { model.addLogical(it.domain.formula) }
            val body = combineNlTerms(
                expression?.expression ?: constant(BigFraction.ZERO), materializeTerms(document.jacobian[index]),
            )
            model.addRow(body, range)
        }
        logical.entries.sortedBy { it.key }.forEach { (_, row) ->
            cancellation.polynomialSourceCheckpoint(1L)
            model.addLogical(and(listOf(row.domain.formula, row.formula)))
        }
        val objective = objectiveExpression?.let {
            model.addLogical(it.domain.formula)
            val terms = materializeTerms(document.gradient).filterNot { term ->
                term.coefficient == SemanticRational.ZERO
            }
            combineNlTerms(it.expression, terms)
        }
        if (functions.hasFunctions) {
            conditionals.forEach(functions::capture)
            val order = objective?.let(expressions::objectiveOrder)
            return model.finishFunctions(objective, document.objectiveSense, semantics, functions, order)
        }
        return model.finish(objective, document.objectiveSense, semantics)
    }

    private fun commonNegativeZero(
        value: NlExpressionValue.Number,
        affine: List<LinearSourceTerm>,
        negativeCoefficients: Set<Int>,
    ): PolynomialRealFormula? {
        val positiveZero = PolynomialRealFormula.Constant(false)
        if (value.negativeZero == positiveZero) return positiveZero
        val signs = affine.map { term ->
            val column = PolynomialExpression.Variable(SourceRealId(term.column))
            val defined = common[term.column]
            val sign = if (defined == null) positiveZero else defined.negativeZero
            val operand = NlExpressionValue.Number(column, negativeZero = sign)
            val fraction = term.coefficient.fraction()
            val coefficient = NlExpressionValue.Number(
                constant(fraction),
                negativeZero = PolynomialRealFormula.Constant(term.column in negativeCoefficients),
            )
            val productZero = if (fraction.isZero) PolynomialRealFormula.Constant(true) else nlIsZero(column)
            nlSignedZero(productZero, operand, coefficient)
        }
        return nlAllSigns(listOf(value.negativeZero) + signs)
    }
}

private fun NlComplementarity.validate(declaration: LinearSourceVariable) {
    if (lower != (declaration.lower != null) || upper != (declaration.upper != null)) {
        nlFormatError("complementarity flags disagree with the bounds on '${declaration.name}'")
    }
}

internal fun nlFormatError(message: String): Nothing = throw AmplNlFormatException(message)

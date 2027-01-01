package com.eignex.klause.formats.nl

import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialDistinct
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
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.not
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.relation
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayDeque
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

    fun lower(): NlLoweredSource {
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
        if (!exact) {
            val affineDomains = affine.mapNotNull { term ->
                val target = if (term.coefficient != SemanticRational.ZERO) common[term.column] else null
                if (target != null && !expressions.isTotalDomain(target.domain)) {
                    expressions.commonReferenceDomain(term.column)
                } else null
            }
            val domain = if (affineDomains.isEmpty()) value.domain else and(listOf(value.domain) + affineDomains)
            common[record.id] = value.copy(expression = combined, domain = domain, negativeZero = negativeZero)
            return
        }
        // The defining equality and its domain are required only where the reference is evaluated.
        val coordinate = PolynomialExpression.Variable(SourceRealId(record.id))
        val domain = buildList {
            add(value.domain)
            for (term in affine) {
                if (term.coefficient != SemanticRational.ZERO) common[term.column]?.let { add(it.domain) }
            }
            add(relation(coordinate, PolynomialRelation.EQ, combined))
        }
        common[record.id] = NlExpressionValue.Number(coordinate, and(domain), negativeZero)
    }

    private fun capture(): NlLoweredSource {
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
    ): NlLoweredSource {
        val logicalRows = logical.entries.sortedBy { it.key }.map { (_, row) ->
            cancellation.polynomialSourceCheckpoint(1L)
            val captured = numericalDomain(row.domain)
            validateNumericalCoordinates(
                numericalLogicalOperands(row.formula), captured.definitions, captured.commonUses,
            )
            NlNumericalLogicalRow(row.formula, captured.definitions, captured.commonUses)
        }
        val constrainedBodies = LinkedHashMap<Int, NlNumericalExpression>()
        val complementaryRows = LinkedHashMap<Int, NlComplementarity>()
        val rows = bounds.mapIndexed { id, sides ->
            cancellation.polynomialSourceCheckpoint(1L)
            sides.complementarity?.let { complementaryRows[id] = it }
            if (sides.lower != null || sides.upper != null || sides.complementarity != null) {
                bodies[id]?.let { constrainedBodies[id] = it.numericalPolynomial() }
            }
            LinearSourceRow(materializeTerms(document.jacobian[id]), sides.lower?.semantic(), sides.upper?.semantic())
        }
        val numericalObjective = objectiveExpression?.numericalPolynomial()
        val activeCommons = activeNumericalCommonDefinitions(
            constrainedBodies.values, logicalRows, numericalObjective,
        )
        val affineCost = document.objectiveSense?.let {
            LinearSourceObjective(materializeTerms(document.gradient), sense = it)
        }
        val affine = LinearSourceProblem(declarations, rows, affineCost, semantics, binaryColumns)
        val source = NlNumericalPolynomialSource(
            affine, activeCommons.definitions, constrainedBodies, complementaryRows, logicalRows,
            numericalObjective, activeCommons.unconditional,
        )
        return NlLoweredSource(source, objective = null, sense = document.objectiveSense)
    }

    private data class ActiveNumericalCommons(
        val definitions: Map<Int, NlNumericalExpression>,
        val unconditional: Set<Int>,
    )

    private data class NumericalDomainCapture(
        val definitions: List<NlNumericalDefinition>,
        val commonUses: List<NlCommonUse>,
    )

    // Tracks both coordinate reachability and whether each common expression is evaluated unconditionally.
    private fun activeNumericalCommonDefinitions(
        activeBodies: Collection<NlNumericalExpression>,
        logicalRows: List<NlNumericalLogicalRow>,
        numericalObjective: NlNumericalExpression?,
    ): ActiveNumericalCommons {
        if (common.isEmpty()) return ActiveNumericalCommons(emptyMap(), emptySet())
        val required = IntHashSet()
        val unconditional = HashSet<Int>()
        val built = HashMap<Int, NlNumericalExpression>()
        val pending = IntArrayDeque()
        val visitedExpressions = HashSet<PolynomialExpression>()
        val visitedFormulas = HashSet<PolynomialRealFormula>()
        val visitedGuards = HashSet<NlEvaluationGuard>()
        fun requireCommon(id: Int, always: Boolean = false) {
            if (id !in common) return
            val newlyRequired = required.add(id)
            val newlyUnconditional = always && unconditional.add(id)
            if (newlyRequired || newlyUnconditional) pending.addLast(id)
        }
        fun scanExpression(expr: PolynomialExpression) {
            if (!visitedExpressions.add(expr)) return
            val stack = ArrayDeque<PolynomialExpression>()
            stack.addLast(expr)
            while (stack.isNotEmpty()) {
                cancellation.polynomialSourceCheckpoint(1L)
                val node = stack.removeLast()
                if (node is PolynomialExpression.Variable) requireCommon(node.id.index)
                node.children().forEach { if (visitedExpressions.add(it)) stack.addLast(it) }
            }
        }
        fun scanFormula(formula: PolynomialRealFormula) {
            if (!visitedFormulas.add(formula)) return
            for (operand in numericalLogicalOperands(formula)) scanExpression(operand)
        }
        fun scanGuard(initial: NlEvaluationGuard?) {
            var guard = initial
            while (guard != null && visitedGuards.add(guard)) {
                cancellation.polynomialSourceCheckpoint(1L)
                scanFormula(guard.condition)
                guard = guard.parent
            }
        }
        fun scanDefinitions(list: List<NlNumericalDefinition>) {
            for (def in list) {
                def.operands.forEach(::scanExpression)
                if (def is NlNumericalDefinition.Partial) scanGuard(def.activeWhen)
                def.conditions.forEach(::scanFormula)
            }
        }
        fun scanCommonUses(uses: List<NlCommonUse>, callerUnconditional: Boolean) {
            for (use in uses) {
                requireCommon(use.commonId, always = callerUnconditional && use.activeWhen == null)
                scanGuard(use.activeWhen)
            }
        }
        for (body in activeBodies) {
            scanExpression(body.expression)
            scanDefinitions(body.definitions)
            scanCommonUses(body.commonUses, callerUnconditional = true)
        }
        for (row in logicalRows) {
            scanFormula(row.formula)
            scanDefinitions(row.definitions)
            scanCommonUses(row.commonUses, callerUnconditional = true)
        }
        numericalObjective?.let {
            scanExpression(it.expression)
            scanDefinitions(it.definitions)
            scanCommonUses(it.commonUses, callerUnconditional = true)
        }
        while (pending.isNotEmpty()) {
            val id = pending.removeLast()
            cancellation.polynomialSourceCheckpoint(1L)
            val numerical = built.getOrPut(id) {
                val builtExpr = common.getValue(id).numericalPolynomial()
                scanExpression(builtExpr.expression)
                scanDefinitions(builtExpr.definitions)
                builtExpr
            }
            scanCommonUses(numerical.commonUses, callerUnconditional = id in unconditional)
        }
        val ordered = LinkedHashMap<Int, NlNumericalExpression>(built.size)
        for (id in common.keys) built[id]?.let { ordered[id] = it }
        return ActiveNumericalCommons(ordered, unconditional)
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
            expression?.let { model.addLogical(it.domain) }
            val body = combineNlTerms(
                expression?.expression ?: constant(BigFraction.ZERO), materializeTerms(document.jacobian[index]),
            )
            model.addRow(body, range)
        }
        logical.entries.sortedBy { it.key }.forEach { (_, row) ->
            cancellation.polynomialSourceCheckpoint(1L)
            model.addLogical(and(listOf(row.domain, row.formula)))
        }
        val objective = objectiveExpression?.let {
            model.addLogical(it.domain)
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

    private fun numericalLogicalOperands(formula: PolynomialRealFormula): List<PolynomialExpression> {
        val work = ArrayDeque<PolynomialRealFormula>()
        val visited = HashSet<PolynomialRealFormula>()
        val operands = ArrayList<PolynomialExpression>()
        work.addLast(formula)
        while (work.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1L)
            val node = work.removeLast()
            if (!visited.add(node)) continue
            when (node) {
                is PolynomialRealFormula.Constant -> Unit
                is PolynomialRealFormula.Not -> work.addLast(node.operand)
                is PolynomialRealFormula.And -> work.addAll(node.operands)
                is PolynomialRealFormula.Or -> work.addAll(node.operands)
                is PolynomialRealFormula.Atom -> {
                    operands += node.left
                    operands += node.right
                }
                is PolynomialDistinct -> operands += node.operands
                else -> nlFormatError("unsupported numerical logical row")
            }
        }
        return operands
    }

    private fun NlExpressionValue.Number.numericalPolynomial(): NlNumericalExpression {
        val captured = numericalDomain(domain)
        if (conditionals.isNotEmpty() || functions.hasFunctions ||
            captured.definitions.isNotEmpty() || captured.commonUses.isNotEmpty()
        ) {
            validateNumericalCoordinates(listOf(expression), captured.definitions, captured.commonUses)
        }
        return NlNumericalExpression(expression, captured.definitions, captured.commonUses)
    }

    private fun numericalDomain(domain: PolynomialRealFormula): NumericalDomainCapture {
        val definitions = ArrayList<NlNumericalDefinition>()
        val commonUses = ArrayList<NlCommonUse>()
        val domains = ArrayDeque<Pair<PolynomialRealFormula, NlEvaluationGuard?>>()
        val visited = HashSet<Pair<PolynomialRealFormula, NlEvaluationGuard?>>()
        val always = PolynomialRealFormula.Constant(true)
        domains.addLast(domain to null)
        while (domains.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1L)
            val scoped = domains.removeLast()
            if (!visited.add(scoped)) continue
            val (current, active) = scoped
            val definition = expressions.numericalDefinition(current)
            if (definition != null) {
                definitions += if (definition is NlNumericalDefinition.Partial && active != null) {
                    definition.guardedBy(active)
                } else definition
                continue
            }
            val commonId = expressions.commonReference(current)
            if (commonId != null) {
                commonUses += NlCommonUse(commonId, active)
                continue
            }
            if (current == always) continue
            val branches = expressions.numericalBranches(current)
            when {
                branches != null -> {
                    domains.addLast(branches.whenFalse to NlEvaluationGuard(not(branches.condition), active))
                    domains.addLast(branches.whenTrue to NlEvaluationGuard(branches.condition, active))
                }
                current is PolynomialRealFormula.And ->
                    for (operand in current.operands.asReversed()) domains.addLast(operand to active)
                else -> nlFormatError("unsupported NL expression domain under positive feasibility tolerance")
            }
        }
        return NumericalDomainCapture(definitions, commonUses)
    }

    private fun validateNumericalCoordinates(
        expressions: List<PolynomialExpression>,
        definitions: List<NlNumericalDefinition>,
        commonUses: List<NlCommonUse>,
    ) {
        val work = ArrayDeque<PolynomialExpression>()
        val visited = HashSet<PolynomialExpression>()
        val guards = HashSet<NlEvaluationGuard>()
        val defined = definitions.mapTo(HashSet()) { it.id }
        fun scanGuard(initial: NlEvaluationGuard?) {
            var guard = initial
            while (guard != null && guards.add(guard)) {
                work.addAll(numericalLogicalOperands(guard.condition))
                guard = guard.parent
            }
        }
        for (definition in definitions) {
            cancellation.polynomialSourceCheckpoint(1L)
            work.addAll(definition.operands)
            if (definition is NlNumericalDefinition.Partial) scanGuard(definition.activeWhen)
            definition.conditions.forEach { work.addAll(numericalLogicalOperands(it)) }
        }
        for (use in commonUses) {
            cancellation.polynomialSourceCheckpoint(1L)
            scanGuard(use.activeWhen)
        }
        work.addAll(expressions)
        while (work.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1L)
            val node = work.removeLast()
            if (!visited.add(node)) continue
            if (node is PolynomialExpression.Variable && node.id.index >= commonLimit && node.id.index !in defined) {
                nlFormatError("conditionals and analytic functions require zero feasibility tolerance")
            }
            work.addAll(node.children())
        }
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

private fun nlFormatError(message: String): Nothing = throw AmplNlFormatException(message)

package com.eignex.klause.formats.nl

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
import com.eignex.klause.lowering.FunctionSourceLowering
import com.eignex.klause.lowering.PolynomialConditional
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.not
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.relation
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class NlReader(
    private val lines: NlRecords,
    private val header: NlHeader,
    private val semantics: EffectiveSourceSemantics,
) {
    private val exact = !semantics.relaxesFeasibility
    private val commonLimit = header.variables + header.commonExpressions
    private val definedCommons = HashSet<Int>()
    private val commonRecords = ArrayList<NlCommonRecord>()
    private val bodyRecords = LinkedHashMap<Int, NlSyntaxExpr>()
    private val logicalRecords = LinkedHashMap<Int, NlSyntaxExpr>()
    private val jacobian = HashMap<Int, List<LinearSourceTerm>>()
    private var gradient: List<LinearSourceTerm>? = null
    private var variableBounds: List<NlBounds>? = null
    private var rowBounds: List<NlBounds>? = null
    private var objectiveSense: ObjectiveSense? = null
    private var objectiveRecord: NlSyntaxExpr? = null
    private var hasColumnCounts = false
    private var primalGuess = false
    private var dualGuess = false

    fun read(): NlSyntaxDocument {
        var record = lines.next()
        while (record != null) {
            when (record.tag) {
                'b' -> {
                    if (variableBounds != null) record.error("duplicate variable bounds")
                    variableBounds = bounds(record, header.variables, variable = true)
                }

                'r' -> {
                    if (rowBounds != null) record.error("duplicate row bounds")
                    rowBounds = bounds(record, header.rows, variable = false)
                }

                'C' -> readBody(record)
                'O' -> readObjective(record)
                'J' -> readJacobian(record)
                'G' -> readGradient(record)
                'k', 'K' -> readColumnCounts(record)
                'x', 'd' -> readGuess(record)
                'S' -> readSuffix(record)
                'L' -> readLogical(record)
                'V' -> readCommon(record)
                'F' -> record.error("unsupported NL '${record.tag}' record")
                else -> record.error("unknown NL '${record.tag}' record")
            }
            record = lines.next()
        }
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

    private fun readSyntaxExpr(): NlSyntaxExpr = lines.readExpression(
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
                val value = line.taggedFraction(exact)
                val negativeZero = value.isZero && line.taggedNegative()
                NlSyntaxExpr.Const(line, value, negativeZero)
            }

            'v' -> {
                val id = line.recordIndex(commonLimit)
                if (id >= header.variables && id !in definedCommons) {
                    line.error("undefined NL common expression $id")
                }
                NlSyntaxExpr.Var(line, id)
            }

            else -> line.error("unsupported NL expression '${line.tag}'")
        }
    }

    private fun bounds(segment: NlLine, count: Int, variable: Boolean): List<NlBounds> {
        segment.size(1)
        if (segment.fields.first().length != 1) segment.error("invalid bounds record")
        val bounds = ArrayList<NlBounds>()
        repeat(count) {
            val bound = lines.read("bound record", NlRecordKind.BOUND)
            val code = bound.fields.first()
            when (code) {
                "0" -> bound.size(3)
                "1", "2", "4" -> bound.size(2)
                "3" -> bound.size(1)
                "5" -> {
                    if (variable) bound.error("invalid variable bound code")
                    bound.size(3)
                    if (bound.count(1) > 3) bound.error("invalid complementarity bound flags")
                }
                else -> bound.error("unknown bound code '$code'")
            }
            val sides = checkNotNull(bound.readBounds(code.toInt(), exact))
            val pair = sides.complementarity
            if (pair != null && pair.column !in 0 until header.variables) {
                bound.error("invalid complementary variable id")
            }
            bounds.add(sides)
        }
        return bounds
    }

    private fun isDefined(coordinate: Int): Boolean = coordinate < header.variables || coordinate in definedCommons

    private fun readLogical(record: NlLine) {
        record.size(1)
        val index = record.recordIndex(header.logicalRows)
        if (index in logicalRecords) record.error("duplicate logical constraint")
        logicalRecords[index] = readSyntaxExpr()
    }

    private fun readCommon(record: NlLine) {
        record.size(3)
        val index = record.recordIndex(commonLimit)
        if (index < header.variables || index in definedCommons) record.error("invalid common expression id")
        val negativeCoefficients = HashSet<Int>()
        val affine = terms(record.count(1), commonAllowed = true, negativeZeros = negativeCoefficients)
        record.count(2)
        val body = readSyntaxExpr()
        definedCommons.add(index)
        commonRecords.add(NlCommonRecord(index, affine, negativeCoefficients, body))
    }

    private fun readBody(record: NlLine) {
        record.size(1)
        val index = record.recordIndex(header.rows)
        if (index in bodyRecords) record.error("duplicate constraint body")
        bodyRecords[index] = readSyntaxExpr()
    }

    private fun readObjective(record: NlLine) {
        record.size(2)
        record.recordIndex(header.objectives)
        if (objectiveSense != null) record.error("duplicate objective")
        objectiveSense = when (record.count(1)) {
            0 -> ObjectiveSense.MINIMIZE
            1 -> ObjectiveSense.MAXIMIZE
            else -> record.error("invalid objective sense")
        }
        objectiveRecord = readSyntaxExpr()
    }

    private fun readJacobian(record: NlLine) {
        record.size(2)
        val index = record.recordIndex(header.rows)
        if (index in jacobian) record.error("duplicate Jacobian row")
        jacobian[index] = terms(record.count(1), jacobianOffsets = !hasColumnCounts)
    }

    private fun readGradient(record: NlLine) {
        record.size(2)
        record.recordIndex(header.objectives)
        if (gradient != null) record.error("duplicate objective gradient")
        gradient = terms(record.count(1))
    }

    private fun terms(
        count: Int,
        commonAllowed: Boolean = false,
        jacobianOffsets: Boolean = false,
        negativeZeros: MutableSet<Int>? = null,
    ): List<LinearSourceTerm> {
        val seen = HashSet<Int>()
        return lines.readTerms(count, header.binary != null, jacobianOffsets) { term, coefficientField ->
            term.size(coefficientField + 1)
            val index = term.index(0, if (commonAllowed) commonLimit else header.variables)
            if (!isDefined(index)) term.error("undefined NL common expression $index")
            if (!seen.add(index)) term.error("duplicate column in a linear term list")
            if (coefficientField == 2 && term.longCount(1) >= header.jacobianEntries) {
                term.error("Jacobian offset is outside the declared range")
            }
            val coefficient = term.fraction(coefficientField, exact)
            if (negativeZeros != null && coefficient.isZero && term.negative(coefficientField)) {
                negativeZeros += index
            }
            LinearSourceTerm(index, coefficient.semantic())
        }
    }

    private fun readColumnCounts(record: NlLine) {
        record.size(1)
        if (hasColumnCounts) record.error("duplicate Jacobian column counts")
        hasColumnCounts = true
        val count = record.fields.first().substring(1).toIntOrNull()
        if (count != header.variables - 1 || count < 0) record.error("invalid Jacobian column count")
        repeat(count) {
            val size = lines.read("Jacobian column size", NlRecordKind.WORD)
            size.size(1)
            size.longCount(0)
        }
    }

    private fun readGuess(record: NlLine) {
        record.size(1)
        val primal = record.tag == 'x'
        if (if (primal) primalGuess else dualGuess) record.error("duplicate initial guess block")
        if (primal) primalGuess = true else dualGuess = true
        val limit = if (primal) header.variables else header.rows
        val count = record.fields.first().substring(1).toIntOrNull()?.takeIf { it in 0..limit }
            ?: record.error("invalid number of initial guesses")
        repeat(count) {
            val guess = lines.read("initial guess", NlRecordKind.TERM)
            guess.size(2)
            guess.index(0, limit)
            guess.fraction(1, exact)
        }
    }

    private fun readSuffix(record: NlLine) {
        record.size(3)
        val name = record.fields[2]
        if (name !in ADVISORY_SUFFIXES) record.error("NL suffix '$name' is unsupported")
        val kind = record.fields.first().substring(1).toIntOrNull()?.takeIf { it in 0..7 }
            ?: record.error("invalid suffix kind")
        val limit = when (kind and 3) {
            0 -> header.variables
            1 -> header.rows + header.logicalRows
            2 -> header.objectives
            else -> 1
        }
        val valueKind = if (kind and 4 == 0) NlRecordKind.INTEGER_TERM else NlRecordKind.TERM
        repeat(record.count(1)) {
            val entry = lines.read("suffix value", valueKind)
            entry.size(2)
            entry.index(0, limit)
            entry.fraction(1, exact)
        }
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
        val combined = combineNlTerms(value.expression, record.affine)
        val negativeZero = if (record.affine.isEmpty()) value.negativeZero
        else commonNegativeZero(value, record.affine, record.negativeCoefficients)
        if (!exact) {
            common[record.id] = value.copy(expression = combined, negativeZero = negativeZero)
            return
        }
        // The defining equality and its domain are required only where the reference is evaluated.
        val coordinate = PolynomialExpression.Variable(SourceRealId(record.id))
        val domain = buildList {
            add(value.domain)
            for (term in record.affine) {
                if (term.coefficient != SemanticRational.ZERO) common[term.column]?.let { add(it.domain) }
            }
            add(relation(coordinate, PolynomialRelation.EQ, combined))
        }
        common[record.id] = NlExpressionValue.Number(coordinate, and(domain), negativeZero)
    }

    private fun capture(): NlLoweredSource {
        val binaryColumns = header.binaryColumns.toSet()
        val declarations = document.variableBounds.mapIndexed { index, range ->
            cancellation.polynomialSourceCheckpoint(1L)
            val lower = range.lower?.semantic()
            val upper = range.upper?.semantic()
            if (index in binaryColumns) LinearSourceVariable(
                "x$index", true,
                maxOf(lower ?: SemanticRational.ZERO, SemanticRational.ZERO),
                minOf(upper ?: SemanticRational.ONE, SemanticRational.ONE),
            ) else LinearSourceVariable("x$index", header.isInteger(index), lower, upper)
        }
        for (range in document.rowBounds) {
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
        if (!header.affine || document.rowBounds.any { it.complementarity != null }) {
            if (!exact) return captureNumericalPolynomial(declarations, binaryColumns, document.rowBounds)
            return capturePolynomial(declarations, document.rowBounds)
        }
        val rows = document.rowBounds.mapIndexed { index, range ->
            cancellation.polynomialSourceCheckpoint(1L)
            val offset = bodies[index]?.let { requireNotNull(expressions.affineConstant(it)) } ?: BigFraction.ZERO
            LinearSourceRow(
                document.jacobian[index].orEmpty(),
                range.lower?.let { (it - offset).semantic() },
                range.upper?.let { (it - offset).semantic() },
            )
        }
        val objective = if (header.objectives == 0) null else {
            val sense = document.objectiveSense ?: nlFormatError("missing objective definition")
            val constant = requireNotNull(objectiveExpression?.let(expressions::affineConstant))
            LinearSourceObjective(document.gradient.orEmpty(), constant.semantic(), sense)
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
            val definitions = numericalDefinitions(row.domain)
            validateNumericalCoordinates(numericalLogicalOperands(row.formula), definitions)
            NlNumericalLogicalRow(row.formula, definitions)
        }
        val constrainedBodies = LinkedHashMap<Int, NlNumericalExpression>()
        val complementaryRows = LinkedHashMap<Int, NlComplementarity>()
        val rows = bounds.mapIndexed { id, sides ->
            cancellation.polynomialSourceCheckpoint(1L)
            sides.complementarity?.let { complementaryRows[id] = it }
            if (sides.lower != null || sides.upper != null || sides.complementarity != null) {
                bodies[id]?.let { constrainedBodies[id] = it.numericalPolynomial() }
            }
            LinearSourceRow(document.jacobian[id].orEmpty(), sides.lower?.semantic(), sides.upper?.semantic())
        }
        val numericalObjective = objectiveExpression?.numericalPolynomial()
        val definitions = activeNumericalCommonDefinitions(
            bounds, constrainedBodies.values, logicalRows, numericalObjective,
        )
        val affineCost = document.objectiveSense?.let { LinearSourceObjective(document.gradient.orEmpty(), sense = it) }
        val affine = LinearSourceProblem(declarations, rows, affineCost, semantics, binaryColumns)
        val source = NlNumericalPolynomialSource(
            affine, definitions, constrainedBodies, complementaryRows, logicalRows,
            numericalObjective,
        )
        return NlLoweredSource(source, objective = null, sense = document.objectiveSense)
    }

    // Match witness checking on active syntax before folding while closing over signed-zero coordinate references.
    private fun activeNumericalCommonDefinitions(
        bounds: List<NlBounds>,
        activeBodies: Collection<NlNumericalExpression>,
        logicalRows: List<NlNumericalLogicalRow>,
        numericalObjective: NlNumericalExpression?,
    ): Map<Int, NlNumericalExpression> {
        if (common.isEmpty()) return emptyMap()
        val recordsById = document.commonRecords.associateBy { it.id }
        val required = HashSet<Int>()
        val built = HashMap<Int, NlNumericalExpression>()
        val pending = ArrayDeque<Int>()
        val syntaxStack = ArrayDeque<NlSyntaxExpr>()
        val visitedExpressions = HashSet<PolynomialExpression>()
        val visitedFormulas = HashSet<PolynomialRealFormula>()
        val visitedGuards = HashSet<NlEvaluationGuard>()
        fun requireCommon(id: Int) {
            if (id in common && required.add(id)) pending.addLast(id)
        }
        fun visitSyntax(expr: NlSyntaxExpr) {
            syntaxStack.addLast(expr)
            while (syntaxStack.isNotEmpty()) {
                cancellation.polynomialSourceCheckpoint(1L)
                when (val node = syntaxStack.removeLast()) {
                    is NlSyntaxExpr.Const -> Unit
                    is NlSyntaxExpr.Var -> requireCommon(node.id)
                    is NlSyntaxExpr.Op -> node.operands.forEach(syntaxStack::addLast)
                }
            }
        }
        fun scanExpression(expr: PolynomialExpression) {
            if (!visitedExpressions.add(expr)) return
            val stack = ArrayDeque<PolynomialExpression>()
            stack.addLast(expr)
            while (stack.isNotEmpty()) {
                cancellation.polynomialSourceCheckpoint(1L)
                when (val node = stack.removeLast()) {
                    is PolynomialExpression.Constant -> Unit
                    is PolynomialExpression.Variable -> requireCommon(node.id.index)
                    is PolynomialExpression.Power -> if (visitedExpressions.add(node.base)) stack.addLast(node.base)
                    is PolynomialExpression.Product -> node.operands.forEach {
                        if (visitedExpressions.add(it)) stack.addLast(it)
                    }
                    is PolynomialExpression.Sum -> node.operands.forEach {
                        if (visitedExpressions.add(it)) stack.addLast(it)
                    }
                }
            }
        }
        fun scanFormula(formula: PolynomialRealFormula) {
            if (!visitedFormulas.add(formula)) return
            for (operand in numericalLogicalOperands(formula)) scanExpression(operand)
        }
        fun scanDefinitions(list: List<NlNumericalDefinition>) {
            for (def in list) {
                def.operands.forEach(::scanExpression)
                if (def is NlNumericalDefinition.Partial) {
                    var guard = def.activeWhen
                    while (guard != null && visitedGuards.add(guard)) {
                        cancellation.polynomialSourceCheckpoint(1L)
                        scanFormula(guard.condition)
                        guard = guard.parent
                    }
                }
                when (def) {
                    is NlNumericalDefinition.Domain -> scanFormula(def.condition)
                    is NlNumericalDefinition.Selection -> scanFormula(def.condition)
                    is NlNumericalDefinition.Atan2 -> {
                        def.negativeZeroOrdinate?.let(::scanFormula)
                        def.negativeZeroAbscissa?.let(::scanFormula)
                    }
                    else -> Unit
                }
            }
        }
        for ((index, expr) in document.bodyRecords) {
            val sides = bounds[index]
            if (sides.lower != null || sides.upper != null || sides.complementarity != null) visitSyntax(expr)
        }
        for (expr in document.logicalRecords.values) visitSyntax(expr)
        document.objectiveRecord?.let(::visitSyntax)
        for (body in activeBodies) scanDefinitions(body.definitions)
        for (row in logicalRows) scanDefinitions(row.definitions)
        numericalObjective?.let { scanDefinitions(it.definitions) }
        while (pending.isNotEmpty()) {
            val id = pending.removeLast()
            if (id in built) continue
            cancellation.polynomialSourceCheckpoint(1L)
            recordsById[id]?.let { record ->
                visitSyntax(record.body)
                for (term in record.affine) {
                    if (term.coefficient != SemanticRational.ZERO) requireCommon(term.column)
                }
            }
            val numerical = common.getValue(id).numericalPolynomial()
            built[id] = numerical
            scanExpression(numerical.expression)
            scanDefinitions(numerical.definitions)
        }
        val ordered = LinkedHashMap<Int, NlNumericalExpression>(built.size)
        for (id in common.keys) built[id]?.let { ordered[id] = it }
        return ordered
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
                expression?.expression ?: constant(BigFraction.ZERO), document.jacobian[index].orEmpty(),
            )
            model.addRow(body, range)
        }
        logical.entries.sortedBy { it.key }.forEach { (_, row) ->
            cancellation.polynomialSourceCheckpoint(1L)
            model.addLogical(and(listOf(row.domain, row.formula)))
        }
        val objective = objectiveExpression?.let {
            model.addLogical(it.domain)
            val terms = document.gradient?.filterNot { term -> term.coefficient == SemanticRational.ZERO }.orEmpty()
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
        val definitions = numericalDefinitions(domain)
        if (conditionals.isNotEmpty() || functions.hasFunctions || definitions.isNotEmpty()) {
            validateNumericalCoordinates(listOf(expression), definitions)
        }
        return NlNumericalExpression(expression, definitions)
    }

    private fun numericalDefinitions(domain: PolynomialRealFormula): List<NlNumericalDefinition> {
        val definitions = ArrayList<NlNumericalDefinition>()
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
        return definitions
    }

    private fun validateNumericalCoordinates(
        expressions: List<PolynomialExpression>,
        definitions: List<NlNumericalDefinition>,
    ) {
        val work = ArrayDeque<PolynomialExpression>()
        val visited = HashSet<PolynomialExpression>()
        val guards = HashSet<NlEvaluationGuard>()
        val defined = definitions.mapTo(HashSet()) { it.id }
        for (definition in definitions) {
            cancellation.polynomialSourceCheckpoint(1L)
            work.addAll(definition.operands)
            if (definition is NlNumericalDefinition.Partial) {
                var guard = definition.activeWhen
                while (guard != null && guards.add(guard)) {
                    work.addAll(numericalLogicalOperands(guard.condition))
                    guard = guard.parent
                }
            }
            when (definition) {
                is NlNumericalDefinition.Selection -> work.addAll(numericalLogicalOperands(definition.condition))
                is NlNumericalDefinition.Domain -> work.addAll(numericalLogicalOperands(definition.condition))
                is NlNumericalDefinition.Atan2 -> {
                    definition.negativeZeroOrdinate?.let { work.addAll(numericalLogicalOperands(it)) }
                    definition.negativeZeroAbscissa?.let { work.addAll(numericalLogicalOperands(it)) }
                }
                else -> Unit
            }
        }
        work.addAll(expressions)
        while (work.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1L)
            val node = work.removeLast()
            if (!visited.add(node)) continue
            when (node) {
                is PolynomialExpression.Constant -> Unit
                is PolynomialExpression.Variable -> if (node.id.index >= commonLimit && node.id.index !in defined) {
                    nlFormatError("conditionals and analytic functions require zero feasibility tolerance")
                }
                is PolynomialExpression.Sum -> work.addAll(node.operands)
                is PolynomialExpression.Product -> work.addAll(node.operands)
                is PolynomialExpression.Power -> work.addLast(node.base)
            }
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
            val fraction = BigFraction.of(term.coefficient.numerator, term.coefficient.denominator)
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

private fun BigFraction.semantic(): SemanticRational = SemanticRational.of(num, den)

private val ADVISORY_SUFFIXES = setOf("priority", "direction", "sstatus")

private fun nlFormatError(message: String): Nothing = throw AmplNlFormatException(message)

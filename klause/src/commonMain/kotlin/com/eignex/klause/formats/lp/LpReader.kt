package com.eignex.klause.formats.lp

import com.eignex.klause.formats.MipExpressionRow
import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipExpressionTree
import com.eignex.klause.formats.MipFunctionKind
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.MipGeneralArgument
import com.eignex.klause.formats.MipGeneralConstraint
import com.eignex.klause.formats.MipGeneralRelation
import com.eignex.klause.formats.MipGeneralType
import com.eignex.klause.formats.MipOrderedSet
import com.eignex.klause.formats.MipPiecewiseLinear
import com.eignex.klause.formats.captureSemiRange
import com.eignex.klause.formats.mipFunctionKind
import com.eignex.klause.formats.mipFunctionalNorm
import com.eignex.klause.formats.mipPolynomialDegree
import com.eignex.klause.formats.unsignedDecimalFraction
import com.eignex.klause.formats.validateMipFunctionBase
import com.eignex.klause.formats.validateMipFunctionMode
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lowering.QuadraticSourceTerm
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

private enum class Section(vararg val headers: String) {
    MINIMIZE("minimize", "minimum", "min"),
    MAXIMIZE("maximize", "maximum", "max"),
    ROWS("subject to", "such that", "s.t.", "s.t", "st.", "st"),
    LAZY("lazy constraints", "lazy constraint"),
    BOUNDS("bounds", "bound"),
    GENERAL("general", "generals", "gen", "integer", "integers"),
    BINARY("binary", "binaries", "bin"),
    SEMI("semi - continuous", "semicontinuous", "semis", "semi"),
    SOS("sos"),
    GENERAL_CONSTRAINTS("general constraints", "general constraint", "gencons", "g.c."),
    NONLINEAR_OBJECTIVE("nonlinear objective"),
    NONLINEAR_ROWS("nonlinear constraints"),
    PWL("pwl"),
    END("end"),
    UNSUPPORTED("pwlobj", "scenario", "scenarios", "user cuts"),
}

private val headers = Section.entries.flatMap { section ->
    section.headers.map { it.split(' ') to section }
}.groupBy { it.first.first() }.mapValues { (_, options) -> options.sortedByDescending { it.first.size } }

private enum class Sense { LE, EQ, GE }

private fun LpToken?.sense(): Sense? = when (this?.text) {
    "<", "<=", "=<" -> Sense.LE
    ">", ">=", "=>" -> Sense.GE
    "=" -> Sense.EQ
    else -> null
}

private enum class ColumnType { GENERAL, BINARY, SEMI }

private class Column(val name: String, val index: Int) {
    var general = false
    var declaredBinary = false
    var semi = false
    var guard: LpToken? = null
    var lower: BigFraction? = BigFraction.ZERO
    var upper: BigFraction? = null
    var hasLower = false
    var hasUpper = false
    val binary: Boolean get() = declaredBinary || guard != null

    fun recordLower(value: BigFraction?) {
        lower = value
        hasLower = true
    }

    fun recordUpper(value: BigFraction?) {
        upper = value
        hasUpper = true
    }

    fun declaration(semantics: EffectiveSourceSemantics): LinearSourceVariable {
        if (!binary) return nonbinaryDeclaration(semantics)
        val integerDeclaration = if (general && !declaredBinary) nonbinaryDeclaration(semantics) else null
        if (semi || (integerDeclaration != null && !integerDeclaration.hasBinaryIntegerDomain())) {
            guard?.error("indicator guard '$name' must be binary")
        }
        val lower = integerDeclaration?.lower ?: lower?.semantic()
        val upper = integerDeclaration?.upper ?: upper?.semantic()
        return LinearSourceVariable(name, true,
            maxOf(lower ?: SemanticRational.ZERO, SemanticRational.ZERO),
            minOf(upper ?: SemanticRational.ONE, SemanticRational.ONE))
    }

    private fun LinearSourceVariable.hasBinaryIntegerDomain(): Boolean =
        lower?.let { it > SemanticRational.ofLong(-1L) } == true &&
            upper?.let { it < SemanticRational.ofLong(2L) } == true

    private fun nonbinaryDeclaration(semantics: EffectiveSourceSemantics): LinearSourceVariable {
        val integer = general
        if (hasLower || hasUpper) return LinearSourceVariable(name, integer, lower?.semantic(), upper?.semantic())
        val policy = semantics.effective
        return if (integer) {
            val range = requireNotNull(policy.undeclaredIntegers)
            LinearSourceVariable(name, true, range.lower?.let(SemanticRational::ofLong),
                range.upper?.let(SemanticRational::ofLong))
        } else {
            val range = requireNotNull(policy.undeclaredReals)
            LinearSourceVariable(name, false, range.lower, range.upper)
        }
    }
}

private class Expression {
    val coefficients = LinkedHashMap<Int, BigFraction>()
    val products = LinkedHashMap<Pair<Int, Int>, BigFraction>()
    val hasColumns: Boolean get() = coefficients.isNotEmpty() || products.isNotEmpty()
    var constant: BigFraction = BigFraction.ZERO
        private set

    fun add(column: Column?, coefficient: BigFraction) {
        if (column == null) {
            constant += coefficient
        } else {
            coefficients[column.index] = (coefficients[column.index] ?: BigFraction.ZERO) + coefficient
        }
    }

    fun addProduct(first: Int, second: Int, coefficient: BigFraction) {
        val pair = minOf(first, second) to maxOf(first, second)
        products[pair] = (products[pair] ?: BigFraction.ZERO) + coefficient
    }
}

internal class LpReader(private val tokens: LpTokens, private val semantics: EffectiveSourceSemantics) {
    private val columns = LinkedHashMap<String, Column>()
    private val rows = ArrayList<LinearSourceRow>()
    private val quadraticRows = HashMap<Int, List<QuadraticSourceTerm>>()
    private val orderedSets = ArrayList<MipOrderedSet>()
    private val generalConstraints = ArrayList<MipGeneralRelation>()
    private val functionConstraints = ArrayList<MipFunctionalConstraint>()
    private val labels = ArrayList<String?>()
    private var objective: LinearSourceObjective? = null
    private var quadraticObjective = emptyList<QuadraticSourceTerm>()
    private var nonlinearObjective: MipExpressionTree? = null
    private val nonlinearRows = ArrayList<MipExpressionRow>()
    private var emptyObjective: LpToken? = null
    private var hasRowsSection = false

    fun read(): LpModel {
        while (true) {
            val start = tokens.peek() ?: tokens.error("missing LP End statement")
            val header = header() ?: start.error("expected an LP section header, found '${start.text}'")
            val (words, section) = header
            repeat(words.size) { tokens.take() }
            when (section) {
                Section.MINIMIZE, Section.MAXIMIZE -> readObjective(section, start)
                Section.ROWS -> {
                    hasRowsSection = true
                    readRows()
                }

                Section.LAZY -> {
                    if (tokens.peek()?.line == start.line) {
                        val level = tokens.take()
                        if (level.text !in setOf("1", "2", "3")) level.error("invalid lazy constraint level")
                        endOfLine(level.line)
                    }
                    readRows()
                }

                Section.BOUNDS -> readBounds()
                Section.GENERAL -> readTypes(ColumnType.GENERAL)
                Section.BINARY -> readTypes(ColumnType.BINARY)
                Section.SEMI -> readTypes(ColumnType.SEMI)
                Section.SOS -> readOrderedSets()
                Section.GENERAL_CONSTRAINTS -> readGeneralConstraints()
                Section.NONLINEAR_OBJECTIVE -> {
                    endOfLine(start.line)
                    if (nonlinearObjective != null) start.error("repeated nonlinear objective section")
                    nonlinearObjective = readExpressionTree()
                }
                Section.NONLINEAR_ROWS -> {
                    endOfLine(start.line)
                    readNonlinearRows()
                }
                Section.PWL -> readPiecewiseSection()
                Section.UNSUPPORTED -> start.error("unsupported LP section '${words.joinToString(" ")}'")
                Section.END -> {
                    if (tokens.peek() != null) tokens.error("unexpected content after End")
                    break
                }
            }
        }
        if (!hasRowsSection) tokens.error("missing LP constraints section")
        val expressions = MipExpressionSections(nonlinearObjective, nonlinearRows).takeUnless { it.isEmpty }
        if (nonlinearObjective != null && objective == null) {
            objective = LinearSourceObjective(emptyList(), SemanticRational.ZERO, ObjectiveSense.MINIMIZE)
        }
        if (nonlinearObjective == null) emptyObjective?.error("missing LP objective expression")
        val extensions = ArrayList<LinearSourceExtension>()
        applyBinaryTypes()
        val variables = columns.values.map { column -> captureColumn(column, extensions) }
        val binaryColumns = columns.values.filter { it.binary }.mapTo(HashSet()) { it.index }
        orderedSets.mapTo(extensions) { it.capture { name -> columns.getValue(name).index } }
        generalConstraints.mapTo(extensions) { it.capture { name -> columns.getValue(name).index } }
        val source = LinearSourceProblem(variables, rows, objective, semantics, binaryColumns, extensions)
        return LpModel(source, rowNames(), functionConstraints.toList(), quadraticRows.toMap(), quadraticObjective,
            expressions)
    }

    private fun captureColumn(column: Column, extensions: MutableList<LinearSourceExtension>): LinearSourceVariable {
        if (column.declaredBinary && column.semi) {
            tokens.error("column '${column.name}' cannot be both binary and semi-continuous")
        }
        val declaration = column.declaration(semantics)
        if (!column.semi) return declaration
        return declaration.captureSemiRange(column.index, extensions, tokens::error)
    }

    private fun header(): Pair<List<String>, Section>? {
        val token = tokens.peek() ?: return null
        if (!token.firstOnLine) return null
        return headers[token.text.lowercase()]?.firstOrNull { (words, _) ->
            words.indices.all { offset ->
                val word = tokens.peek(offset)
                word?.line == token.line && word.text.equals(words[offset], ignoreCase = true)
            }
        }
    }

    private fun moreInSection(): Boolean = tokens.peek() != null && header() == null

    private fun readObjective(section: Section, start: LpToken) {
        if (objective != null || hasRowsSection) start.error("misplaced or repeated objective section")
        if (tokens.peek()?.let { it.text.equals("multi", ignoreCase = true) && it.line == start.line } == true &&
            tokens.peek(1)?.text == "-" && tokens.peek(2)?.text?.equals("objectives", ignoreCase = true) == true
        ) start.error("multiple objectives are unsupported")
        readLabel()
        val expression = if (moreInSection()) expression(halfQuadratics = true) else {
            emptyObjective = start
            Expression()
        }
        val sense = if (section == Section.MINIMIZE) ObjectiveSense.MINIMIZE else ObjectiveSense.MAXIMIZE
        objective = LinearSourceObjective(terms(expression), project(expression.constant).semantic(), sense)
        quadraticObjective = quadraticTerms(expression)
        if (moreInSection()) unexpectedExpressionToken()
    }

    private fun readExpressionTree(followedByFunctionAttributes: Boolean = false): MipExpressionTree =
        readLpExpressionTree(tokens, { number() }, { readColumn().name }, followedByFunctionAttributes)

    private fun readNonlinearRows() {
        while (moreInSection()) {
            val label = readLabel()
            val expression = readExpressionTree()
            val comparison = tokens.take()
            val relation = when (comparison.sense()) {
                Sense.LE -> PolynomialRelation.LE
                Sense.EQ -> PolynomialRelation.EQ
                Sense.GE -> PolynomialRelation.GE
                null -> comparison.error("expected a nonlinear row comparison")
            }
            val endpoint = tokens.peek() ?: comparison.error("missing nonlinear row bound")
            val literal = if (endpoint.text == "+" || endpoint.text == "-") tokens.peek(1) else endpoint
            if (literal?.line != comparison.line) comparison.error("expected a nonlinear row bound on the same line")
            val bound = number().semantic()
            endOfLine(comparison.line)
            nonlinearRows += MipExpressionRow(label, expression, relation, bound)
        }
    }

    private fun readRows() {
        while (moreInSection()) {
            val label = readLabel()
            val indicator = readIndicator()
            val left = if (tokens.peek().sense() != null) Expression() else expression()
            val relation = readSense()
            val right = expression(wrapCoefficient = false)
            val second = tokens.peek()?.takeUnless { it.firstOnLine && !right.hasColumns }.sense()
            val row = if (second == null) {
                if (right.hasColumns) tokens.error("the right side of an LP row must be a number")
                val bound = project(right.constant - left.constant).semantic()
                when (relation) {
                    Sense.LE -> LinearSourceRow(terms(left), upper = bound, indicator = indicator)
                    Sense.EQ -> LinearSourceRow(terms(left), bound, bound, indicator)
                    Sense.GE -> LinearSourceRow(terms(left), lower = bound, indicator = indicator)
                }
            } else {
                tokens.take()
                readRangedRow(left, relation, right, second, indicator)
            }
            if (tokens.peek()?.firstOnLine == false) unexpectedExpressionToken()
            val products = if (second == null) left.products else right.products
            if (products.isNotEmpty()) {
                if (indicator != null) tokens.error("a quadratic LP row cannot have an indicator")
                val terms = quadraticTerms(if (second == null) left else right)
                if (terms.isNotEmpty()) quadraticRows[rows.size] = terms
            }
            labels.add(label)
            rows.add(row)
        }
    }

    private fun readIndicator(): LinearSourceIndicator? {
        val trigger = tokens.peek()?.takeIf { it.kind == LpTokenKind.NAME } ?: return null
        if (tokens.peek(1)?.text != "=") return null
        val sign = tokens.peek(2)?.text.let { it == "-" || it == "+" }
        if (tokens.peek(if (sign) 4 else 3)?.text != "->") return null
        val column = readColumn()
        tokens.take()
        val value = number(exact = true)
        tokens.take()
        if (value != BigFraction.ZERO && value != BigFraction.ONE) trigger.error("indicator value must be 0 or 1")
        column.guard = trigger
        return LinearSourceIndicator(column.index, value == BigFraction.ONE)
    }

    private fun readRangedRow(
        left: Expression,
        first: Sense,
        middle: Expression,
        second: Sense,
        indicator: LinearSourceIndicator?,
    ): LinearSourceRow {
        if (left.hasColumns || first == Sense.EQ || first != second) {
            tokens.error("expected two numeric endpoints oriented in the same direction")
        }
        val last = number()
        val firstSide = project(left.constant - middle.constant).semantic()
        val lastSide = project(last - middle.constant).semantic()
        return if (first == Sense.LE) LinearSourceRow(terms(middle), firstSide, lastSide, indicator)
        else LinearSourceRow(terms(middle), lastSide, firstSide, indicator)
    }

    private fun readLabel(): String? {
        val name = tokens.peek()?.takeIf { it.kind == LpTokenKind.NAME } ?: return null
        val colon = tokens.peek(1)
        if (colon?.text != ":" || colon.line != name.line) return null
        tokens.take()
        tokens.take()
        return name.text
    }

    private fun expression(
        wrapCoefficient: Boolean = true,
        halfQuadratics: Boolean = false,
    ): Expression {
        val result = Expression()
        addTerm(result, wrapCoefficient, halfQuadratics)
        while (tokens.peek()?.isTermSeparator(wrapCoefficient || result.hasColumns) == true) {
            addTerm(result, wrapCoefficient || result.hasColumns, halfQuadratics)
        }
        return result
    }

    private fun addTerm(result: Expression, wrapCoefficient: Boolean, halfQuadratics: Boolean) {
        val negative = readSign()
        if (!moreInSection()) tokens.error("expected an LP expression term")
        val token = tokens.peek() ?: tokens.error("expected an LP expression term")
        when (token.kind) {
            LpTokenKind.NAME -> result.add(readColumn(), if (negative) BigFraction.MINUS_ONE else BigFraction.ONE)
            LpTokenKind.NUMBER -> {
                tokens.take()
                val next = tokens.peek()
                val column = if (next?.kind == LpTokenKind.NAME && header() == null &&
                    (wrapCoefficient || next.line == token.line)
                ) readColumn() else null
                val coefficient = numericValue(token)
                result.add(column, if (negative) coefficient.negated() else coefficient)
            }

            LpTokenKind.SYMBOL -> if (tokens.accept("[")) {
                addQuadraticBlock(result, negative, halfQuadratics)
            } else unexpectedExpressionToken()
        }
    }

    private fun addQuadraticBlock(result: Expression, negative: Boolean, halfQuadratics: Boolean) {
        val two = BigFraction.ofLong(2L)
        val multiplier = if (halfQuadratics) two.reciprocal() else BigFraction.ONE
        do {
            val subtract = readSign() != negative
            val coefficient = if (tokens.peek()?.kind == LpTokenKind.NUMBER) numericValue(tokens.take())
            else BigFraction.ONE
            val first = readColumn().index
            val second = when {
                tokens.accept("*") -> readColumn().index
                tokens.accept("^") -> {
                    val exponent = tokens.take()
                    if (numericValue(exponent, exact = true) != two) {
                        exponent.error("an LP quadratic exponent must be 2")
                    }
                    first
                }
                else -> tokens.error("an LP quadratic term must be a product or a square")
            }
            val signed = if (subtract) coefficient.negated() else coefficient
            result.addProduct(first, second, signed * multiplier)
        } while (tokens.peek()?.isTermSeparator(wrapped = true) == true)
        expect("]")
        if (halfQuadratics) {
            expect("/")
            val divisor = tokens.take()
            if (numericValue(divisor, exact = true) != two) divisor.error("an LP quadratic objective requires / 2")
        }
    }

    private fun terms(expression: Expression): List<LinearSourceTerm> =
        expression.coefficients.mapNotNull { (index, sum) ->
            val coefficient = project(sum)
            if (coefficient == BigFraction.ZERO) null else LinearSourceTerm(index, coefficient.semantic())
        }

    private fun quadraticTerms(expression: Expression): List<QuadraticSourceTerm> =
        expression.products.mapNotNull { (pair, sum) ->
            val coefficient = project(sum)
            if (coefficient.isZero) null else QuadraticSourceTerm(pair.first, pair.second, coefficient.semantic())
        }

    private fun readBounds() {
        while (moreInSection()) {
            val start = requireNotNull(tokens.peek())
            if (start.kind == LpTokenKind.NAME && !start.isInfinity()) {
                val column = readColumn()
                if (tokens.accept("free")) {
                    column.recordLower(null)
                    column.recordUpper(null)
                } else {
                    val sense = readSense()
                    setBound(column, sense, readEndpoint())
                }
            } else {
                val bound = readEndpoint()
                val sense = readSense()
                val column = readColumn()
                setBound(column, sense.reversed(), bound)
                tokens.peek()?.takeIf { it.line == start.line && it.sense() != null }?.let {
                    val second = readSense()
                    if (second == Sense.EQ || second != sense) it.error("invalid two-sided LP bound")
                    setBound(column, second, readEndpoint())
                }
            }
            endOfLine(start.line)
        }
    }

    private fun applyBinaryTypes() {
        for (constraint in generalConstraints) {
            for (name in constraint.binaryColumns) {
                val column = columns.getValue(name)
                if (column.semi) tokens.error("a logical operand cannot be semi-continuous")
                column.declaredBinary = true
            }
        }
    }

    private fun readGeneralConstraints() {
        while (moreInSection()) {
            val start = requireNotNull(tokens.peek())
            readLabel()
            val attributes = readFunctionAttributes()
            val result = readColumn()
            expect("=")
            val operation = tokens.takeOperation()
            val kind = lpFunctionKind(operation)
            if (kind != null) {
                readFunction(result.name, operation, kind, attributes)
                continue
            }
            if (attributes.isNotEmpty()) start.error("attributes require a function constraint")
            if (operation.text.equals("NL", ignoreCase = true)) {
                expect(":")
                val expression = readExpressionTree(followedByFunctionAttributes = true)
                if (tokens.peek()?.firstOnLine == false) {
                    tokens.error("unexpected field after nonlinear expression tree")
                }
                functionConstraints += MipFunctionalConstraint.Nonlinear(result.name, expression)
                continue
            }
            if (operation.text.equals("PWL", ignoreCase = true)) {
                generalConstraints += readPiecewise(result.name, operation)
                continue
            }
            val type = generalType(operation)
            expect("(")
            val arguments = ArrayList<MipGeneralArgument>()
            if (!tokens.accept(")")) {
                do {
                    val token = tokens.peek() ?: tokens.error("missing operand in general constraint")
                    val argument = if (token.kind == LpTokenKind.NAME) {
                        MipGeneralArgument.Column(readColumn().name)
                    } else MipGeneralArgument.Constant(number())
                    arguments.add(argument)
                } while (tokens.accept(","))
                expect(")")
            }
            if (tokens.peek()?.firstOnLine == false) tokens.error("unexpected field after general constraint")
            val norm = mipFunctionalNorm(type, result.name, arguments, start::error)
            if (norm == null) generalConstraints += MipGeneralConstraint(type, result.name, arguments, start::error)
            else functionConstraints += norm
        }
    }

    private fun readFunctionAttributes(): Map<String, BigFraction> {
        if (!tokens.accept("(")) return emptyMap()
        val attributes = HashMap<String, BigFraction>()
        while (!tokens.accept(")")) {
            val name = tokens.take()
            val key = name.text.uppercase()
            if (key !in FUNCTION_ATTRIBUTES) name.error("unsupported function attribute '${name.text}'")
            expect("=")
            val value = number(exact = true)
            if (attributes.put(key, value) != null) name.error("duplicate function attribute '${name.text}'")
        }
        return attributes
    }

    private fun lpFunctionKind(operation: LpToken): MipFunctionKind? {
        val name = operation.text.uppercase()
        return if (name.startsWith("LOG_")) MipFunctionKind.LOGA else mipFunctionKind(name)
    }

    private fun readFunction(
        result: String,
        operation: LpToken,
        kind: MipFunctionKind,
        attributes: Map<String, BigFraction>,
    ) {
        attributes["FUNCNONLINEAR"]?.let { validateMipFunctionMode(it, operation::error) }
        expect("(")
        val constraint = when (kind) {
            MipFunctionKind.POLY -> readPolynomialFunction(result, operation)
            MipFunctionKind.EXPA -> {
                val base = number(exact = true)
                validateMipFunctionBase(base, logarithm = false, operation::error)
                expect("^")
                MipFunctionalConstraint.Univariate(kind, readColumn().name, result, base)
            }

            MipFunctionKind.POW -> {
                val operand = readColumn()
                expect("^")
                MipFunctionalConstraint.Univariate(kind, operand.name, result, number())
            }

            MipFunctionKind.LOGA -> {
                val base = unsignedDecimalFraction(operation.text.uppercase().removePrefix("LOG_"))
                    ?: operation.error("expected a logarithm base after LOG_")
                validateMipFunctionBase(base, logarithm = true, operation::error)
                MipFunctionalConstraint.Univariate(kind, readColumn().name, result, base)
            }

            else -> MipFunctionalConstraint.Univariate(kind, readColumn().name, result)
        }
        expect(")")
        if (tokens.peek()?.firstOnLine == false) tokens.error("unexpected field after function constraint")
        functionConstraints += constraint
    }

    private fun readPolynomialFunction(result: String, operation: LpToken): MipFunctionalConstraint.Univariate {
        val polynomial = LinkedHashMap<BigInt, BigFraction>()
        var input: String? = null
        var first = true
        while (tokens.peek()?.text != ")") {
            val negative = when {
                tokens.accept("-") -> true
                tokens.accept("+") || first -> false
                else -> tokens.error("expected a sign before an LP polynomial term")
            }
            first = false
            val magnitude = if (tokens.peek()?.kind == LpTokenKind.NUMBER) numericValue(tokens.take())
            else null
            val operand = if (tokens.peek()?.kind == LpTokenKind.NAME) readColumn().name else null
            if (operand != null && input != null && operand != input) operation.error("POLY requires one input column")
            if (operand != null) input = operand
            val degree = when {
                operand == null -> BIG_ZERO
                !tokens.accept("^") -> BIG_ONE
                else -> mipPolynomialDegree(number(exact = true), operation::error)
            }
            val value = magnitude ?: if (operand != null) {
                BigFraction.ONE
            } else {
                tokens.error("expected a polynomial term")
            }
            polynomial[degree] = (polynomial[degree] ?: BigFraction.ZERO) + if (negative) value.negated() else value
        }
        if (first) operation.error("POLY requires a polynomial expression")
        return MipFunctionalConstraint.Univariate(MipFunctionKind.POLY, input, result,
            polynomial = polynomial.mapValues { project(it.value) })
    }

    private fun readPiecewiseSection() {
        while (true) {
            val start = tokens.peek() ?: break
            val delimiter = tokens.peek(1)?.takeIf { it.line == start.line }?.text
            if (delimiter != ":" && delimiter != "=" && header() != null) break
            readLabel()
            val result = readColumn()
            expect("=")
            val input = readColumn()
            val left = number()
            val points = readPiecewisePoints()
            val right = number()
            if (tokens.peek()?.firstOnLine == false) tokens.error("unexpected field after piecewise-linear graph")
            generalConstraints += MipPiecewiseLinear(input.name, result.name, points, start::error, left to right)
        }
        if (header()?.second != Section.END) tokens.error("the LP piecewise-linear section must be last")
    }

    private fun readPiecewise(result: String, operation: LpToken): MipPiecewiseLinear {
        expect("(")
        val input = readColumn().name
        expect(")")
        expect(":")
        val points = readPiecewisePoints()
        if (tokens.peek()?.firstOnLine == false) tokens.error("unexpected field after piecewise-linear graph")
        return MipPiecewiseLinear(input, result, points, operation::error)
    }

    private fun readPiecewisePoints(): List<Pair<BigFraction, BigFraction>> {
        val points = ArrayList<Pair<BigFraction, BigFraction>>()
        while (tokens.accept("(")) {
            val x = number()
            expect(",")
            val y = number()
            expect(")")
            points += x to y
        }
        return points
    }

    private fun generalType(operation: LpToken): MipGeneralType {
        val name = operation.text.uppercase()
        if (name == "NORM") {
            expect("(")
            val order = tokens.take()
            expect(")")
            return when {
                order.text == "0" -> MipGeneralType.ZERO_NORM
                order.text == "2" -> MipGeneralType.EUCLIDEAN_NORM
                order.text == "1" -> MipGeneralType.ONE_NORM
                order.isInfinity() -> MipGeneralType.INFINITY_NORM
                else -> order.error("supported norm orders are 0, 1, 2 and INF")
            }
        }
        return MipGeneralType.entries.firstOrNull {
            it.name == name && !it.name.endsWith("_NORM")
        }
            ?: operation.error("unsupported general constraint '${operation.text}'")
    }

    private fun expect(text: String) {
        if (!tokens.accept(text)) tokens.error("expected '$text'")
    }

    private fun readOrderedSets() {
        while (moreInSection()) {
            val start = requireNotNull(tokens.peek())
            val name = readLabel() ?: "SOS${orderedSets.size + 1}"
            val type = tokens.take()
            if (type.line != start.line) type.error("expected the ordered set type on the same line")
            val adjacentPair = when (type.text.uppercase()) {
                "S1" -> false
                "S2" -> true
                else -> type.error("expected S1 or S2")
            }
            requireOnLine(start.line)
            if (!tokens.accept("::")) tokens.error("expected '::' after the ordered set type")
            val members = ArrayList<Pair<String, BigFraction>>()
            while (moreInSection() && !startsOrderedSet()) {
                val column = readColumn()
                if (!tokens.accept(":")) tokens.error("expected a weight for '${column.name}'")
                val weight = number(exact = true)
                members += column.name to weight
            }
            orderedSets += MipOrderedSet(name, adjacentPair, members, start::error)
        }
    }

    private fun startsOrderedSet(): Boolean {
        if (tokens.peek()?.firstOnLine != true) return false
        val offset = if (tokens.peek(1)?.text == ":") 2 else 0
        val type = tokens.peek(offset)?.text?.uppercase()
        return (type == "S1" || type == "S2") && tokens.peek(offset + 1)?.text == "::"
    }

    private fun readTypes(type: ColumnType) {
        while (moreInSection()) {
            val column = readColumn()
            when (type) {
                ColumnType.GENERAL -> column.general = true
                ColumnType.BINARY -> column.declaredBinary = true
                ColumnType.SEMI -> column.semi = true
            }
        }
    }

    private fun readColumn(): Column {
        val token = tokens.take()
        if (token.kind != LpTokenKind.NAME || token.isInfinity()) token.error("expected a column name")
        return columns.getOrPut(token.text) { Column(token.text, columns.size) }
    }

    private fun readSense(): Sense {
        val token = tokens.take()
        return token.sense() ?: token.error("expected an LP comparison, found '${token.text}'")
    }

    private fun readSign(): Boolean = if (tokens.accept("-")) true else {
        tokens.accept("+")
        false
    }

    private fun number(exact: Boolean = !semantics.relaxesFeasibility): BigFraction {
        val negative = readSign()
        val token = tokens.take()
        val value = numericValue(token, exact)
        return if (negative) value.negated() else value
    }

    private fun numericValue(token: LpToken, exact: Boolean = !semantics.relaxesFeasibility): BigFraction {
        if (token.kind != LpTokenKind.NUMBER) token.error("expected a number, found '${token.text}'")
        return if (exact) unsignedDecimalFraction(token.text) ?: token.error("unsupported decimal '${token.text}'")
        else token.text.toDoubleOrNull()?.let(BigFraction::ofDouble) ?: token.error("nonfinite number '${token.text}'")
    }

    private fun project(value: BigFraction): BigFraction = if (!semantics.relaxesFeasibility) value else
        BigFraction.ofDouble(value.toDouble()) ?: tokens.error("a sum of LP terms exceeds the finite numerical range")

    private fun readEndpoint(): Endpoint {
        val negative = readSign()
        val token = tokens.take()
        val value = if (token.isInfinity()) null else numericValue(token)
        return Endpoint(if (negative) value?.negated() else value, negative, token)
    }

    private fun setBound(column: Column, sense: Sense, endpoint: Endpoint) {
        if (endpoint.value == null && (sense == Sense.EQ || (sense == Sense.GE) != endpoint.negative)) {
            endpoint.token.error("infinity has the wrong direction for this bound")
        }
        if (sense != Sense.LE) column.recordLower(endpoint.value)
        if (sense != Sense.GE) column.recordUpper(endpoint.value)
    }

    private fun requireOnLine(line: Int) {
        if (tokens.peek()?.line != line) tokens.error("incomplete ordered set record")
    }

    private fun endOfLine(line: Int) {
        tokens.peek()?.takeIf { it.line == line }?.error("unexpected '${tokens.peek()?.text}' at end of record")
    }

    private fun unexpectedExpressionToken(): Nothing {
        val token = tokens.peek() ?: tokens.error("unexpected end of expression")
        if (token.text == "*" || token.text == "^") token.error("LP quadratic terms require square brackets")
        token.error("unexpected '${token.text}' after an LP expression")
    }

    private fun rowNames(): List<String> {
        val rowLabels = labels + nonlinearRows.map { it.name }
        val used = rowLabels.filterNotNull().toHashSet()
        var next = 1
        return rowLabels.map { label ->
            label ?: generateSequence { "c${next++}" }.first(used::add)
        }
    }
}

private class Endpoint(val value: BigFraction?, val negative: Boolean, val token: LpToken)

private fun Sense.reversed(): Sense = when (this) {
    Sense.LE -> Sense.GE
    Sense.EQ -> Sense.EQ
    Sense.GE -> Sense.LE
}

private fun LpToken.isTermSeparator(wrapped: Boolean): Boolean =
    (!firstOnLine || wrapped) && (text == "+" || text == "-")

private fun LpToken.isInfinity(): Boolean =
    text.equals("inf", ignoreCase = true) || text.equals("infinity", ignoreCase = true)

private fun BigFraction.semantic(): SemanticRational = SemanticRational.of(num, den)

private val FUNCTION_ATTRIBUTES =
    setOf("FUNCPIECES", "FUNCPIECELENGTH", "FUNCPIECEERROR", "FUNCPIECERATIO", "FUNCNONLINEAR")

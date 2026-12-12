package com.eignex.klause.formats.nl

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticRational
import com.eignex.util.numbers.BigFraction

internal class NlReader(private val lines: NlLines, private val semantics: EffectiveSourceSemantics) {
    private val header = lines.readAffineHeader()
    private val exact = !semantics.relaxesFeasibility
    private val bodies = HashMap<Int, BigFraction>()
    private val jacobian = HashMap<Int, List<LinearSourceTerm>>()
    private var gradient: List<LinearSourceTerm>? = null
    private var variableBounds: List<NlBounds>? = null
    private var rowBounds: List<NlBounds>? = null
    private var objectiveSense: ObjectiveSense? = null
    private var objectiveConstant = BigFraction.ZERO
    private var hasColumnCounts = false
    private var primalGuess = false
    private var dualGuess = false

    fun read(): LinearSourceProblem {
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
                'L', 'V', 'F' -> record.error("unsupported NL '${record.tag}' record")
                else -> record.error("unknown NL '${record.tag}' record")
            }
            record = lines.next()
        }
        return capture()
    }

    private fun capture(): LinearSourceProblem {
        val variables = variableBounds ?: if (header.variables == 0) emptyList() else
            throw AmplNlFormatException("missing variable bounds")
        val bounds = rowBounds ?: if (header.rows == 0) emptyList() else
            throw AmplNlFormatException("missing row bounds")
        if (jacobian.values.sumOf { it.size.toLong() } != header.jacobianEntries) {
            throw AmplNlFormatException("Jacobian entry count does not match the header")
        }
        if (gradient.orEmpty().size.toLong() != header.gradientEntries) {
            throw AmplNlFormatException("objective gradient count does not match the header")
        }
        val binaryColumns = (header.continuous until header.continuous + header.binary).toSet()
        val declarations = variables.mapIndexed { index, range ->
            val lower = range.lower?.semantic()
            val upper = range.upper?.semantic()
            if (index in binaryColumns) LinearSourceVariable("x$index", true,
                maxOf(lower ?: SemanticRational.ZERO, SemanticRational.ZERO),
                minOf(upper ?: SemanticRational.ONE, SemanticRational.ONE))
            else LinearSourceVariable("x$index", index >= header.continuous, lower, upper)
        }
        val rows = bounds.mapIndexed { index, range ->
            val offset = bodies[index] ?: BigFraction.ZERO
            LinearSourceRow(jacobian[index].orEmpty(),
                range.lower?.let { (it - offset).semantic() }, range.upper?.let { (it - offset).semantic() })
        }
        val objective = if (header.objectives == 0) null else {
            val sense = objectiveSense ?: throw AmplNlFormatException("missing objective definition")
            LinearSourceObjective(gradient.orEmpty(), objectiveConstant.semantic(), sense)
        }
        return LinearSourceProblem(declarations, rows, objective, semantics, binaryColumns)
    }

    private fun bounds(segment: NlLine, count: Int, variable: Boolean): List<NlBounds> {
        segment.size(1)
        if (segment.fields.first().length != 1) segment.error("invalid bounds record")
        val bounds = ArrayList<NlBounds>()
        repeat(count) {
            val bound = lines.read("bound record")
            val sides = when (bound.fields.first()) {
                "0" -> {
                    bound.size(3)
                    NlBounds(bound.fraction(1, exact), bound.fraction(2, exact))
                }

                "1", "2", "4" -> {
                    bound.size(2)
                    val value = bound.fraction(1, exact)
                    when (bound.tag) {
                        '1' -> NlBounds(null, value)
                        '2' -> NlBounds(value, null)
                        else -> NlBounds(value, value)
                    }
                }

                "3" -> {
                    bound.size(1)
                    NlBounds(null, null)
                }

                "5" -> bound.error(if (variable) "invalid variable bound code" else "NL complementarity is unsupported")
                else -> bound.error("unknown bound code '${bound.fields.first()}'")
            }
            bounds.add(sides)
        }
        return bounds
    }

    private fun constant(): BigFraction {
        val expression = lines.read("expression")
        if (expression.tag !in setOf('n', 's', 'l')) expression.error("nonconstant NL expression is unsupported")
        expression.size(1)
        if (expression.tag != 'n' && expression.fields.first().substring(1).toLongOrNull() == null) {
            expression.error("invalid integral NL constant")
        }
        return expression.taggedFraction(exact)
    }

    private fun readBody(record: NlLine) {
        record.size(1)
        val index = record.recordIndex(header.rows)
        if (index in bodies) record.error("duplicate constraint body")
        bodies[index] = constant()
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
        objectiveConstant = constant()
    }

    private fun readJacobian(record: NlLine) {
        record.size(2)
        val index = record.recordIndex(header.rows)
        if (index in jacobian) record.error("duplicate Jacobian row")
        jacobian[index] = terms(record.count(1))
    }

    private fun readGradient(record: NlLine) {
        record.size(2)
        record.recordIndex(header.objectives)
        if (gradient != null) record.error("duplicate objective gradient")
        gradient = terms(record.count(1))
    }

    private fun terms(count: Int): List<LinearSourceTerm> {
        val result = ArrayList<LinearSourceTerm>()
        val seen = HashSet<Int>()
        repeat(count) {
            val term = lines.read("linear term")
            term.size(2)
            val index = term.index(0, header.variables)
            if (!seen.add(index)) term.error("duplicate column in a linear term list")
            result += LinearSourceTerm(index, term.fraction(1, exact).semantic())
        }
        return result
    }

    private fun readColumnCounts(record: NlLine) {
        record.size(1)
        if (hasColumnCounts) record.error("duplicate Jacobian column counts")
        hasColumnCounts = true
        val count = record.fields.first().substring(1).toIntOrNull()
        if (count != header.variables - 1 || count < 0) record.error("invalid Jacobian column count")
        repeat(count) { lines.read("Jacobian column size").also { it.size(1); it.count(0) } }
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
            val guess = lines.read("initial guess")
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
            1 -> header.rows
            2 -> header.objectives
            else -> 1
        }
        repeat(record.count(1)) {
            val entry = lines.read("suffix value")
            entry.size(2)
            entry.index(0, limit)
            entry.fraction(1, exact)
        }
    }
}

private data class NlBounds(val lower: BigFraction?, val upper: BigFraction?)

private fun BigFraction.semantic(): SemanticRational = SemanticRational.of(num, den)

private val ADVISORY_SUFFIXES = setOf("priority", "direction", "sstatus")

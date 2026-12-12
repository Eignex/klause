package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.SemanticRational
import com.eignex.util.numbers.BigFraction

internal enum class MipGeneralType {
    MIN,
    MAX,
    ABS,
    AND,
    OR,
    ZERO_NORM,
    EUCLIDEAN_NORM,
    ONE_NORM,
    INFINITY_NORM,
}

internal sealed interface MipGeneralArgument {
    data class Column(val name: String) : MipGeneralArgument
    data class Constant(val value: BigFraction) : MipGeneralArgument
}

internal interface MipGeneralRelation {
    val binaryColumns: List<String> get() = emptyList()
    fun capture(column: (String) -> Int): LinearSourceExtension
}

internal class MipGeneralConstraint(
    private val type: MipGeneralType,
    private val result: String,
    arguments: List<MipGeneralArgument>,
    error: (String) -> Nothing,
) : MipGeneralRelation {
    private val columns = arguments.filterIsInstance<MipGeneralArgument.Column>().map { it.name }
    private val constants = arguments.filterIsInstance<MipGeneralArgument.Constant>().map { it.value }

    init {
        if (type == MipGeneralType.ABS && arguments.size != 1) error("ABS requires one column")
        if (arguments.isEmpty()) error("$type requires at least one operand")
        if (type in setOf(MipGeneralType.ZERO_NORM, MipGeneralType.ONE_NORM, MipGeneralType.INFINITY_NORM) &&
            columns.toSet().size != columns.size
        ) error("NORM operands must be distinct columns")
        if (constants.isNotEmpty() && type != MipGeneralType.MIN && type != MipGeneralType.MAX) {
            error("$type operands must be columns")
        }
    }

    override val binaryColumns: List<String> get() = when (type) {
        MipGeneralType.AND, MipGeneralType.OR -> columns + result
        else -> emptyList()
    }

    override fun capture(column: (String) -> Int): LinearSourceExtension {
        val resultIndex = column(result)
        val inputs = columns.map(column)
        if (type == MipGeneralType.AND || type == MipGeneralType.OR) {
            return LinearSourceExtension.BooleanFold(resultIndex, inputs, type == MipGeneralType.AND)
        }
        if (type == MipGeneralType.ZERO_NORM) return LinearSourceExtension.NonzeroCount(resultIndex, inputs)
        if (type == MipGeneralType.ONE_NORM) return LinearSourceExtension.AbsoluteSum(resultIndex, inputs)
        val maximum = type != MipGeneralType.MIN
        val operands = inputs.map { LinearSourceExtension.Extremum.Operand(it) }.toMutableList()
        if (type == MipGeneralType.ABS || type == MipGeneralType.INFINITY_NORM) {
            inputs.mapTo(operands) { LinearSourceExtension.Extremum.Operand(it, negated = true) }
        }
        val constant = constants.reduceOrNull { best, next -> if ((next > best) == maximum) next else best }
            ?.let { SemanticRational.of(it.num, it.den) }
        return LinearSourceExtension.Extremum(resultIndex, operands, constant, maximum)
    }
}

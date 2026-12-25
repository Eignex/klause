package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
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
    data class Constant(val value: SourceNumber) : MipGeneralArgument
}

internal interface MipGeneralRelation {
    val binaryColumns: List<String> get() = emptyList()
    fun capture(
        column: (String) -> Int,
        cancellation: ExecutionControl,
        error: (String) -> Nothing,
    ): LinearSourceExtension?
}

internal data class MipGeneralConstraint(
    val type: MipGeneralType,
    val result: String,
    val arguments: List<MipGeneralArgument>,
) : MipGeneralRelation {
    override val binaryColumns: List<String> get() = when (type) {
        MipGeneralType.AND, MipGeneralType.OR -> buildList(arguments.size + 1) {
            for (argument in arguments) {
                if (argument is MipGeneralArgument.Column) add(argument.name)
            }
            add(result)
        }
        else -> emptyList()
    }

    override fun capture(
        column: (String) -> Int,
        cancellation: ExecutionControl,
        error: (String) -> Nothing,
    ): LinearSourceExtension? = try {
        captureUnchecked(column, cancellation, error)
    } catch (_: SourceNumberInterrupted) {
        null
    }

    private fun captureUnchecked(
        column: (String) -> Int,
        cancellation: ExecutionControl,
        error: (String) -> Nothing,
    ): LinearSourceExtension? {
        if (cancellation()) return null
        if (type == MipGeneralType.ABS && arguments.size != 1) error("ABS requires one column")
        if (arguments.isEmpty()) error("$type requires at least one operand")
        val checkpoint = cancellation.sourceNumberCheckpoint()
        val checkDistinct = type == MipGeneralType.ZERO_NORM ||
            type == MipGeneralType.ONE_NORM || type == MipGeneralType.INFINITY_NORM
        val seen = if (checkDistinct) HashSet<String>(arguments.size) else null
        val inputs = ArrayList<Int>(arguments.size)
        val maximum = type != MipGeneralType.MIN
        var bestConstant: BigFraction? = null
        for (argument in arguments) {
            if (cancellation.stoppedAfter()) return null
            when (argument) {
                is MipGeneralArgument.Column -> {
                    if (seen != null && !seen.add(argument.name)) error("NORM operands must be distinct columns")
                    inputs.add(column(argument.name))
                }
                is MipGeneralArgument.Constant -> {
                    if (type != MipGeneralType.MIN && type != MipGeneralType.MAX) {
                        error("$type operands must be columns")
                    }
                    val value = argument.value.toFraction(checkpoint)
                    val current = bestConstant
                    if (current == null || (value > current) == maximum) bestConstant = value
                }
            }
        }
        val resultIndex = column(result)
        if (type == MipGeneralType.AND || type == MipGeneralType.OR) {
            return LinearSourceExtension.BooleanFold(resultIndex, inputs, type == MipGeneralType.AND)
        }
        if (type == MipGeneralType.ZERO_NORM) return LinearSourceExtension.NonzeroCount(resultIndex, inputs)
        if (type == MipGeneralType.ONE_NORM) return LinearSourceExtension.AbsoluteSum(resultIndex, inputs)
        val operands = ArrayList<LinearSourceExtension.Extremum.Operand>(
            if (type == MipGeneralType.ABS || type == MipGeneralType.INFINITY_NORM) inputs.size * 2 else inputs.size,
        )
        for (input in inputs) {
            if (cancellation.stoppedAfter()) return null
            operands.add(LinearSourceExtension.Extremum.Operand(input))
        }
        if (type == MipGeneralType.ABS || type == MipGeneralType.INFINITY_NORM) {
            for (input in inputs) {
                if (cancellation.stoppedAfter()) return null
                operands.add(LinearSourceExtension.Extremum.Operand(input, negated = true))
            }
        }
        val constant = bestConstant?.let { SemanticRational.of(it.num, it.den) }
        return LinearSourceExtension.Extremum(resultIndex, operands, constant, maximum)
    }
}

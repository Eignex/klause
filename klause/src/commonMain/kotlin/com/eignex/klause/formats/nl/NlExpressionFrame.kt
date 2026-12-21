package com.eignex.klause.formats.nl

internal class NlExpressionFrame<T>(val line: NlLine, val opcode: Int, val arity: Int) {
    val values = ArrayList<T>()
}

// Prefix records need a stack of unfinished operators. Each consumer owns the values on that stack.
internal inline fun <T : Any> NlRecords.readExpression(
    arity: (NlLine, Int?) -> Int,
    leaf: (line: NlLine, piecewiseCoefficient: Boolean) -> T,
    operation: (NlExpressionFrame<T>) -> T,
): T {
    val stack = ArrayDeque<NlExpressionFrame<T>>()
    while (true) {
        val line = read("NL expression", NlRecordKind.EXPRESSION)
        var value = if (line.tag == 'o') {
            val opcode = line.fields.first().substring(1).toIntOrNull()
            val count = arity(line, opcode)
            val frame = NlExpressionFrame<T>(line, checkNotNull(opcode), count)
            if (count > 0) {
                stack.addLast(frame)
                continue
            }
            operation(frame)
        } else {
            val parent = stack.lastOrNull()
            leaf(line, parent?.opcode == 64 && parent.values.size < parent.arity - 1)
        }
        while (true) {
            val frame = stack.lastOrNull() ?: return value
            frame.values += value
            if (frame.values.size < frame.arity) break
            stack.removeLast()
            value = operation(frame)
        }
    }
}

internal fun NlRecords.operandCount(opcode: Int, validate: Boolean): Int? = when (opcode) {
    15, 16, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 79, 82 -> 1
    0, 1, 2, 3, 5, 6, 20, 21, 22, 23, 24, 28, 29, 30, 48, 62, 63, 66, 67, 68, 69, 73 -> 2
    35, 72 -> 3
    11, 12, 54, 59, 60, 64, 70, 71, 74, 75 -> {
        val arity = read("NL operation arity", NlRecordKind.WORD)
        if (validate) arity.size(1)
        val count = arity.count(0)
        if (validate && count == 0 && opcode in setOf(11, 12, 60)) arity.error("NL operation has no operands")
        if (opcode == 64) {
            val minimum = if (validate) 2 else 1
            if (count !in minimum..Int.MAX_VALUE / 2) arity.error("invalid NL slope count")
            count * 2
        } else count
    }

    else -> null
}

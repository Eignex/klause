package com.eignex.klause.formats.lp

import com.eignex.klause.formats.MipExpressionData
import com.eignex.klause.formats.MipExpressionOpcode
import com.eignex.klause.formats.MipExpressionTree
import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.formats.mipExpressionOpcode

internal fun readLpExpressionTree(
    tokens: LpTokens,
    readNumber: () -> SourceNumber,
    readColumn: () -> String,
    followedByFunctionAttributes: Boolean = false,
): MipExpressionTree {
    val start = tokens.peek() ?: tokens.error("missing nonlinear expression tree")
    val capture = MipExpressionTree.Capture()
    while (tokens.peek()?.text == "(") {
        if (followedByFunctionAttributes && tokens.peek()?.firstOnLine == true && tokens.peek(2)?.text == "=") break
        tokens.take()
        val name = tokens.take()
        val opcode = mipExpressionOpcode(name.text, name::error)
        requireExpressionToken(tokens, ",")
        val data = when (opcode) {
            MipExpressionOpcode.CONSTANT -> MipExpressionData.Constant(readNumber())
            MipExpressionOpcode.VARIABLE -> MipExpressionData.Variable(readColumn())
            else -> {
                if (expressionIndex(tokens) != -1) {
                    name.error("nonlinear expression opcode ${opcode.name} requires -1 data")
                }
                MipExpressionData.None
            }
        }
        requireExpressionToken(tokens, ",")
        val parent = expressionIndex(tokens)
        requireExpressionToken(tokens, ")")
        capture.add(opcode, data, parent, name::error)
    }
    return capture.finish(start::error)
}

private fun requireExpressionToken(tokens: LpTokens, text: String) {
    if (!tokens.accept(text)) tokens.error("expected '$text' in nonlinear expression tree")
}

private fun expressionIndex(tokens: LpTokens): Int {
    val negative = tokens.accept("-")
    if (!negative) tokens.accept("+")
    val token = tokens.take()
    val value = if (negative) "-${token.text}" else token.text
    val index = value.toIntOrNull()
    if (token.kind != LpTokenKind.NUMBER || index == null) token.error("expected a nonlinear expression index")
    return index
}

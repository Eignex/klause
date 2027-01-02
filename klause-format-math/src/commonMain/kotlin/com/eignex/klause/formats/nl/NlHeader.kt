package com.eignex.klause.formats.nl

internal class NlHeader(
    val variables: Int,
    val rows: Int,
    val objectives: Int,
    val logicalRows: Int,
    val commonExpressions: Int,
    val jacobianEntries: Long,
    val gradientEntries: Long,
    private val integerBlocks: List<IntRange>,
    val binaryColumns: IntRange,
    val affine: Boolean,
    val binary: NlBinaryFormat?,
) {
    fun isInteger(column: Int): Boolean = integerBlocks.any { column in it }
}

internal fun NlLines.readHeader(allowBinary: Boolean = false): NlHeader {
    val first = read("NL encoding")
    val encoding = first.tag.lowercaseChar()
    val binaryEncoding = encoding in "bzh"
    if (binaryEncoding && !allowBinary) first.error("binary NL input requires a byte source")
    if (!binaryEncoding && encoding != 'g') first.error("expected an ASCII or binary NL header")
    val options = first.fields.first().substring(1).toIntOrNull()
    if (options == null || options < 0 || first.fields.size - 1 < options) first.error("invalid NL option count")

    val dimensions = read("model dimensions")
    val variables = dimensions.count(0)
    val rows = dimensions.count(1)
    val objectives = dimensions.count(2)
    if (objectives > 1) dimensions.error("multiple NL objectives are unsupported")
    val logical = dimensions.optionalCount(5)
    if (logical > Int.MAX_VALUE - rows) dimensions.error("NL constraint index overflows")

    val nonlinear = read("nonlinear dimensions")
    val nonlinearRows = nonlinear.count(0)
    val nonlinearObjectives = nonlinear.count(1)
    if (nonlinearRows > rows || nonlinearObjectives > objectives) nonlinear.error("invalid nonlinear counts")
    val hasComplementarity = nonlinear.optionalCount(2) != 0 || nonlinear.optionalCount(3) != 0
    read("network constraint counts").requireZero("NL network constraints")
    val coordinates = read("nonlinear variable counts")
    val inConstraints = coordinates.count(0)
    val inObjectives = coordinates.count(1)
    val inBoth = coordinates.optionalCount(2)
    if (inBoth > minOf(inConstraints, inObjectives) || maxOf(inConstraints, inObjectives) > variables) {
        coordinates.error("invalid nonlinear variable counts")
    }
    val library = read("function counts and arithmetic flags")
    if (library.count(0) != 0) library.error("NL network variables are unsupported")
    if (library.count(1) != 0) library.error("imported NL functions are unsupported")
    val binaryFormat = if (binaryEncoding) {
        val littleEndian = when (library.optionalCount(2)) {
            1 -> true
            2 -> false
            else -> library.error("unsupported binary NL arithmetic")
        }
        NlBinaryFormat(littleEndian, integerBytes = if (encoding == 'h') 8 else 4,
            opcodeBytes = if (encoding == 'b') 4 else 2)
    } else null

    val discrete = read("discrete variable counts")
    val binary = discrete.count(0)
    val general = discrete.count(1)
    val nonlinearVariables = maxOf(inConstraints, inObjectives)
    if (binary > variables - nonlinearVariables || general > variables - nonlinearVariables - binary) {
        discrete.error("invalid linear discrete column counts")
    }
    val binaryColumns = (variables - general - binary) until (variables - general)
    val discreteBlocks = listOf(
        discrete.integerTail(2, 0, inBoth),
        discrete.integerTail(3, inBoth, inConstraints),
        discrete.integerTail(4, inConstraints, nonlinearVariables),
        (variables - binary - general) until variables,
    )

    val nonzeros = read("Jacobian and gradient counts")
    val jacobian = nonzeros.longCount(0)
    val gradient = nonzeros.longCount(1)
    val names = read("maximum label lengths")
    names.count(0)
    names.count(1)
    val common = read("common expression counts")
    val commonCount = (0..4).sumOf { common.count(it).toLong() }
    if (commonCount + variables + objectives > Int.MAX_VALUE) common.error("NL coordinate index overflows")
    val affine = nonlinearRows == 0 && nonlinearObjectives == 0 && logical == 0 &&
        !hasComplementarity && commonCount == 0L
    return NlHeader(variables, rows, objectives, logical, commonCount.toInt(), jacobian, gradient,
        discreteBlocks, binaryColumns, affine, binaryFormat)
}

private fun NlLine.requireZero(role: String) {
    if (fields.any { it.toIntOrNull() != 0 }) error("$role are unsupported")
}

private fun NlLine.optionalCount(offset: Int): Int = if (fields.size > offset) count(offset) else 0

private fun NlLine.integerTail(offset: Int, first: Int, end: Int): IntRange {
    val size = optionalCount(offset)
    if (size > end - first) error("invalid nonlinear integer column counts")
    return (end - size) until end
}

package com.eignex.klause.formats.nl

import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense

internal data class NlSyntaxTerm(val column: Int, val coefficient: SourceNumber)

internal sealed interface NlSyntaxExpr {
    val line: NlLine

    class Const(
        override val line: NlLine,
        val value: SourceNumber,
        val negativeZero: Boolean,
    ) : NlSyntaxExpr

    class Var(override val line: NlLine, val id: Int) : NlSyntaxExpr

    class Op(
        override val line: NlLine,
        val opcode: Int,
        val operands: List<NlSyntaxExpr>,
    ) : NlSyntaxExpr
}

internal class NlCommonRecord(
    val id: Int,
    val affine: List<NlSyntaxTerm>,
    val negativeCoefficients: Set<Int>,
    val body: NlSyntaxExpr,
)

internal class NlSyntaxDocument(
    val header: NlHeader,
    val semantics: EffectiveSourceSemantics,
    val variableBounds: List<NlSyntaxBounds>,
    val rowBounds: List<NlSyntaxBounds>,
    val jacobian: Map<Int, List<NlSyntaxTerm>>,
    val gradient: List<NlSyntaxTerm>?,
    val commonRecords: List<NlCommonRecord>,
    val bodyRecords: Map<Int, NlSyntaxExpr>,
    val logicalRecords: Map<Int, NlSyntaxExpr>,
    val objectiveSense: ObjectiveSense?,
    val objectiveRecord: NlSyntaxExpr?,
)

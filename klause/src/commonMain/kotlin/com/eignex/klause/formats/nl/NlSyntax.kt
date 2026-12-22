package com.eignex.klause.formats.nl

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.util.numbers.BigFraction

internal sealed interface NlSyntaxExpr {
    val line: NlLine

    class Const(
        override val line: NlLine,
        val value: BigFraction,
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
    val affine: List<LinearSourceTerm>,
    val negativeCoefficients: Set<Int>,
    val body: NlSyntaxExpr,
)

internal class NlSyntaxDocument(
    val header: NlHeader,
    val semantics: EffectiveSourceSemantics,
    val variableBounds: List<NlBounds>,
    val rowBounds: List<NlBounds>,
    val jacobian: Map<Int, List<LinearSourceTerm>>,
    val gradient: List<LinearSourceTerm>?,
    val commonRecords: List<NlCommonRecord>,
    val bodyRecords: Map<Int, NlSyntaxExpr>,
    val logicalRecords: Map<Int, NlSyntaxExpr>,
    val objectiveSense: ObjectiveSense?,
    val objectiveRecord: NlSyntaxExpr?,
)

internal class NlRepresentationDeclined(message: String) : RuntimeException(message)

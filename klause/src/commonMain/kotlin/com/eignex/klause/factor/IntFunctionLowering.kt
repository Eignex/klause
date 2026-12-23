package com.eignex.klause.factor

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain

// Shared source relations for the schema and FlatZinc frontends.
internal object IntFunctionLowering {

    @Suppress("UNUSED_PARAMETER")
    fun absFactors(operand: Int, result: Int, freshBool: () -> Int): List<Factor> =
        listOf(com.eignex.klause.factor.arithmetic.Abs(operand, result))

    class TruncDivMod(val quotient: Int, val remainder: Int, val factors: List<Factor>)

    @Suppress("LongParameterList")
    fun truncatedDivMod(
        a: Int,
        b: Int,
        domainA: IntDomain,
        domainB: IntDomain,
        quotient: Int?,
        remainder: Int?,
        freshInt: (IntDomain) -> Int,
        freshBool: () -> Int,
        relations: com.eignex.klause.lowering.DivModRelationIndex,
        requireQuotient: Boolean = quotient != null || remainder == null,
    ): TruncDivMod {
        val relation = relations.retain(
            a,
            b,
            domainA,
            domainB,
            quotient,
            remainder,
            freshInt,
            requireQuotient = requireQuotient,
            freshBool = freshBool,
        )
        return TruncDivMod(relation.quotient, relation.remainder, relation.factors)
    }
}

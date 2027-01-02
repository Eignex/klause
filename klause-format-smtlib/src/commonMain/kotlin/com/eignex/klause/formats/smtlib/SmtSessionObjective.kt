package com.eignex.klause.formats.smtlib

import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.util.numbers.BigFraction

// An active objective, with the session term whose least value answers it.
internal class SmtSessionObjective(
    private val term: SExpr,
    val cost: SmtTerm,
    val maximize: Boolean,
) {
    private fun valueAt(least: BigFraction): BigFraction = if (maximize) least.negated() else least

    // The source formula that a model of this cost satisfies.
    fun reaches(least: BigFraction): SExpr = compared("=", least)

    // The source formula that a model of this cost or less satisfies.
    fun within(least: BigFraction): SExpr = compared(if (maximize) ">=" else "<=", least)

    private fun compared(relation: String, least: BigFraction): SExpr {
        val text = valueAt(least).toString()
        val value = if (cost.sort == SmtTermSort.Int) SmtValue.Integer(text).toSmtLib() else smtRealTerm(text)
        return smtForm(relation, term, SExprReader(value).readAll().single())
    }
}

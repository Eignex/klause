package com.eignex.klause.formats.smtlib

import com.eignex.klause.formats.functionConstant
import com.eignex.klause.formats.functionEquality
import com.eignex.klause.formats.functionVariable
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.util.numbers.BigFraction

// The applications of real functions in a recorded script. No row or product states one, so each result is a column of
// its own, and [formula] ties the columns to the functions.
//
// Every application that the script evaluates needs an argument in the domain of its function, also where the value is
// not used. Only `log` has a domain here, so only its applications keep the guards that reach them.
internal class SmtRealFunctions(private val session: SmtTermSession) {
    private class Application(val function: TranscendentalFunction, val argument: SmtTerm, val result: SmtTerm) {
        var isAlwaysEvaluated = false

        // True wherever one of the guards that reach the application is, and free elsewhere.
        var evaluated: SmtTerm? = null
    }

    // `exp(exponent·log(base))` over integer terms, whose base is always positive.
    private class Power(val base: SmtTerm, val exponent: SmtTerm, val result: SmtTerm)

    private val applications = LinkedHashMap<Pair<TranscendentalFunction, Int>, Application>()
    private val powers = ArrayList<Power>()
    private var pi: SmtTerm? = null

    // Grows with every reached domain, so that a term with none is known by a count that stays the same.
    var domainCount = 0
        private set

    fun reset() {
        applications.clear()
        powers.clear()
        pi = null
        domainCount = 0
    }

    fun pi(): SmtTerm = pi ?: session.declareConst(".pi", SmtTermSort.Real).also { pi = it }

    // The value of [function] at the real term [argument], evaluated wherever [guard] holds or always without one.
    fun apply(function: TranscendentalFunction, argument: SmtTerm, guard: SmtTerm?): SmtTerm {
        session.constantRationalOrNull(argument)?.let { valueAt(function, it) }?.let { return session.realConst(it) }
        val application = applications.getOrPut(function to argument.id) {
            Application(function, argument, session.declareConst(".real.${applications.size}", SmtTermSort.Real))
        }
        if (guard != null && session.resolveRootLiteral(session.boolLiteralOf(guard)) == session.falseLiteral) {
            return application.result
        }
        if (function == TranscendentalFunction.LOG) requirePositive(application, guard)
        else application.isAlwaysEvaluated = true
        return application.result
    }

    // The real value of [base], a term that is at least one in every model, raised to [exponent].
    fun power(base: SmtTerm, exponent: SmtTerm): SmtTerm =
        session.declareConst(".exponential.${powers.size}", SmtTermSort.Real).also {
            powers.add(Power(base, exponent, it))
        }

    // States that a definition is evaluated again, under another [guard], whose body needs [entry] for its domains.
    fun reenter(entry: SmtTerm, guard: SmtTerm?) {
        domainCount++
        session.assertRootClause(listOfNotNull(guard?.let(session::not), entry))
    }

    private fun requirePositive(application: Application, guard: SmtTerm?) {
        domainCount++
        if (application.isAlwaysEvaluated) return
        val zero = session.realConst(BigFraction.ZERO)
        if (guard == null) {
            application.isAlwaysEvaluated = true
            session.assertPermanentLinearRelation(zero, LinearOp.LE, application.argument, strict = true)
            return
        }
        val evaluated = application.evaluated ?: session.declareConst("", SmtTermSort.Bool).also {
            application.evaluated = it
            session.assertRootClause(listOf(session.not(it), session.gt(application.argument, zero)))
        }
        session.assertRootClause(listOf(session.not(guard), evaluated))
    }

    // What ties the results to their functions, over the integer columns followed by the real ones, or null when the
    // script evaluates no function without a rational value.
    fun formula(integerCount: Int): TranscendentalFormula? {
        val graphs = ArrayList<TranscendentalFormula>()
        pi?.let { graphs += functionEquality(TranscendentalExpression.Pi, expression(it, integerCount)) }
        for (power in powers) {
            val logarithm = TranscendentalExpression.Function(
                TranscendentalFunction.LOG, expression(power.base, integerCount),
            )
            val argument = TranscendentalExpression.Product(
                listOf(expression(power.exponent, integerCount), logarithm),
            )
            graphs += functionEquality(
                TranscendentalExpression.Function(TranscendentalFunction.EXP, argument),
                expression(power.result, integerCount),
            )
        }
        for (application in applications.values) {
            val graph = functionEquality(
                TranscendentalExpression.Function(
                    application.function, expression(application.argument, integerCount),
                ),
                expression(application.result, integerCount),
            )
            if (application.isAlwaysEvaluated) {
                graphs += graph
                continue
            }
            val literal = session.resolveRootLiteral(session.boolLiteralOf(application.evaluated ?: continue))
            if (literal == session.trueLiteral) {
                graphs += graph
            } else if (literal != session.falseLiteral) {
                graphs += TranscendentalFormula.Conditional(
                    literalFormula(literal), graph, TranscendentalFormula.Constant(true),
                )
            }
        }
        return if (graphs.isEmpty()) null else TranscendentalFormula.And(graphs)
    }

    // The linear form of [term], times [factor].
    fun expression(
        term: SmtTerm,
        integerCount: Int,
        factor: BigFraction = BigFraction.ONE,
    ): TranscendentalExpression {
        val form = session.recordedForm(term)
        val summands = ArrayList<TranscendentalExpression>()
        for ((index, column) in form.columns.withIndex()) {
            val variable = functionVariable(
                if (Term.isInt(column)) Term.intVar(column) else integerCount + Term.realVar(column),
            )
            val coefficient = form.coefficients[index] * factor
            summands += if (coefficient == BigFraction.ONE) variable
            else TranscendentalExpression.Product(listOf(functionConstant(coefficient), variable))
        }
        if (!form.constant.isZero || summands.isEmpty()) summands += functionConstant(form.constant * factor)
        return summands.singleOrNull() ?: TranscendentalExpression.Sum(summands)
    }

    private fun literalFormula(literal: Int): TranscendentalFormula {
        val variable = TranscendentalFormula.BooleanVariable(SourceBoolId(Lit.variable(literal)))
        return if (Lit.isPositive(literal)) variable else TranscendentalFormula.Not(variable)
    }

    private fun valueAt(function: TranscendentalFunction, argument: BigFraction): BigFraction? = when (function) {
        TranscendentalFunction.EXP, TranscendentalFunction.COS -> BigFraction.ONE.takeIf { argument.isZero }
        TranscendentalFunction.SIN -> BigFraction.ZERO.takeIf { argument.isZero }
        TranscendentalFunction.LOG -> BigFraction.ZERO.takeIf { argument == BigFraction.ONE }
        else -> null
    }

    companion object {
        fun named(name: String): TranscendentalFunction? = when (name) {
            "exp" -> TranscendentalFunction.EXP
            "log" -> TranscendentalFunction.LOG
            "sin" -> TranscendentalFunction.SIN
            "cos" -> TranscendentalFunction.COS
            else -> null
        }
    }
}

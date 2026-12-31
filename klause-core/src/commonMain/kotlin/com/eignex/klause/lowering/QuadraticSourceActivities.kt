package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.semantic
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
data class QuadraticSourceTerm(val first: Int, val second: Int, val coefficient: SemanticRational)

@InternalKlauseApi
class QuadraticSourceActivities(
    source: LinearSourceProblem,
    private val builder: QuadraticSourceBuilder,
    private val stop: ExecutionControl,
    foldDeclarations: Boolean,
) {
    // Singleton substitution avoids a product coordinate when an exact declaration
    // fixes an operand; under positive tolerance the literal singleton may admit a band.
    private val declarations = source
        .takeIf { foldDeclarations && it.semantics.effective.feasibilityTolerance?.isExact == true }
        ?.let { SingletonSourceDeclarations(it, stop) }

    fun <T> row(row: LinearSourceRow, quadratic: List<T>, sourceTerm: (T) -> QuadraticSourceTerm?): LinearSourceRow? {
        val activity = lift(row.termValues, quadratic, sourceTerm) ?: return null
        fun shifted(bound: SemanticRational?) =
            if (activity.constant == BigFraction.ZERO) bound
            else bound?.let { (it.fraction() - activity.constant).semantic() }
        return LinearSourceRow(activity.terms, shifted(row.lower), shifted(row.upper), row.indicator)
    }

    fun <T> objective(
        objective: LinearSourceObjective,
        quadratic: List<T>,
        sourceTerm: (T) -> QuadraticSourceTerm?,
    ): LinearSourceObjective? {
        val activity = lift(objective.termValues, quadratic, sourceTerm) ?: return null
        val constant = if (activity.constant == BigFraction.ZERO) objective.constant
        else (objective.constant.fraction() + activity.constant).semantic()
        return LinearSourceObjective(activity.terms, constant, objective.sense)
    }

    private fun <T> lift(
        affine: List<LinearSourceTerm>,
        quadratic: List<T>,
        sourceTerm: (T) -> QuadraticSourceTerm?,
    ): Activity? {
        return try {
            val terms = ArrayList<LinearSourceTerm>(affine.size + quadratic.size)
            var constant = BigFraction.ZERO
            if (declarations == null) {
                terms.addAll(affine)
            } else {
                for (term in affine) {
                    if (stop.stoppedAfter()) return null
                    val fixed = declarations.value(term.column)
                    if (fixed == null) terms += term else constant += term.coefficient.fraction() * fixed
                }
            }
            for (written in quadratic) {
                if (stop.stoppedAfter()) return null
                val (first, second, coefficient) = sourceTerm(written) ?: continue
                val left = declarations?.value(first)
                val right = if (first == second) left else declarations?.value(second)
                when {
                    left == BigFraction.ZERO || right == BigFraction.ZERO -> Unit
                    left != null && right != null -> constant += coefficient.fraction() * left * right
                    left != null -> terms += scaledTerm(second, coefficient, left)
                    right != null -> terms += scaledTerm(first, coefficient, right)
                    else -> terms += LinearSourceTerm(builder.product(first, second), coefficient)
                }
            }
            Activity(terms, constant)
        } catch (_: PolynomialSourceInterrupted) {
            null
        }
    }

    private class Activity(val terms: List<LinearSourceTerm>, val constant: BigFraction)
}

private fun scaledTerm(column: Int, coefficient: SemanticRational, scale: BigFraction) =
    LinearSourceTerm(column, (coefficient.fraction() * scale).semantic())

package com.eignex.klause.theory.qflra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants

/** Whether the exact pure-real lane decides every factor in this source model. */
fun Problem.supportsExactLra(): Boolean = numIntVars == 0 && numRealVars != 0 && factors.all { it.exactTheoryOwnable }

@InternalKlauseApi
fun Problem.supportsExactLira(): Boolean = numIntVars != 0 && factors.all { it.exactTheoryOwnable }

@InternalKlauseApi
fun Problem.supportsExactBooleanRelations(): Boolean =
    numIntVars == 0 && numRealVars == 0 && factors.all { it.exactTheoryOwnable }

@InternalKlauseApi
val Factor.exactTheoryOwnable: Boolean
    get() {
        // These Boolean factors guarantee complete integral conjunctions without materializing their linear views.
        if (this is Clause || this is PseudoBoolean || this is ReifiedPseudoBoolean) return true
        val form = linearForm
        return (form is LinearForm.Conjunction || form is LinearForm.Disjunction) && form.rows.all { row ->
            when (val constants = row.constants) {
                is IntegralConstants -> true

                is RealConstants -> constants.bound.isFinite() &&
                    (0 until constants.intCoefficients.sourceSize).all {
                        constants.intCoefficients.sourceAt(it).isFinite()
                    } && (0 until constants.realCoefficients.sourceSize).all {
                        constants.realCoefficients.sourceAt(it).isFinite()
                    }
            }
        }
    }

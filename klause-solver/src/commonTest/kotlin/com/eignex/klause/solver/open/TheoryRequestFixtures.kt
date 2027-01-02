package com.eignex.klause.solver.open
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.theory.PolynomialTheoryRequest
import com.eignex.klause.solver.theory.TranscendentalTheoryRequest
import com.eignex.klause.solver.theory.polynomialRequest

internal fun NonlinearIntegerProblem.pipelineRequest() = NonlinearIntegerTheoryRequest(this, prepareExecutionPlan())

internal fun PolynomialRealProblem.pipelineRequest() = PolynomialTheoryRequest(this)

internal fun TranscendentalProblem.pipelineRequest() = TranscendentalTheoryRequest(this)

// A shared model without finite integers or exactly encodable factors has no polynomial completion.
internal fun Problem.pipelineRequest() = preparePolynomialExecutionPlan().polynomialRequest()

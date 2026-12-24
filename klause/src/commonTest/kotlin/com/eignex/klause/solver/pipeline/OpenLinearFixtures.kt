package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.util.collections.Bits
import kotlin.test.assertIs

// One integer column from zero without an upper bound.
internal fun nonnegativeInteger(): IntBounds =
    IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), Bits(1), Bits(1).also { it.set(0) })

// The rows and the objective of this source under another condition, without its captured interpretation.
internal fun SourceProofContext.restrictedTo(condition: SourceCondition): SourceProofContext = SourceProofContext(
    scope.copy(condition = condition), coordinates, premises, objective, objectiveConstant, semanticsChecker,
)

internal fun OpenTheoryRequest.satisfy(params: TheoryParams, engine: FiniteEngine): OpenTheoryResult =
    assertIs<OpenTheoryExecution.Satisfy>(OpenTheoryPipeline.execute(this, params, engine)).result

internal fun OpenTheoryRequest.optimize(
    params: TheoryParams,
    engine: FiniteEngine,
    cores: Int = 1,
    onAccepted: ((SourceIncumbentPublication) -> Unit)? = null,
): OpenTheoryExecution.Optimize =
    assertIs<OpenTheoryExecution.Optimize>(OpenTheoryPipeline.execute(this, params, engine, cores, onAccepted))

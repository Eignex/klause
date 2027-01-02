package com.eignex.klause.solver.execution

import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.theory.QuadraticIncumbentPublication

/** Streaming publications retain their native source-coordinate and exact-value contracts. */
class SourceExecutionCallbacks(
    /** Finite source samples and portfolio improvements. */
    val finite: FiniteSolveCallbacks = FiniteSolveCallbacks({}, {}),
    /** Checked source improvements with rational objective values. */
    val onLinearIncumbent: ((SourceIncumbentPublication) -> Unit)? = null,
    /** Checked exact polynomial source improvements, including algebraic values. */
    val onQuadraticIncumbent: ((QuadraticIncumbentPublication) -> Unit)? = null,
) {
    private var sourceIncumbent: ((com.eignex.klause.solver.validation.LinearSourceWitness) -> Unit)? = null

    /** Checked original-unit linear point, emitted before its ordinary engine callback. */
    val onLinearSourceIncumbent: ((com.eignex.klause.solver.validation.LinearSourceWitness) -> Unit)?
        get() = sourceIncumbent

    /** Observe original declaration coordinates and source-unit values after source checking. */
    constructor(
        onLinearSourceIncumbent: (com.eignex.klause.solver.validation.LinearSourceWitness) -> Unit,
        finite: FiniteSolveCallbacks = FiniteSolveCallbacks({}, {}),
        onLinearIncumbent: ((SourceIncumbentPublication) -> Unit)? = null,
        onQuadraticIncumbent: ((QuadraticIncumbentPublication) -> Unit)? = null,
    ) : this(finite, onLinearIncumbent, onQuadraticIncumbent) {
        sourceIncumbent = onLinearSourceIncumbent
    }
}

// The callbacks behind a check that every published point must pass.
internal fun FiniteSolveCallbacks.passing(accept: (Sample) -> Boolean) = FiniteSolveCallbacks(
    { sample -> if (accept(sample)) onSample(sample) },
    { improvement -> if (accept(improvement.sample)) onImprovement(improvement) },
)

// A checked source point has its own callback, which a caller passes on where it still applies.
internal fun SourceExecutionCallbacks.passing(accept: (Sample) -> Boolean) = SourceExecutionCallbacks(
    finite.passing(accept),
    onLinearIncumbent = { if (accept(it.sample)) onLinearIncumbent?.invoke(it) },
    onQuadraticIncumbent = { if (accept(it.incumbent.sample)) onQuadraticIncumbent?.invoke(it) },
)

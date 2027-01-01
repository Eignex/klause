package com.eignex.klause.solver.search

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.CpBranching
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake

// A finite component over [count] unconstrained Booleans that leaves their branching to the session.
internal fun freeBooleans(count: Int) = CpSearchComponent(
    PropagationSession(Problem(count, 0, emptyArray(), emptyArray()).bake()), branching = CpBranching.None,
)

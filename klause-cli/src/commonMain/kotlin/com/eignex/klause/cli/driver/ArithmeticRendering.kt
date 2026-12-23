package com.eignex.klause.cli.driver

import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment

internal fun polynomialAssignment(sample: Sample): OpenTheoryAssignment = OpenTheoryAssignment.Sampled(sample)

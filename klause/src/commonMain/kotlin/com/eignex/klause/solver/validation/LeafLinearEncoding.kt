package com.eignex.klause.solver.validation

import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl

internal interface LeafLinearEncoding {
    fun verify(point: Sample, cancellation: ExecutionControl): Boolean
}

internal fun interface LeafLinearEncodingProvider {
    fun resolve(sample: Sample, cancellation: ExecutionControl): LeafLinearEncoding?
}

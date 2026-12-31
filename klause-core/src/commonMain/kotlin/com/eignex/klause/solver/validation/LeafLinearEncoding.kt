package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
interface LeafLinearEncoding {
    fun verify(point: Sample, cancellation: ExecutionControl): Boolean
}

@InternalKlauseApi
fun interface LeafLinearEncodingProvider {
    fun resolve(sample: Sample, cancellation: ExecutionControl): LeafLinearEncoding?
}

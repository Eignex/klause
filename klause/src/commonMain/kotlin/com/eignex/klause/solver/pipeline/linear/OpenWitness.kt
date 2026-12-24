package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.toLongExact

internal fun OpenTheoryAssignment.toSample(model: Problem, invocation: EngineInvocation? = null): Sample {
    require(invocation == null || ((invocation.sourceModel.sameModel(ModelIdentity.of(model)) ||
        invocation.preparedPlan.model === model) && invocation.model.sameModel(ModelIdentity.of(model)))) {
        "theory witness invocation has a different source"
    }
    val ints = List(model.numIntVars) { parseBigInt(intValue(it)) }
    val reals = List(model.numRealVars) { TheoryCompletion.parseRational(realValue(it)) }
    return Sample(
        bools = BooleanArray(model.numBoolVars) { boolValue(it) },
        ints = if (ints.all { it.fitsLong() }) LongArray(ints.size) { ints[it].toLongExact() } else LongArray(0),
        reals = DoubleArray(reals.size) { reals[it].toDouble() },
        exactReals = reals,
        exactInts = ints,
    ).also { sample ->
        sample.witnessCertificate = invocation?.let { binding ->
            EvidenceCertificate.published(CompletedEnginePublication.Witness(binding, sample,
                binding.linearObjective?.evaluateExact(sample)?.toDouble()))
        }
    }
}

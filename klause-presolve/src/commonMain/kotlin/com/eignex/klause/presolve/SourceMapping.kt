package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.backtrack.projectedOutcomes
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class ObjectiveAdjustment(
    val scale: BigFraction = BigFraction.ONE,
    val offset: BigFraction = BigFraction.ZERO,
) {
    init {
        require(scale.signum() > 0) { "objective adjustment must preserve minimization order" }
    }

    val isIdentity: Boolean get() = scale == BigFraction.ONE && offset.isZero

    fun sourceValue(reduced: BigFraction): BigFraction = scale * reduced + offset

    fun reducedValue(source: BigFraction): BigFraction = (source - offset) * scale.reciprocal()

    fun then(next: ObjectiveAdjustment): ObjectiveAdjustment =
        ObjectiveAdjustment(scale * next.scale, scale * next.offset + offset)
}

@InternalKlauseApi
class SourceMapping(
    val source: Problem,
    val target: Problem,
    val guarantees: TransformationGuarantees,
    val rebuild: SourceRebuilds = SourceRebuilds.NONE,
    val objectiveAdjustment: ObjectiveAdjustment = ObjectiveAdjustment(),
    chain: List<SourceMapping> = emptyList(),
    lift: ((Sample) -> Sample)? = null,
) {
    private val reconstruct: (Sample) -> Sample = lift ?: rebuild.asSampleLift() ?: { it }
    val opaqueReconstruction: Boolean = lift != null
    private val capturedChain = chain.toList()
    val stages: List<SourceMapping> get() = capturedChain.ifEmpty { listOf(this) }.toList()

    fun reconstructFrom(model: Problem, sample: Sample): Sample {
        require(model === target) { "reconstruction belongs to a different reduced model" }
        require(sample.numBoolVars == target.numBoolVars && sample.numIntVars == target.numIntVars) {
            "reconstruction needs a complete reduced assignment"
        }
        val lifted = reconstruct(sample)
        return if (source === target) lifted else lifted.copy().also { it.certificateSlot = null }
    }

    fun requireObjectivePreserved(sourceObjective: LinearObjective, targetObjective: LinearObjective, sample: Sample) {
        require(guarantees.objective && guarantees.reconstructability)
        val reconstructed = reconstructFrom(target, sample)
        val expected = objectiveAdjustment.sourceValue(targetObjective.evaluateExact(sample))
        require(sourceObjective.evaluateExact(reconstructed) == expected) {
            "transformation objective adjustment disagrees with source reconstruction"
        }
    }

    fun then(next: SourceMapping): SourceMapping {
        require(target === next.source) { "transformation chain has unrelated model revisions" }
        return SourceMapping(
            source,
            next.target,
            guarantees.then(next.guarantees),
            SourceRebuilds.compose(listOf(rebuild, next.rebuild)),
            objectiveAdjustment.then(next.objectiveAdjustment),
            stages + next.stages,
        ) { sample -> reconstructFrom(target, next.reconstructFrom(next.target, sample)) }
    }
}

@InternalKlauseApi
fun SourceMapping.retainedCoordinates(
    cancellation: ExecutionControl = ExecutionControl.Never,
    fromSource: Problem = source,
): VarRemap? {
    if (cancellation()) return null
    val captured = if (fromSource === source) stages else stages.dropWhile { it.source !== fromSource }
    if (captured.isEmpty()) return null
    for (stage in captured) {
        if (cancellation.stoppedAfter() || stage.opaqueReconstruction ||
            stage.target.numBoolVars < stage.source.numBoolVars ||
            stage.target.numIntVars < stage.source.numIntVars ||
            stage.target.numRealVars < stage.source.numRealVars ||
            (stage.rebuild.sourceRealVars ?: stage.target.numRealVars) != stage.source.numRealVars
        ) {
            return null
        }
    }
    val bools = IntArray(fromSource.numBoolVars)
    val ints = IntArray(fromSource.numIntVars)
    for (id in bools.indices) {
        if (cancellation.stoppedAfter()) return null
        bools[id] = id
    }
    for (id in ints.indices) {
        if (cancellation.stoppedAfter()) return null
        ints[id] = id
    }
    for (stage in captured) {
        // Presolve preserves column slots; reconstructed columns are not direct execution coordinates.
        for (step in stage.rebuild.steps) {
            if (cancellation.stoppedAfter()) return null
            if (step is RebuildStep.RealAffineValue) return null
            val b = step.writtenBool
            if (b in bools.indices) bools[b] = -1
            val i = step.writtenInt
            if (i in ints.indices) ints[i] = -1
        }
    }
    return VarRemap.takeCoordinates(bools, ints)
}

internal fun List<PresolvePass>.transformationGuarantees(
    context: PresolveContext = PresolveContext.EMPTY,
): TransformationGuarantees =
    fold(TransformationGuarantees.IDENTITY) { acc, pass -> acc.then(pass.guaranteesUnder(context)) }

@InternalKlauseApi
fun BacktrackSolver.projectedOutcomes(
    params: BacktrackParams,
    boolVars: IntArray,
    intVars: IntArray,
    mapping: SourceMapping,
): Sequence<SearchOutcome> {
    require(mapping.target === problem && mapping.guarantees.projectedSolutions) {
        "projected enumeration requires complete source coverage for this reduced model"
    }
    return projectedOutcomes(params, boolVars, intVars, source = mapping.source) { sample ->
        mapping.reconstructFrom(problem, sample)
    }
}

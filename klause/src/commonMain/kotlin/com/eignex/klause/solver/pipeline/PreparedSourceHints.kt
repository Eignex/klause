package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.unhintedDefinitionSweep
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.encodingPreparationScope
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ExecutionCapabilities
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.SourceDefinitionReferences
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.affineReconstructions
import com.eignex.klause.solver.plan.followedBy
import com.eignex.klause.solver.plan.reconstructed
import com.eignex.klause.solver.plan.remapped
import com.eignex.klause.solver.plan.sourceCoordinates
import com.eignex.klause.solver.plan.withAliases
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIntMap

internal class PreparedSourceHints(val sweep: DefinitionalSweep?, val objective: IncrementalObjective?)

internal class ProjectedDefinitionHints(
    val hints: List<DefinitionHint>,
    val references: SourceDefinitionReferences?,
) {
    companion object {
        val EMPTY = ProjectedDefinitionHints(emptyList(), null)
    }
}

internal fun PreparedSourceInvocation.partitionBlockHints(
    mapping: SourceMapping,
    blocks: List<IndependentSourceProjection>,
    cancellation: ExecutionControl,
): List<ProjectedDefinitionHints>? {
    if (blocks.isEmpty()) return emptyList()
    val route = engineRoute as? SourceProblemRoute.Finite ?: return null
    val plan = requireNotNull(enginePlan)
    val workingReferences = selection.workingDefinitionReferences
    val hintSource = plan.finiteSourceMapping?.source ?: route.problem
    require(workingReferences != null || mapping.source === hintSource) {
        "hint projection belongs to a different source model"
    }
    if (source.definitionHints.isEmpty() && source.definitionReferences == null && workingReferences == null) {
        return List(blocks.size) { ProjectedDefinitionHints.EMPTY }
    }
    val stop = (cancellation or this.cancellation).encodingPreparationScope()
    if (stop()) return null
    val parent = projectParentHints(plan, route, mapping, stop) ?: return null
    return parent.partitionForBlocks(mapping.target.numBoolVars, mapping.target.numIntVars, blocks, stop)
}

internal fun ProjectedDefinitionHints.partitionForBlocks(
    parentBoolCount: Int,
    parentIntCount: Int,
    blocks: List<IndependentSourceProjection>,
    cancellation: ExecutionControl,
): List<ProjectedDefinitionHints>? {
    if (blocks.isEmpty()) return emptyList()
    if (hints.isEmpty() && references == null) return List(blocks.size) { ProjectedDefinitionHints.EMPTY }
    val stop = cancellation.encodingPreparationScope()
    if (stop()) return null
    val boolOwner = IntArray(parentBoolCount) { -1 }
    val intOwner = IntArray(parentIntCount) { -1 }
    val intLocal = IntArray(parentIntCount) { -1 }
    for ((owner, block) in blocks.withIndex()) {
        stop.charge(block.bools.size.toLong() + block.ints.size)
        if (stop()) return null
        for (parentId in block.bools) boolOwner[parentId] = owner
        for (local in block.ints.indices) {
            val parentId = block.ints[local]
            intOwner[parentId] = owner
            intLocal[parentId] = local
        }
    }
    val remaps = arrayOfNulls<VarRemap>(blocks.size)
    fun remapOf(owner: Int): VarRemap = remaps[owner] ?: run {
        val block = blocks[owner]
        VarRemap.sparse(
            parentBoolCount,
            parentIntCount,
            IntIntMap.build(block.bools, IntArray(block.bools.size) { it }, absent = -1),
            IntIntMap.build(block.ints, IntArray(block.ints.size) { it }, absent = -1),
        ).also { remaps[owner] = it }
    }
    val perBlockHints = Array<MutableList<DefinitionHint>?>(blocks.size) { null }
    for (hint in hints) {
        stop.charge(1)
        if (stop()) return null
        val owner = if (hint is DefinitionHint.Boolean) {
            boolOwner.getOrElse(hint.output) { -1 }
        } else {
            intOwner.getOrElse(hint.output) { -1 }
        }
        if (owner >= 0) {
            hint.remap(remapOf(owner))?.let { mapped ->
                val list = perBlockHints[owner] ?: ArrayList<DefinitionHint>().also { perBlockHints[owner] = it }
                list.add(mapped)
            }
        }
    }
    val perBlockInts = references?.let { Array<IntArrayList?>(blocks.size) { null } }
    val perBlockFolds = references?.let { Array<MutableList<BoolFoldDefinition>?>(blocks.size) { null } }
    if (references != null && perBlockInts != null && perBlockFolds != null) {
        for (id in references.integers) {
            stop.charge(1)
            if (stop()) return null
            val owner = intOwner.getOrElse(id) { -1 }
            if (owner >= 0) {
                val list = perBlockInts[owner] ?: IntArrayList().also { perBlockInts[owner] = it }
                list.add(intLocal[id])
            }
        }
        for (fold in references.folds) {
            stop.charge(1)
            if (stop()) return null
            val owner = boolOwner.getOrElse(fold.out) { -1 }
            if (owner >= 0) {
                val mapped = fold.remapped(remapOf(owner), stop) { return null }
                if (mapped != null) {
                    val list = perBlockFolds[owner]
                        ?: ArrayList<BoolFoldDefinition>().also { perBlockFolds[owner] = it }
                    list.add(mapped)
                }
            }
        }
    }
    return List(blocks.size) { owner ->
        val blockHintList = perBlockHints[owner] ?: emptyList()
        val blockRefs = if (references == null) {
            null
        } else {
            SourceDefinitionReferences(
                perBlockInts?.get(owner)?.toIntArray() ?: IntArray(0),
                perBlockFolds?.get(owner) ?: emptyList(),
            )
        }
        if (blockHintList.isEmpty() && blockRefs == null) {
            ProjectedDefinitionHints.EMPTY
        } else {
            ProjectedDefinitionHints(blockHintList, blockRefs)
        }
    }
}

internal fun PreparedSourceInvocation.heuristicHints(
    problem: Problem,
    objective: LinearObjective?,
    mapping: SourceMapping?,
    cancellation: ExecutionControl,
    strategies: Set<ExecutionStrategy>,
    capabilities: ExecutionCapabilities,
    clausesOnly: Boolean = false,
    blockHints: ProjectedDefinitionHints? = null,
): PreparedSourceHints? {
    val route = engineRoute as? SourceProblemRoute.Finite ?: return null
    val workingReferences = selection.workingDefinitionReferences
    val plan = requireNotNull(enginePlan)
    if (blockHints == null) {
        val projection = requireNotNull(mapping) { "hint projection requires its source mapping" }
        val hintSource = plan.finiteSourceMapping?.source ?: route.problem
        require(workingReferences != null || projection.source === hintSource) {
            "hint projection belongs to a different source model"
        }
        require(
            problem === projection.target || (
                problem is BakedProblem &&
                    problem.numBoolVars == projection.target.numBoolVars &&
                    problem.numIntVars == projection.target.numIntVars &&
                    problem.numRealVars == projection.target.numRealVars &&
                    problem.numFactors == projection.target.numFactors &&
                    problem.factors.indices.all { problem.factors[it] === projection.target.factors[it] }
                ),
        ) {
            "hint projection belongs to a different execution model"
        }
    }
    val targetOperation = if (objective == null && blockHints != null) ExecutionOperation.SATISFY else operation
    if (strategies.none { it != ExecutionStrategy.COMPLETE && capabilities.admission(it, targetOperation).runnable }) {
        return null
    }
    val definitions = source.definitionHints
    val stop = (cancellation or this.cancellation).encodingPreparationScope()
    if (stop()) return null
    if (definitions.isEmpty() && source.definitionReferences == null && workingReferences == null) {
        val sweep = unhintedDefinitionSweep(problem, stop) ?: return null
        val functional = objective?.let { sweep.functionalObjective(it, stop) }
        return if (stop()) null else PreparedSourceHints(sweep, functional)
    }
    val mapped = blockHints
        ?: projectParentHints(plan, route, requireNotNull(mapping), stop)
        ?: return null
    val hints = mapped.hints
    val references = mapped.references
    if (references == null) {
        val sweep = DefinitionalSweep.fromSource(problem, hints, stop)
        if (stop()) return null
        val functional = objective?.let { sweep?.functionalObjective(it, stop) }
        return if (stop()) null else PreparedSourceHints(sweep, functional)
    }
    val moveFolds = references.foldsForMoves(objective, stop) ?: return null
    val inferred = DefinitionalSweep.infer(problem, references.integers, moveFolds, stop, clausesOnly)
    if (stop()) return null
    val sweep = DefinitionalSweep.withSource(problem, inferred, hints, stop)
    if (stop()) return null
    val gradient = if (objective != null && references.folds.isNotEmpty()) {
        val allFolds = DefinitionalSweep.infer(problem, references.integers, references.folds, stop, clausesOnly)
        if (stop()) return null
        DefinitionalSweep.withSource(problem, allFolds, hints, stop)
    } else sweep
    if (stop()) return null
    val captureBooleanCosts = sweep == null && ExecutionStrategy.LOCAL_SEARCH in strategies &&
        problem.semantics.effective.format == SourceFormat.WCNF &&
        problem.numBoolVars <= 1_000_000 && problem.numIntVars == 0 && problem.numRealVars == 0
    val functional = objective?.let {
        gradient?.functionalObjective(
            it, stop, captureBooleanCosts,
            compactBoolean = clausesOnly && hints.isEmpty() && sweep == null && !captureBooleanCosts,
        )
    }
    return if (stop()) null else PreparedSourceHints(sweep, functional)
}

private fun PreparedSourceInvocation.projectParentHints(
    plan: PreparedSourcePlan,
    route: SourceProblemRoute.Finite,
    projection: SourceMapping,
    stop: ExecutionControl,
): ProjectedDefinitionHints? {
    val workingReferences = selection.workingDefinitionReferences
    return if (workingReferences == null) {
        projectDefinitionHints(plan, projection, source.definitionHints, stop)
    } else {
        // The priced folds belong to the guarded model, whose source lift drops their outputs.
        val retained = projection.retainedCoordinates(stop, fromSource = route.problem) ?: return null
        ProjectedDefinitionHints(emptyList(), workingReferences.remapped(retained, stop) ?: return null)
    }
}

private fun PreparedSourceInvocation.projectDefinitionHints(
    plan: PreparedSourcePlan,
    projection: SourceMapping,
    definitions: List<DefinitionHint>,
    stop: ExecutionControl,
): ProjectedDefinitionHints? {
    val retained = projection.retainedCoordinates(stop) ?: return null
    val planned = plan.sourceCoordinates(stop) ?: return null
    val coordinates = planned.followedBy(retained, stop) ?: return null
    // Affine elimination keeps a reconstructed column's partner in its place, so a hint over that column
    // still holds on the reduced model once the reconstruction is substituted into it.
    val reconstructions = projection.affineReconstructions(retained, stop) ?: return null
    val aliased = if (reconstructions.isEmpty()) {
        coordinates
    } else {
        planned.followedBy(retained.withAliases(reconstructions), stop) ?: return null
    }
    val hints = ArrayList<DefinitionHint>()
    for (hint in definitions) {
        if (stop()) return null
        stop.charge(1)
        val direct = hint.remap(coordinates)
        val reconstructed = if (direct != null || reconstructions.isEmpty()) null else {
            when (val original = hint.remap(planned)) {
                is DefinitionHint.Linear -> original.reconstructed(reconstructions)
                is DefinitionHint.Comparison -> original.reconstructed(reconstructions, stop)
                else -> null
            }
        }
        if (stop()) return null
        val mapped = direct ?: reconstructed?.remap(retained) ?: hint.remap(aliased)
        mapped?.let(hints::add)
    }
    val references = source.definitionReferences?.let { it.remapped(coordinates, stop) ?: return null }
    return ProjectedDefinitionHints(hints, references)
}

private fun SourceDefinitionReferences.foldsForMoves(
    objective: LinearObjective?,
    cancellation: ExecutionControl,
): List<BoolFoldDefinition>? {
    if (objective == null) return emptyList()
    val weights = objective.boolWeightValues
    val retained = ArrayList<BoolFoldDefinition>()
    for (fold in folds) {
        cancellation.charge(1)
        if (cancellation()) return null
        var priced = true
        for (literal in fold.literalValues) {
            cancellation.charge(1)
            if (cancellation()) return null
            val id = Lit.variable(literal)
            if (id !in weights.indices || weights[id] == 0L) priced = false
        }
        // Unit folds preserve literal moves; wider unpriced folds remain searched for feasibility repair.
        if (fold.literalValues.size == 1 || priced) retained += fold
    }
    return if (cancellation()) null else retained
}

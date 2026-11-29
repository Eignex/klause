package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.PropagationCapability
import com.eignex.klause.util.ExecutionControl

internal fun PreparedFactorProjections.hasFinitePeer(index: Int): Boolean =
    problem.factors[index].variables.reals.isEmpty() &&
        capabilities(index).propagation != PropagationCapability.UNSUPPORTED

internal fun Problem.finiteFactorPeer(indices: List<Int>): Problem = Problem.of(
    numBoolVars, numIntVars, declaredIntDomains,
    Array(indices.size) { factors[indices[it]] },
    impliedFactorMask?.let { mask -> BooleanArray(indices.size) { mask[indices[it]] } },
    hasSymmetryBreaking, settings = settings, semantics = semantics,
)

internal fun Problem.finiteFactorPeer(
    indices: List<Int>,
    integers: List<Int>,
    mapping: VarRemap,
    stop: ExecutionControl,
): Problem? {
    val domains = Array(integers.size) {
        stop.polynomialSourceCheckpoint(1)
        declaredIntDomains.boundedFiniteDomain(integers[it]) ?: return null
    }
    return Problem.of(
        numBoolVars, integers.size, domains,
        Array(indices.size) {
            stop.polynomialSourceCheckpoint(1)
            factors[indices[it]].remap(mapping)
        },
        impliedFactorMask?.let { mask -> BooleanArray(indices.size) { mask[indices[it]] } },
        hasSymmetryBreaking, settings = settings, semantics = semantics,
    )
}

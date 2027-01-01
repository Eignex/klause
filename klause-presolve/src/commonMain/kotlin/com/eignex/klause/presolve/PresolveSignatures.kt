package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.structural.StreamingKeySink
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.hash.Sha256

// Canonical digest of the prepared model, objective and root deductions, independent of wall time or memory addresses.
@InternalKlauseApi
fun presolvedModelSignature(
    problem: Problem,
    objective: LinearObjective?,
    infeasible: Boolean = false,
): String {
    val hasher = Sha256()
    hasher.updateString("klause-presolved-model-v1")
    hasher.updateBoolean(infeasible)
    hasher.updateInt(problem.numBoolVars)
    hasher.updateInt(problem.numIntVars)
    hasher.updateInt(problem.numRealVars)
    hasher.updateInt(problem.factors.size)
    val bounds = problem.intBounds
    for (v in 0 until problem.numIntVars) {
        hasher.updateBoolean(bounds.hasLower(v))
        hasher.updateLong(if (bounds.hasLower(v)) bounds.lower(v) else 0L)
        hasher.updateBoolean(bounds.hasUpper(v))
        hasher.updateLong(if (bounds.hasUpper(v)) bounds.upper(v) else 0L)
        val declared = problem.intDomainOrNull(v)
        hasher.updateBoolean(declared != null)
        if (declared != null) hasher.hashDomain(declared)
    }
    for (v in 0 until problem.numRealVars) {
        hasher.updateDouble(problem.realLower[v])
        hasher.updateDouble(problem.realUpper[v])
    }
    val baked = problem as? BakedProblem
    hasher.updateBoolean(baked != null)
    if (baked != null) {
        val root = baked.rootDeductions
        hasher.updateBoolean(root is PropagationResult.Unsat)
        if (root is PropagationResult.Implied) {
            hasher.updateInt(root.boolKeys.size)
            for (i in root.boolKeys.indices) {
                hasher.updateInt(root.boolKeys[i])
                hasher.updateBoolean(root.boolValues[i])
            }
        }
        for (v in 0 until baked.numIntVars) {
            hasher.hashDomain(baked.rootIntDomain(v))
        }
    }
    val keys = StreamingKeySink(hasher::updateLong)
    for (factor in problem.factors) {
        when (factor) {
            is Clause -> factor.writeStructuralKey(keys)
            is Table -> factor.writeStructuralKey(keys)
            is Mdd -> factor.writeStructuralKey(keys)
            else -> factor.structuralKey().writeTo(hasher::updateLong)
        }
    }
    hasher.updateBoolean(objective != null)
    if (objective != null) {
        hasher.updateLong(objective.constant)
        val bools = objective.boolWeightValues
        for (i in bools.indices) {
            if (bools[i] != 0L) {
                hasher.updateInt(i)
                hasher.updateLong(bools[i])
            }
        }
        hasher.updateInt(-1)
        val ints = objective.intCoefficientValues
        for (i in ints.indices) {
            if (ints[i] != 0L) {
                hasher.updateInt(i)
                hasher.updateLong(ints[i])
            }
        }
        hasher.updateInt(-1)
        val reals = objective.realCoefficientValues
        for (i in reals.indices) {
            if (reals[i] != 0.0) {
                hasher.updateInt(i)
                hasher.updateDouble(reals[i])
            }
        }
        hasher.updateInt(-1)
    }
    return hasher.digestHex()
}

// Deterministic digest across independently prepared blocks; null when no block reported a signature.
@InternalKlauseApi
fun composeBlockModelSignatures(signatures: List<String?>): String? {
    if (signatures.none { it != null }) return null
    val hasher = Sha256()
    hasher.updateString("klause-presolved-blocks-v1")
    hasher.updateInt(signatures.size)
    for (signature in signatures) {
        hasher.updateBoolean(signature != null)
        if (signature != null) hasher.updateString(signature)
    }
    return hasher.digestHex()
}

private fun Sha256.hashDomain(domain: IntDomain) {
    updateLong(domain.min)
    updateLong(domain.max)
    val holes = domain.holeCount
    updateLong(holes)
    if (holes == 0L) return
    val values = domain.valueCount
    updateLong(values)
    when {
        holes <= SIGNATURE_MAX_DOMAIN_ENTRIES -> {
            updateByte(1)
            domain.forEachHole { updateLong(it) }
        }
        values <= SIGNATURE_MAX_DOMAIN_ENTRIES -> {
            updateByte(2)
            domain.spanOrNull(SIGNATURE_MAX_DOMAIN_ENTRIES)?.forEach { updateLong(it) }
        }
        else -> updateByte(3)
    }
}

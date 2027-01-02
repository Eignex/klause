package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.klause.solver.search.OWN_ORIGIN
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.arrays.partitionPoint
import com.eignex.util.collections.LongHashSet

@InternalKlauseApi
fun PropagationState.exportGlueClauses(
    maxLbd: Int,
    maxLen: Int,
    skipPerm: Boolean,
    alreadyShared: ((Long) -> Boolean?)?,
    minAdmissionKey: Long,
    cancelled: () -> Boolean,
    exportBoolVarLimit: Int,
): List<SharedClause>? {
    val improved = lbdImprovedAdmissions
    if (minAdmissionKey > 0L && nextLearnedAdmissionKey <= minAdmissionKey && improved.isEmpty()) {
        return emptyList()
    }
    val native = nativeEngine
    val count = learnedPolicy.size
    val startIdx = firstLearnedIndexAtLeast(minAdmissionKey, count)
    val export = GlueExport(maxLbd, maxLen, skipPerm, alreadyShared)
    if (minAdmissionKey > 0L && !improved.isEmpty() && startIdx > 0) {
        val visited = if (improved.size > 1) LongHashSet(improved.size) else null
        for (k in 0 until improved.size) {
            if (cancelled()) return null
            val key = improved[k]
            if (visited != null && !visited.add(key)) continue
            val idx = findLearnedIndexByAdmission(key, startIdx)
            if (idx >= 0 && !exportGlueClauseAt(idx, native, export)) return null
        }
    }
    for (i in startIdx until count) {
        if (cancelled()) return null
        if (!exportGlueClauseAt(i, native, export)) return null
    }
    if (native?.pbRows?.exportGlue(export, cancelled, minAdmissionKey) == false || cancelled()) return null
    val out = export.out
    if (exportBoolVarLimit < numBoolVars) {
        out.retainAll { clause -> clause.boolLits.all { Lit.variable(it) < exportBoolVarLimit } }
    }
    exportedLearnedAdmissions = nextLearnedAdmissionKey
    improved.clear()
    return out
}

private fun PropagationState.firstLearnedIndexAtLeast(minAdmissionKey: Long, count: Int): Int {
    if (minAdmissionKey <= 0L || count == 0) return 0
    if (learnedPolicy.admissionKeyOf(count - 1) < minAdmissionKey) return count
    return partitionPoint(0, count) { learnedPolicy.admissionKeyOf(it) < minAdmissionKey }
}

private fun PropagationState.findLearnedIndexByAdmission(admissionKey: Long, endExclusive: Int): Int {
    val index = partitionPoint(0, endExclusive) { learnedPolicy.admissionKeyOf(it) < admissionKey }
    return if (index < endExclusive && learnedPolicy.admissionKeyOf(index) == admissionKey) index else -1
}

private fun PropagationState.exportGlueClauseAt(
    i: Int,
    native: NativeSatState?,
    export: GlueExport,
): Boolean {
    // Permanent clauses are search-conditioned assertions (the incumbent objective bound, blocking
    // nogoods), not globally valid resolvents; a caller learning under assumptions must skip them.
    if (export.skipPermanent && learnedClausePermanent(i)) return true
    // Another arm's clause, or one inprocessing derived from it, is that arm's to publish.
    if (learnedClauseOrigin(i) != OWN_ORIGIN) return true
    val lbd = learnedClauseLbd(i)
    if (lbd > export.maxLbd) return true
    if (native != null) {
        if (native.policy.retiredOf(i)) return true
        val length = native.literalCountOf(i)
        if (length > export.maxLen) return true
        val tokens = export.tokensFor(length)
        for (offset in 0 until length) tokens[offset] = native.literalOf(i, offset).toLong()
        val key = SharedClause.contentKey(tokens, length)
        return export.publish(key) {
            val exported = native.literalsOf(i)
            if (exported.isNotEmpty()) SharedClause(exported, emptyLongArray(), lbd, key)
            else asSharedClause(exported, lbd, key)
        }
    }
    if (learned.retiredOf(i)) return true
    when (val prop = learned[i]) {
        FlatLearnedClausePropagator -> {
            val flat = checkNotNull(generalLearnedClauses)
            val length = flat.literalCountOf(i)
            if (length == 0 || length > export.maxLen) return true
            val tokens = export.tokensFor(length)
            for (offset in 0 until length) {
                val lit = flat.literalOf(i, offset)
                val variable = Lit.variable(lit)
                tokens[offset] = if (variable < problem.numBoolVars) lit.toLong() else {
                    val atom = variable - problem.numBoolVars
                    SharedClause.atomToken(atoms.intVar[atom].toLong(),
                        atoms.kind[atom].ordinal.toLong(),
                        atoms.threshold[atom], if (Lit.isPositive(lit)) 0L else 1L)
                }
            }
            val key = SharedClause.contentKey(tokens, length)
            return export.publish(key) {
                asSharedClause(flat.literalsCopy(i), lbd, key)
            }
        }

        is WatchedPseudoBooleanPropagator ->
            return export.row(prop.literals, prop.weights, prop.boundValue, prop.limit, lbd)
        is LearnedExactPbPropagator ->
            return export.row(prop.literals, prop.weights, prop.degree, prop.limit, lbd)
        else -> return true
    }
}

internal fun PropagationState.asSharedClause(lits: IntArray, lbd: Int, key: Long?): SharedClause {
    val numBool = numBoolVars
    var boolCount = 0
    for (lit in lits) if (Lit.variable(lit) < numBool) boolCount++
    val bools = if (boolCount == 0) emptyIntArray() else IntArray(boolCount)
    val quads = if (boolCount == lits.size) {
        emptyLongArray()
    } else LongArray((lits.size - boolCount) * SharedClause.QUAD)
    var bi = 0
    var qi = 0
    for (lit in lits) {
        val v = Lit.variable(lit)
        if (v < numBool) {
            bools[bi++] = lit
        } else {
            val atomId = v - numBool
            quads[qi++] = atoms.intVar[atomId].toLong()
            quads[qi++] = atoms.kind[atomId].ordinal.toLong()
            quads[qi++] = atoms.threshold[atomId]
            quads[qi++] = if (Lit.isPositive(lit)) 0L else 1L
        }
    }
    return if (key == null) SharedClause(bools, quads, lbd) else SharedClause(bools, quads, lbd, key)
}

internal fun PropagationState.importSharedClause(
    shared: SharedClause,
    origin: Int,
    cancellation: ExecutionControl,
): Boolean {
    val pb = shared.pb
    if (pb != null) {
        work += shared.boolLits.size.toLong() * 2L
        val compact = pb.compactWeights
        finiteWork.cancellation = cancellation
        val fid = try {
            if (compact != null) {
                addLearnedPb(compact, shared.boolLits, pb.compactDegree, shared.lbd, permanent = false,
                    origin = origin)
            } else {
                addLearnedPb(checkNotNull(pb.exactWeights), shared.boolLits, checkNotNull(pb.exactDegree),
                    shared.lbd, permanent = false, origin = origin)
            }
        } catch (_: FinitePropagationInterrupted) {
            runCancelled = true
            return false
        }
        if (nativeEngine == null) deferLearnedAttachment(fid)
        return true
    }
    work += shared.boolLits.size.toLong() + shared.atomQuads.size
    val lits = if (shared.atomQuads.isEmpty()) shared.boolLits else {
        val translated = IntArray(shared.boolLits.size + shared.atomQuads.size / SharedClause.QUAD)
        var j = 0
        for (l in shared.boolLits) translated[j++] = l
        var i = 0
        while (i < shared.atomQuads.size) {
            val intVar = shared.atomQuads[i].toInt()
            val kind = shared.atomQuads[i + 1].toInt()
            val threshold = shared.atomQuads[i + 2]
            val positive = shared.atomQuads[i + 3] == 0L
            val virtualVar = when (kind) {
                0 -> atomVarGe(intVar, threshold)
                1 -> atomVarLe(intVar, threshold)
                else -> atomVarEq(intVar, threshold)
            }
            translated[j++] = Lit.make(virtualVar, positive)
            i += SharedClause.QUAD
        }
        translated
    }
    val fid = addLearnedClause(Clause(lits), shared.lbd, permanent = false, origin = origin)
    if (nativeEngine == null) deferLearnedAttachment(fid)
    return true
}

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
    val out = ArrayList<SharedClause>()
    val improved = lbdImprovedAdmissions
    if (minAdmissionKey > 0L && nextLearnedAdmissionKey <= minAdmissionKey && improved.isEmpty()) {
        return out
    }
    val native = nativeEngine
    val count = learnedPolicy.size
    val startIdx = firstLearnedIndexAtLeast(minAdmissionKey, count)
    var tokens = emptyLongArray()
    if (minAdmissionKey > 0L && !improved.isEmpty() && startIdx > 0) {
        val visited = if (improved.size > 1) LongHashSet(improved.size) else null
        for (k in 0 until improved.size) {
            if (cancelled()) return null
            val key = improved[k]
            if (visited != null && !visited.add(key)) continue
            val idx = findLearnedIndexByAdmission(key, startIdx)
            if (idx >= 0) {
                tokens = exportGlueClauseAt(idx, native, maxLbd, maxLen, skipPerm, tokens, alreadyShared, out)
                    ?: return null
            }
        }
    }
    for (i in startIdx until count) {
        if (cancelled()) return null
        tokens = exportGlueClauseAt(i, native, maxLbd, maxLen, skipPerm, tokens, alreadyShared, out)
            ?: return null
    }
    val nativePb = native?.pbRows
    if (nativePb != null && !nativePb.exportGlue(
            maxLbd, maxLen, skipPerm, tokens, alreadyShared, cancelled, out, minAdmissionKey,
        )
    ) return null
    if (cancelled()) return null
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
    maxLbd: Int,
    maxLen: Int,
    skipPerm: Boolean,
    initialTokens: LongArray,
    alreadyShared: ((Long) -> Boolean?)?,
    out: MutableList<SharedClause>,
): LongArray? {
    // Permanent clauses are search-conditioned assertions (the incumbent objective bound, blocking
    // nogoods), not globally valid resolvents; a caller learning under assumptions must skip them.
    if (skipPerm && learnedClausePermanent(i)) return initialTokens
    // Another arm's clause, or one inprocessing derived from it, is that arm's to publish.
    if (learnedClauseOrigin(i) != OWN_ORIGIN) return initialTokens
    val lbd = learnedClauseLbd(i)
    if (lbd > maxLbd) return initialTokens
    var tokens = initialTokens
    if (native != null) {
        if (native.policy.retiredOf(i)) return tokens
        val length = native.literalCountOf(i)
        if (length > maxLen) return tokens
        if (tokens.size < length) tokens = LongArray(length)
        for (offset in 0 until length) tokens[offset] = native.literalOf(i, offset).toLong()
        val key = SharedClause.contentKey(tokens, length)
        val proceed = exportUnlessShared(key, alreadyShared, out) {
            val exported = native.literalsOf(i)
            if (exported.isNotEmpty()) SharedClause(exported, emptyLongArray(), lbd, key)
            else asSharedClause(exported, lbd, key)
        }
        return if (proceed) tokens else null
    }
    if (learned.retiredOf(i)) return tokens
    when (val prop = learnedClauses[i]) {
        FlatLearnedClausePropagator -> {
            val flat = checkNotNull(generalLearnedClauses)
            val length = flat.literalCountOf(i)
            if (length == 0 || length > maxLen) return tokens
            if (tokens.size < length) tokens = LongArray(length)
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
            val proceed = exportUnlessShared(key, alreadyShared, out) {
                asSharedClause(flat.literalsCopy(i), lbd, key)
            }
            if (!proceed) return null
        }

        is WatchedPseudoBooleanPropagator -> {
            val need = minOf(prop.literals.size, maxLen.coerceAtLeast(0))
            if (tokens.size < need) tokens = LongArray(need)
            if (!exportCompactPbRow(
                    prop.literals, prop.weights, prop.boundValue, prop.limit,
                    lbd, maxLen, tokens, alreadyShared, out,
                )
            ) return null
        }

        is LearnedExactPbPropagator -> {
            val need = minOf(prop.literals.size, maxLen.coerceAtLeast(0))
            if (tokens.size < need) tokens = LongArray(need)
            if (!exportExactPbRow(
                    prop.literals, prop.weights, prop.degree, prop.limit,
                    lbd, maxLen, tokens, alreadyShared, out,
                )
            ) return null
        }

        else -> Unit
    }
    return tokens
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

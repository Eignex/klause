package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.theory.qfnra.PolynomialSigns.ALL_SIGNS
import com.eignex.klause.theory.qfnra.PolynomialSigns.NEGATIVE_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.POSITIVE_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.ZERO_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.addSigns
import com.eignex.klause.theory.qfnra.PolynomialSigns.evenPowerSigns
import com.eignex.klause.theory.qfnra.PolynomialSigns.multiplySigns
import com.eignex.klause.theory.qfnra.PolynomialSigns.relationSigns
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList

@InternalKlauseApi
fun preparePolynomialSignRefutation(
    atoms: List<PolynomialAtom>,
    realCount: Int,
    arithmetic: PolynomialArithmetic,
): Iterator<Boolean?> = preparePolynomialSignPropagation(atoms, realCount, arithmetic, null)

internal fun preparePolynomialSignPropagation(
    atoms: List<PolynomialAtom>,
    realCount: Int,
    arithmetic: PolynomialArithmetic,
    onDomains: ((PolynomialSignDomains) -> Unit)?,
): Iterator<Boolean?> = sequence {
    val propagation = PolynomialSignPropagation(realCount, arithmetic)
    for (result in propagation.prepare(atoms)) {
        if (result == false) onDomains?.invoke(propagation.domains())
        yield(result)
    }
}.iterator()

@InternalKlauseApi
class PolynomialSignPropagation(realCount: Int, private val arithmetic: PolynomialArithmetic) {
    private val domains = IntArray(realCount) {
        arithmetic.step()
        ALL_SIGNS
    }

    // For each variable and sign bit (0=NEG, 1=ZERO, 2=POS), the constraint index that eliminated that bit, or -1.
    private val signReasons = IntArray(realCount * SIGN_BITS) { -1 }
    private val adjacent = Array(realCount) {
        arithmetic.step()
        IntArrayList()
    }
    private val constraints = ArrayList<SignConstraint>()
    private val constraintTags = IntArrayList()
    private val domainTrailVars = IntArrayList()
    private val domainTrailPrev = IntArrayList()
    private val pending = IntArrayDeque()
    private var checking = false
    private var refuted = false
    private var conflictConstraint = -1

    fun checkpoint(): Checkpoint {
        check(!checking && !refuted)
        return Checkpoint(constraints.size, domainTrailVars.size)
    }

    fun restore(checkpoint: Checkpoint) {
        require(checkpoint.constraintCount in 0..constraints.size)
        require(checkpoint.domainTrailSize in 0..domainTrailVars.size)
        while (pending.isNotEmpty()) {
            arithmetic.step()
            val index = pending.removeLast()
            if (index < constraints.size) constraints[index].queued = false
        }
        while (domainTrailVars.size > checkpoint.domainTrailSize) {
            arithmetic.step()
            val last = domainTrailVars.size - 1
            val variable = domainTrailVars[last]
            val previous = domainTrailPrev[last]
            val restored = previous and domains[variable].inv()
            domains[variable] = previous
            val base = variable * SIGN_BITS
            if (restored and NEGATIVE_SIGN != 0) signReasons[base] = -1
            if (restored and ZERO_SIGN != 0) signReasons[base + 1] = -1
            if (restored and POSITIVE_SIGN != 0) signReasons[base + 2] = -1
            domainTrailVars.truncateTo(last)
            domainTrailPrev.truncateTo(last)
        }
        for (index in constraints.lastIndex downTo checkpoint.constraintCount) {
            arithmetic.step()
            val constraint = constraints.removeAt(index)
            val variables = constraint.variables
            for (pos in variables.indices) {
                arithmetic.step()
                val list = adjacent[variables[pos]]
                check(list[list.size - 1] == index)
                list.truncateTo(list.size - 1)
            }
        }
        constraintTags.truncateTo(checkpoint.constraintCount)
        checking = false
        refuted = false
        conflictConstraint = -1
    }

    fun domains(): PolynomialSignDomains {
        check(!checking && !refuted)
        return PolynomialSignDomains(domains)
    }

    // Causal subset of constraint tags (or indices when no tags were supplied) sufficient to re-derive the conflict.
    fun conflictCoreTags(): IntArray {
        check(refuted && conflictConstraint >= 0)
        val visited = BooleanArray(constraints.size)
        val queue = IntArrayDeque()
        val result = IntArrayList()
        visited[conflictConstraint] = true
        queue.addLast(conflictConstraint)
        while (queue.isNotEmpty()) {
            arithmetic.step()
            val current = queue.removeFirst()
            result.add(constraintTags[current])
            val variables = constraints[current].variables
            for (pos in variables.indices) {
                arithmetic.step()
                val variable = variables[pos]
                val eliminated = ALL_SIGNS and domains[variable].inv()
                if (eliminated == 0) continue
                val base = variable * SIGN_BITS
                if (eliminated and NEGATIVE_SIGN != 0) enqueueReason(signReasons[base], visited, queue)
                if (eliminated and ZERO_SIGN != 0) enqueueReason(signReasons[base + 1], visited, queue)
                if (eliminated and POSITIVE_SIGN != 0) enqueueReason(signReasons[base + 2], visited, queue)
            }
        }
        return result.toIntArray()
    }

    private fun enqueueReason(reason: Int, visited: BooleanArray, queue: IntArrayDeque) {
        if (reason >= 0 && !visited[reason]) {
            visited[reason] = true
            queue.addLast(reason)
        }
    }

    fun prepare(atoms: List<PolynomialAtom>, tags: IntArray? = null): Iterator<Boolean?> = sequence {
        check(!checking && !refuted)
        require(tags == null || tags.size == atoms.size)
        checking = true
        for (i in atoms.indices) {
            arithmetic.step()
            val atom = atoms[i]
            val index = constraints.size
            val constraint = compileConstraint(atom, arithmetic)
            val variables = constraint.variables
            for (pos in variables.indices) {
                arithmetic.step()
                val variable = variables[pos]
                require(variable in domains.indices)
                adjacent[variable].add(index)
            }
            constraints.add(constraint)
            constraintTags.add(tags?.get(i) ?: index)
            pending.addLast(index)
            yield(null)
        }
        while (pending.isNotEmpty()) {
            arithmetic.step()
            val constraintIndex = pending.removeFirst()
            val constraint = constraints[constraintIndex]
            constraint.queued = false
            if (propagateConstraint(constraintIndex, constraint)) {
                arithmetic.step()
                refuted = true
                conflictConstraint = constraintIndex
                yield(true)
                return@sequence
            }
            yield(null)
        }
        arithmetic.step()
        checking = false
        yield(false)
    }.iterator()

    private fun propagateConstraint(constraintIndex: Int, constraint: SignConstraint): Boolean {
        if (possibleSigns(constraint, domains, arithmetic) and constraint.allowed == 0) return true
        val variables = constraint.variables
        var changed = false
        for (pos in variables.indices) {
            arithmetic.step()
            val variable = variables[pos]
            val previous = domains[variable]
            if (!changed && (previous and (previous - 1)) == 0) continue
            val restricted = restrictVariable(constraint, variable, previous)
            if (restricted == 0) return true
            if (restricted == previous) continue
            domainTrailVars.add(variable)
            domainTrailPrev.add(previous)
            val eliminated = previous and restricted.inv()
            val base = variable * SIGN_BITS
            if (eliminated and NEGATIVE_SIGN != 0) signReasons[base] = constraintIndex
            if (eliminated and ZERO_SIGN != 0) signReasons[base + 1] = constraintIndex
            if (eliminated and POSITIVE_SIGN != 0) signReasons[base + 2] = constraintIndex
            domains[variable] = restricted
            changed = true
            enqueueNeighbors(variable)
        }
        return false
    }

    private fun restrictVariable(constraint: SignConstraint, variable: Int, previous: Int): Int {
        var restricted = previous
        var sign = NEGATIVE_SIGN
        while (sign <= POSITIVE_SIGN) {
            arithmetic.step()
            if (previous and sign != 0 &&
                possibleSigns(constraint, domains, arithmetic, variable, sign) and constraint.allowed == 0
            ) restricted = restricted and sign.inv()
            sign = sign shl 1
        }
        return restricted
    }

    private fun enqueueNeighbors(variable: Int) {
        val neighbors = adjacent[variable]
        for (position in 0 until neighbors.size) {
            val neighbor = neighbors[position]
            arithmetic.step()
            if (!constraints[neighbor].queued) {
                pending.addLast(neighbor)
                constraints[neighbor].queued = true
            }
        }
    }

    @InternalKlauseApi
    class Checkpoint(val constraintCount: Int, val domainTrailSize: Int)

    @InternalKlauseApi
    companion object {
        private const val SIGN_BITS = 3
        val EMPTY_CHECKPOINT = Checkpoint(0, 0)
    }
}

@InternalKlauseApi
class PolynomialSignDomains(private val domains: IntArray) {
    fun truth(atom: PolynomialAtom, arithmetic: PolynomialArithmetic): Boolean? {
        arithmetic.step()
        val signs = possibleSigns(atom.polynomial.terms, domains, arithmetic)
        val allowed = relationSigns(atom.relation)
        return when {
            signs and allowed == 0 -> false
            signs and allowed.inv() == 0 -> true
            else -> null
        }
    }
}

private class SignConstraint(
    val variables: IntArray,
    val termSigns: IntArray,
    val termOffsets: IntArray,
    val factorVars: IntArray,
    val factorEven: BooleanArray,
    val allowed: Int,
) {
    var queued: Boolean = true
}

private fun compileConstraint(atom: PolynomialAtom, arithmetic: PolynomialArithmetic): SignConstraint {
    val terms = atom.polynomial.terms
    val variableList = atom.polynomial.variables
    val variables = IntArray(variableList.size) {
        arithmetic.step()
        variableList[it]
    }
    val termSigns = IntArray(terms.size)
    val termOffsets = IntArray(terms.size + 1)
    var totalFactors = 0
    for (t in terms.indices) {
        arithmetic.step()
        termSigns[t] = if (terms[t].coefficient.signum() > 0) POSITIVE_SIGN else NEGATIVE_SIGN
        totalFactors += terms[t].monomial.variableCount
        termOffsets[t + 1] = totalFactors
    }
    val factorVars = IntArray(totalFactors)
    val factorEven = BooleanArray(totalFactors)
    var write = 0
    for (t in terms.indices) {
        val monomial = terms[t].monomial
        for (f in 0 until monomial.variableCount) {
            arithmetic.step()
            factorVars[write] = monomial.variableAt(f)
            factorEven[write] = (monomial.degreeAt(f) and 1) == 0
            write++
        }
    }
    return SignConstraint(variables, termSigns, termOffsets, factorVars, factorEven, relationSigns(atom.relation))
}

private fun possibleSigns(
    constraint: SignConstraint,
    domains: IntArray,
    arithmetic: PolynomialArithmetic,
    fixedVariable: Int = -1,
    fixedSign: Int = 0,
): Int {
    var sum = ZERO_SIGN
    val termSigns = constraint.termSigns
    val termOffsets = constraint.termOffsets
    val factorVars = constraint.factorVars
    val factorEven = constraint.factorEven
    for (t in termSigns.indices) {
        arithmetic.step()
        var product = termSigns[t]
        for (f in termOffsets[t] until termOffsets[t + 1]) {
            arithmetic.step()
            val variable = factorVars[f]
            var factor = if (variable == fixedVariable) fixedSign else domains[variable]
            if (factorEven[f]) factor = evenPowerSigns(factor)
            product = multiplySigns(product, factor)
            if (product == ZERO_SIGN) break
        }
        sum = addSigns(sum, product)
        if (sum == ALL_SIGNS) return ALL_SIGNS
    }
    return sum
}

private fun possibleSigns(
    terms: List<PolynomialTerm>,
    domains: IntArray,
    arithmetic: PolynomialArithmetic,
): Int {
    var sum = ZERO_SIGN
    for (term in terms) {
        arithmetic.step()
        var product = if (term.coefficient.signum() > 0) POSITIVE_SIGN else NEGATIVE_SIGN
        val monomial = term.monomial
        for (f in 0 until monomial.variableCount) {
            arithmetic.step()
            var factor = domains[monomial.variableAt(f)]
            if (monomial.degreeAt(f) and 1 == 0) factor = evenPowerSigns(factor)
            product = multiplySigns(product, factor)
            if (product == ZERO_SIGN) break
        }
        sum = addSigns(sum, product)
        if (sum == ALL_SIGNS) return ALL_SIGNS
    }
    return sum
}

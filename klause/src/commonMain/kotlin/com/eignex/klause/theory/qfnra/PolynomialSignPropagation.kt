package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.theory.qfnra.PolynomialSigns.ALL_SIGNS
import com.eignex.klause.theory.qfnra.PolynomialSigns.NEGATIVE_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.NONZERO_SIGNS
import com.eignex.klause.theory.qfnra.PolynomialSigns.POSITIVE_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.ZERO_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.addSigns
import com.eignex.klause.theory.qfnra.PolynomialSigns.multiplySigns
import com.eignex.klause.theory.qfnra.PolynomialSigns.relationSigns
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList

internal fun preparePolynomialSignRefutation(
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

internal class PolynomialSignPropagation(realCount: Int, private val arithmetic: PolynomialArithmetic) {
    private val domains = IntArray(realCount) {
        arithmetic.step()
        ALL_SIGNS
    }
    private val adjacent = Array(realCount) {
        arithmetic.step()
        IntArrayList()
    }
    private val constraints = ArrayList<SignConstraint>()
    private val domainTrailVars = IntArrayList()
    private val domainTrailPrev = IntArrayList()
    private val pending = IntArrayDeque()
    private var checking = false
    private var refuted = false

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
            domains[domainTrailVars[last]] = domainTrailPrev[last]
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
        checking = false
        refuted = false
    }

    fun domains(): PolynomialSignDomains {
        check(!checking && !refuted)
        return PolynomialSignDomains(domains)
    }

    fun prepare(atoms: List<PolynomialAtom>): Iterator<Boolean?> = sequence {
        check(!checking && !refuted)
        checking = true
        for (atom in atoms) {
            arithmetic.step()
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
            pending.addLast(index)
            yield(null)
        }
        while (pending.isNotEmpty()) {
            arithmetic.step()
            val constraint = constraints[pending.removeFirst()]
            constraint.queued = false
            if (propagateConstraint(constraint)) {
                arithmetic.step()
                refuted = true
                yield(true)
                return@sequence
            }
            yield(null)
        }
        arithmetic.step()
        checking = false
        yield(false)
    }.iterator()

    private fun propagateConstraint(constraint: SignConstraint): Boolean {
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

    class Checkpoint(val constraintCount: Int, val domainTrailSize: Int)

    companion object {
        val EMPTY_CHECKPOINT = Checkpoint(0, 0)
    }
}

internal class PolynomialSignDomains(private val domains: IntArray) {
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
            if (factorEven[f]) {
                factor = (factor and ZERO_SIGN) or
                    if (factor and NONZERO_SIGNS == 0) 0 else POSITIVE_SIGN
            }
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
            if (monomial.degreeAt(f) and 1 == 0) {
                factor = (factor and ZERO_SIGN) or
                    if (factor and NONZERO_SIGNS == 0) 0 else POSITIVE_SIGN
            }
            product = multiplySigns(product, factor)
            if (product == ZERO_SIGN) break
        }
        sum = addSigns(sum, product)
        if (sum == ALL_SIGNS) return ALL_SIGNS
    }
    return sum
}

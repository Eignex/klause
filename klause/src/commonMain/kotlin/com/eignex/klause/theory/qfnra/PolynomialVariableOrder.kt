package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Brown's CAD variable ordering for active coordinates: fixed coordinates come first (levels 0..), followed by
// descending maximum degree, descending sum of per-polynomial degrees, descending term occurrences, and ascending
// variable id, so lowest-degree variables sit at the top and are projected first on conflict.
internal fun singleCellVariableOrder(
    polynomials: List<Polynomial>,
    activeVarFlag: BooleanArray,
    activeCount: Int,
    realCount: Int,
    fixed: Map<Int, BigFraction>,
    arithmetic: PolynomialArithmetic,
): IntArray {
    require(realCount >= 0)
    val maxDeg = IntArray(realCount)
    val totalDeg = LongArray(realCount)
    val occurrences = LongArray(realCount)
    val localDeg = IntArray(realCount)
    val touched = IntArrayList()
    for (polynomial in polynomials) {
        arithmetic.step()
        touched.truncateTo(0)
        for (term in polynomial.terms) {
            for (i in 0 until term.monomial.variableCount) {
                arithmetic.step()
                val v = term.monomial.variableAt(i)
                val d = term.monomial.degreeAt(i)
                if (localDeg[v] == 0) touched.add(v)
                if (d > localDeg[v]) localDeg[v] = d
                if (occurrences[v] < Long.MAX_VALUE) occurrences[v]++
            }
        }
        for (i in 0 until touched.size) {
            arithmetic.step()
            val v = touched[i]
            val d = localDeg[v]
            localDeg[v] = 0
            if (d > maxDeg[v]) maxDeg[v] = d
            totalDeg[v] += minOf(d.toLong(), Long.MAX_VALUE - totalDeg[v])
        }
    }
    val boxed = ArrayList<Int>(activeCount)
    for (v in 0 until realCount) {
        arithmetic.step()
        if (activeVarFlag[v]) boxed.add(v)
    }
    boxed.sortWith { left, right ->
        arithmetic.step()
        val leftFixed = if (left in fixed) 0 else 1
        val rightFixed = if (right in fixed) 0 else 1
        if (leftFixed != rightFixed) return@sortWith leftFixed.compareTo(rightFixed)
        val peak = maxDeg[right].compareTo(maxDeg[left])
        if (peak != 0) return@sortWith peak
        val sum = totalDeg[right].compareTo(totalDeg[left])
        if (sum != 0) return@sortWith sum
        val occ = occurrences[right].compareTo(occurrences[left])
        if (occ != 0) return@sortWith occ
        left.compareTo(right)
    }
    return IntArray(activeCount) { boxed[it] }
}

package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact

// The term the SMT-LIB and XCSP3 parsers fold expressions into before lowering a relation.
@InternalKlauseApi
data class LinComb(val coeffs: Map<Int, Long>, val constant: Long) {
    fun plus(other: LinComb): LinComb {
        val m = HashMap(coeffs)
        for ((v, c) in other.coeffs) m[v] = addExact(m[v] ?: 0L, c)
        return LinComb(m, addExact(constant, other.constant))
    }

    fun scaled(k: Long): LinComb = LinComb(coeffs.mapValues { mulExact(it.value, k) }, mulExact(constant, k))

    fun asSimpleVar(): Int? =
        if (constant == 0L && coeffs.size == 1 && coeffs.values.first() == 1L) coeffs.keys.first() else null
}

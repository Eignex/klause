package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

// Operations are counted rather than timed, so a budget depends only on the model and the pivot path and behaves
// the same on a loaded machine. Each kernel charges the entries it touches (nnz for a solve through the
// factorization, m per eta application or dense pass), a reproducible proxy proportional to real cost.
@InternalKlauseApi
class LpWork {
    var ops: Long = 0L
        private set

    fun add(n: Int) {
        add(n.toLong())
    }

    fun add(n: Long) {
        require(n >= 0)
        ops = if (n > Long.MAX_VALUE - ops) Long.MAX_VALUE else ops + n
    }

    fun reset() {
        ops = 0L
    }
}

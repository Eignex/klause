package com.eignex.klause.bench.catalog

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import kotlin.random.Random

internal object SatGenerators {
    fun php(n: Int): Problem = lowerCnf(phpCnf(n))
    fun random3Sat(n: Int, ratio: Double = 4.26, seed: Long = 1L): Problem = lowerCnf(random3SatCnf(n, ratio, seed))

    private fun lowerCnf(text: String): Problem =
        (Dimacs.parse(text).prepare(KlauseConfig.current.problemSettings()) as DeferredSourceOutcome.Ready)
            .attachment.originalSource as Problem

    // Variable `p*n+h+1` means pigeon p sits in hole h.
    private fun phpCnf(n: Int): String {
        val pigeons = n + 1
        fun v(p: Int, h: Int) = p * n + h + 1
        val clauses = StringBuilder()
        var count = 0
        for (p in 0 until pigeons) { // each pigeon in ≥1 hole
            for (h in 0 until n) clauses.append(v(p, h)).append(' ')
            clauses.append("0\n")
            count++
        }
        for (h in 0 until n) { // ≤1 pigeon per hole
            for (p in 0 until pigeons) {
                for (q in p + 1 until pigeons) {
                    clauses.append(-v(p, h)).append(' ').append(-v(q, h)).append(" 0\n")
                    count++
                }
            }
        }
        return "p cnf ${pigeons * n} $count\n$clauses"
    }

    private fun random3SatCnf(n: Int, ratio: Double, seed: Long): String {
        val rng = Random(seed + n)
        val m = (ratio * n).toInt()
        val clauses = StringBuilder()
        repeat(m) {
            val vars = HashSet<Int>(3)
            while (vars.size < 3) vars.add(rng.nextInt(n) + 1)
            for (x in vars) clauses.append(if (rng.nextBoolean()) x else -x).append(' ')
            clauses.append("0\n")
        }
        return "p cnf $n $m\n$clauses"
    }
}

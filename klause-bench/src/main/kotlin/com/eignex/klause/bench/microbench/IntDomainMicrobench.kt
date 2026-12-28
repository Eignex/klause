package com.eignex.klause.bench.microbench

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.values
import kotlin.random.Random
import kotlin.time.measureTime

/** Host-sensitive timing probes for the wide [IntDomain] representations. */
object IntDomainMicrobench {

    /** Runs every probe. */
    @JvmStatic
    fun main(args: Array<String>) {
        membershipIsSpanIndependent()
        repCrossoverPicksTheCompactOne()
        pathologicalShapes()
    }

    private fun carveDownTo(span: Int, survivors: IntArray): IntDomain {
        val toExclude = LongArray(span - survivors.size)
        var excluded = 0
        var next = 0
        for (survivor in survivors) {
            for (value in next until survivor) toExclude[excluded++] = value.toLong()
            next = survivor + 1
        }
        for (value in next until span) toExclude[excluded++] = value.toLong()
        return IntDomain(
            0,
            (span - 1).toLong(),
        ).excludeValues(toExclude) ?: error("excluding every value from a non-empty domain")
    }

    private fun probe(label: String, domain: IntDomain, span: Int, rng: Random): String {
        val probes = IntArray(1_000_000) { rng.nextInt(span) }
        var hits = 0
        val elapsed = measureTime { for (probe in probes) if (probe.toLong() in domain) hits++ }
        return "$label rep=${domain::class.simpleName} size=${domain.values.size} 1M contains=$elapsed hits=$hits"
    }

    private fun membershipIsSpanIndependent() {
        val rng = Random(1)
        val survivorCount = 2_000
        println("=== contains() vs declared span (survivors fixed at $survivorCount) ===")
        for (spanShift in intArrayOf(16, 18, 20, 22, 24)) {
            val span = 1 shl spanShift
            val survivors = IntArray(survivorCount) { rng.nextInt(span) }.distinct().sorted().toIntArray()
            val domain = carveDownTo(span, survivors)
            println(probe("span=2^$spanShift ($span)", domain, span, rng))
        }
    }

    private fun repCrossoverPicksTheCompactOne() {
        val rng = Random(2)
        val span = 4_000_000
        println("=== run-vs-survivor crossover (2R <= S => runs) ===")
        for (averageRun in intArrayOf(1, 2, 3, 8, 64)) {
            val survivors = IntBuilder()
            var value = 0
            while (value < span && survivors.size < 200_000) {
                val runLength = 1 + rng.nextInt(2 * averageRun)
                repeat(runLength) {
                    if (value < span) survivors.add(value)
                    value++
                }
                value += 1 + rng.nextInt(2 * averageRun)
            }
            val domain = carveDownTo(span, survivors.toArray())
            println(probe("avgRun~$averageRun", domain, span, rng))
        }
    }

    private fun pathologicalShapes() {
        val rng = Random(3)
        val span = 20_000_000
        println("=== pathological shapes at span=$span ===")

        val sparse = IntArray(5_000) { rng.nextInt(span) }.distinct().sorted().toIntArray()
        val sparseDomain = carveDownTo(span, sparse)
        val exclusions = LongArray(1_000) { rng.nextInt(span).toLong() }.also { it.sort() }
        val excludeElapsed = measureTime { repeat(1_000) { sparseDomain.excludeValues(exclusions) } }
        println(
            "wide-sparse rep=${sparseDomain::class.simpleName} size=${sparseDomain.values.size} " +
                "1000xexcludeValues=$excludeElapsed",
        )

        val holes = LongArray(50) { rng.nextInt(span).toLong() }.also { it.sort() }
        val wideDomain = IntDomain(0, (span - 1).toLong())
            .excludeValues(holes) ?: error("excluding sparse holes from a wide domain")
        println(probe("few-holes-wide", wideDomain, span, rng))

        val combSpan = 2_000_000
        val combDomain = IntDomain(0, (combSpan - 1).toLong())
            .excludeValues(LongArray(combSpan / 2) { (it * 2 + 1).toLong() })
            ?: error("excluding alternate values from a wide domain")
        println(probe("comb", combDomain, combSpan, rng))
    }

    private class IntBuilder(initialCapacity: Int = 16) {
        private var values = IntArray(initialCapacity)
        var size = 0
            private set

        fun add(value: Int) {
            if (size == values.size) values = values.copyOf(values.size * 2)
            values[size++] = value
        }

        fun toArray(): IntArray = values.copyOf(size)
    }
}

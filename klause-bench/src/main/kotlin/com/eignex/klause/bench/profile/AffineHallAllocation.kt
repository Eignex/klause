@file:Suppress("INVISIBLE_REFERENCE", "INVISIBLE_MEMBER")

package com.eignex.klause.bench.profile

import com.eignex.klause.factor.global.Distinct
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.isLazyReason
import com.eignex.klause.propagation.reasonOf
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchMetric
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResources
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchSuite
import com.eignex.lab.bench.MetricDirection
import com.eignex.util.numbers.BigFraction
import com.sun.management.ThreadMXBean
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.lang.management.ManagementFactory
import java.security.MessageDigest
import java.util.HexFormat
import kotlin.random.Random

fun main(args: Array<String>) = BenchCli.execute(AffineHallAllocation, args)

private object AffineHallAllocation : BenchSuite {
    override fun describe() = BenchDescriptor("affine-hall-allocation", "Allocation in a finite affine Hall deletion pass")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val widths = request.parameters["widths"]?.split(',')?.map(String::toInt) ?: listOf(24, 48)
        val seeds = request.parameters["seeds"]?.split(',')?.map(String::toInt) ?: listOf(1, 7)
        require(widths.all { it in 2..128 })
        return widths.flatMap { width ->
            seeds.map { seed ->
                val problem = "interior-hall-$width"
                val id = "$problem/seed-$seed"
                BenchCase(
                    id,
                    parameters = mapOf("width" to "$width", "seed" to "$seed"),
                    resources = BenchResources(1, 1024, 90),
                    attributes = mapOf("suite" to "affine-hall-allocation", "problem" to problem,
                        "pairKey" to id, "comparisonKey" to id, "seed" to "$seed"),
                )
            }
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val width = case.parameters.getValue("width").toInt()
        val seed = case.parameters.getValue("seed").toInt()
        val fixture = HallFixture(width, seed)
        val meter = ManagementFactory.getThreadMXBean() as ThreadMXBean
        check(meter.isThreadAllocatedMemorySupported)
        meter.isThreadAllocatedMemoryEnabled = true
        repeat(48) { fixture.propagate(fixture.state(0, false)) }
        val root = LongArray(21) {
            val state = fixture.state(0, false)
            val before = meter.currentThreadAllocatedBytes
            fixture.propagate(state)
            val allocated = meter.currentThreadAllocatedBytes - before
            fixture.verify(state, 0, false)
            allocated
        }
        for ((level, trail) in listOf(0 to true, 1 to false, 1 to true)) {
            val state = fixture.state(level, trail)
            fixture.propagate(state)
            fixture.verify(state, level, trail)
        }
        val details = buildJsonObject {
            put("width", width)
            put("seed", seed)
            put("sourceSha256", fixture.digest)
            put("deletions", width * width)
            put("rootAllocatedBytes", JsonArray(root.map(::JsonPrimitive)))
            put("rootTrailedDomainsAndNullReasonsVerified", true)
            put("rootUntrailedDomainsAndNullReasonsVerified", true)
            put("eagerSharedComponentReasonVerified", true)
            put("lazySharedComponentReasonVerified", true)
        }
        val metric = BenchMetric("rootAllocatedBytes", root.sorted()[root.size / 2].toDouble(),
            "bytes/pass", MetricDirection.LOWER)
        return BenchResult(case.id, metrics = listOf(metric), artifacts = context.artifacts(), details = details)
    }
}

private class HallFixture(private val width: Int, seed: Int) {
    private val random = Random(seed)
    private val offsets = LongArray(2 * width) { random.nextLong(-40, 41) }
    private val lastValue = 2L * width - 1
    private val operands = offsets.mapIndexed { v, offset ->
        Distinct.Operand(intArrayOf(Term.ofIntVar(v)), listOf(BigFraction.ONE), BigFraction.ofLong(offset))
    }
    private val model = Problem.of(0, offsets.size, Array(offsets.size) { v ->
        IntDomain(-1L - offsets[v], lastValue - offsets[v])
    }, listOf(Distinct(operands)))

    val digest: String = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(
        "affine-hall-interior/v1\n$width\n${offsets.joinToString(",")}\n".encodeToByteArray(),
    ))

    fun state(level: Int, trail: Boolean): PropagationState {
        val state = PropagationState(model, Assumptions.None)
        state.undoLogging = trail
        state.currentLevel = level
        repeat(width) { v ->
            check(state.tightenIntMin(v, -offsets[v]))
            check(state.tightenIntMax(v, width - 1L - offsets[v]))
        }
        state.currentFactor = 0
        return state
    }

    fun propagate(state: PropagationState) {
        val factor = state.factorAt(0)
        check(factor.javaClass.simpleName == "AffineDistinctPropagator")
        check(factor.propagate(state, 0))
    }

    fun verify(state: PropagationState, level: Int, trail: Boolean) {
        var componentReason: IntArray? = null
        for (v in offsets.indices) {
            val live = state.intDomains[v]
            for (transformed in -1L..lastValue) {
                val source = transformed - offsets[v]
                val occupied = transformed >= 0 && transformed < width
                check((source in live) == (occupied == (v < width)))
                if (v < width || !occupied) continue
                val reason = state.holeReasonFor(v, source)
                if (level == 0) {
                    check(reason == null)
                } else {
                    if (componentReason == null) componentReason = checkNotNull(reason)
                    check(reason === componentReason)
                }
            }
        }
        if (level == 0) return
        check(isLazyReason(componentReason) == trail)
        val support = checkNotNull(state.reasonOf(componentReason))
        val expected = (0 until width).flatMap { v ->
            listOf(Triple(v, AtomKind.GE, -offsets[v]), Triple(v, AtomKind.LE, width - 1L - offsets[v]))
        }.toSet()
        val cited = support.map { lit ->
            check(!Lit.isPositive(lit))
            val atom = Lit.variable(lit)
            Triple(state.atoms.intVar[atom], state.atoms.kind[atom], state.atoms.threshold[atom])
        }
        check(cited.size == expected.size && cited.toSet() == expected)
    }
}

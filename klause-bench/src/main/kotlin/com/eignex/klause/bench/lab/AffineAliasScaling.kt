package com.eignex.klause.bench.lab

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.AffinePivotOrder
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.Presolve
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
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
import com.sun.management.ThreadMXBean
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.lang.management.ManagementFactory
import kotlin.random.Random

fun main(args: Array<String>) = BenchCli.execute(AffineAliasSuite, args)

private object AffineAliasSuite : BenchSuite {
    private val sizes = listOf(512, 2048, 8192)
    private val shapes = sizes.map { Triple("disjoint", it, it) } +
        sizes.drop(1).map { Triple("disjoint", 512, it) } +
        sizes.map { Triple("shared", it, it) }

    @Volatile
    private var consumed: PassDelta? = null

    override fun describe() = BenchDescriptor("affine-alias", "Affine alias substitution with low-degree pivots")

    override fun plan(request: BenchRequest): List<BenchCase> = shapes.flatMap { (layout, aliases, width) ->
        listOf(1, 3, 7).map { seed ->
            val problem = "$layout-a$aliases-w$width"
            val id = "$problem/seed-$seed"
            BenchCase(
                id,
                parameters = mapOf("layout" to layout, "aliases" to "$aliases", "width" to "$width", "seed" to "$seed"),
                resources = BenchResources(1, 1536, 120),
                attributes = mapOf(
                    "suite" to "affine-alias",
                    "problem" to problem,
                    "comparisonKey" to id,
                    "pairKey" to id,
                    "recordSchema" to "affine-alias-v2",
                    "seed" to "$seed",
                ),
            )
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val layout = case.parameters.getValue("layout")
        val aliases = case.parameters.getValue("aliases").toInt()
        val width = case.parameters.getValue("width").toInt()
        val seed = case.parameters.getValue("seed").toInt()
        val random = Random(seed)
        val rhs = IntArray(aliases) { random.nextInt(1, 7) }
        val boolFor = (0 until aliases).shuffled(random)
        val targetFor = IntArray(aliases) { if (layout == "shared") width else width + it }
        val factors = ArrayList<Factor>(aliases * 2)
        repeat(aliases) { k -> factors.add(Linear(intArrayOf(1, -1), intArrayOf(k, targetFor[k]), LinearOp.EQ, 0)) }
        repeat(aliases) { k ->
            factors.add(ReifiedLinear(boolFor[k], intArrayOf(1), intArrayOf(k), LinearOp.LE, rhs[k]))
        }
        val model = Problem.of(width, width * 2, Array(width * 2) { IntDomain(0, 8) }, factors).bake()
        val protected = targetFor.toSet()
        fun pass() = Presolve.eliminateAffineSingletons(
            model,
            objectiveIntVars = protected,
            pivotOrder = AffinePivotOrder.STABLE_ID,
        )

        val meter = ManagementFactory.getThreadMXBean() as ThreadMXBean
        check(meter.isThreadCpuTimeSupported && meter.isThreadAllocatedMemorySupported)
        meter.isThreadCpuTimeEnabled = true
        meter.isThreadAllocatedMemoryEnabled = true
        val thread = Thread.currentThread().threadId()
        val invocations = (8192 / aliases).coerceAtLeast(2)
        val warmupEnd = System.nanoTime() + 1_000_000_000L
        do {
            consumed = pass()
        } while (System.nanoTime() < warmupEnd)
        val wall = LongArray(7)
        val cpu = LongArray(wall.size)
        val bytes = LongArray(wall.size)
        for (sample in wall.indices) {
            val bytesStart = meter.getThreadAllocatedBytes(thread)
            val cpuStart = meter.currentThreadCpuTime
            val wallStart = System.nanoTime()
            repeat(invocations) { consumed = pass() }
            wall[sample] = System.nanoTime() - wallStart
            cpu[sample] = meter.currentThreadCpuTime - cpuStart
            bytes[sample] = meter.getThreadAllocatedBytes(thread) - bytesStart
        }
        verify(checkNotNull(consumed), width, rhs, boolFor, targetFor, random)

        fun perPass(values: LongArray) = values.sorted()[values.size / 2].toDouble() / invocations
        val metrics = listOf(
            BenchMetric("presolveWallNs", perPass(wall), "ns/pass", MetricDirection.LOWER),
            BenchMetric("presolveCpuNs", perPass(cpu), "ns/pass", MetricDirection.LOWER),
            BenchMetric("presolveBytes", perPass(bytes), "bytes/pass", MetricDirection.LOWER),
        )
        val details = buildJsonObject {
            put("layout", layout)
            put("aliases", aliases)
            put("booleanColumns", width)
            put("integerColumns", width * 2)
            put("pivotDegree", 2)
            put("seed", seed)
            put("invocationsPerSample", invocations)
            put("rewritesAndWitnessVerified", true)
            put("wallNs", JsonArray(wall.map(::JsonPrimitive)))
            put("cpuNs", JsonArray(cpu.map(::JsonPrimitive)))
            put("allocatedBytes", JsonArray(bytes.map(::JsonPrimitive)))
        }
        return BenchResult(case.id, metrics = metrics, artifacts = context.artifacts(), details = details)
    }

    private fun verify(
        delta: PassDelta,
        width: Int,
        rhs: IntArray,
        boolFor: List<Int>,
        targetFor: IntArray,
        random: Random,
    ) {
        val aliases = rhs.size
        check(delta.droppedIndices.contentEquals(IntArray(aliases * 2) { it }))
        check(delta.addedFactors.size == aliases && !delta.infeasible)
        val byBool = delta.addedFactors.map { it as ReifiedLinear }.associateBy { it.auxBoolVar }
        val ints = LongArray(width * 2) { random.nextLong(0, 9) }
        val bools = BooleanArray(width) { random.nextBoolean() }
        repeat(aliases) { k ->
            val actual = byBool.getValue(boolFor[k])
            val expected = ReifiedLinear(boolFor[k], intArrayOf(1), intArrayOf(targetFor[k]), LinearOp.LE, rhs[k])
            check(actual.structuralKey() == expected.structuralKey())
            bools[boolFor[k]] = ints[targetFor[k]] <= rhs[k]
        }
        val lifted = checkNotNull(delta.reconstruct)(Sample(bools, ints))
        check(lifted.bools.contentEquals(bools))
        repeat(aliases) { k ->
            check(lifted.ints[k] == ints[targetFor[k]] && lifted.ints[targetFor[k]] == ints[targetFor[k]])
            check(lifted.bools[boolFor[k]] == (lifted.ints[k] <= rhs[k]))
        }
    }
}

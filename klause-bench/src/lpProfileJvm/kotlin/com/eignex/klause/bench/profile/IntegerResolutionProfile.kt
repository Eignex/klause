package com.eignex.klause.bench.profile

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.ArithmeticLearningBudget
import com.eignex.klause.propagation.ArithmeticLearningDeclined
import com.eignex.klause.propagation.ArithmeticLearningLimits
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.IntegerConflictRow
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.reduced
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.parseBigInt
import com.sun.management.ThreadMXBean
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.int
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long
import kotlinx.serialization.json.put
import java.lang.management.ManagementFactory
import java.nio.file.Files
import java.nio.file.Path
import java.security.MessageDigest
import java.util.Base64
import java.util.HexFormat

/** Compare exact integer row combination and reduction on frozen operands. */
object IntegerResolutionProfile {
    @Volatile private var consumed = 0

    /** Replays each frontier without loading or solving the containing source. */
    @JvmStatic
    fun main(args: Array<String>) {
        require(args.size == 3 && args[0].length <= 96 * 1024)
        val bytes = Base64.getUrlDecoder().decode(args[0])
        val digest = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes))
        check(digest == args[1])
        val cycles = args[2].toInt().also { require(it in 1..16_384) }
        val frontiers = Json.parseToJsonElement(bytes.decodeToString()).jsonArray
        require(frontiers.size in 1..16)
        val bean = ManagementFactory.getThreadMXBean() as ThreadMXBean
        check(bean.isThreadAllocatedMemorySupported && bean.isCurrentThreadCpuTimeSupported)
        bean.isThreadAllocatedMemoryEnabled = true
        bean.isThreadCpuTimeEnabled = true
        val results = frontiers.mapIndexed { index, input -> Fixture(input.jsonObject).measure(index, cycles, bean) }
        val result = buildJsonObject {
            put("fixtureSha256", digest)
            put("runtime", System.getProperty("java.runtime.version"))
            put("frontiers", JsonArray(results))
        }
        Files.writeString(Path.of(requireNotNull(System.getenv("OUT")), "resolution.json"), "$result\n")
        println(result)
    }

    private class Fixture(input: JsonObject) {
        private val left = row(input.getValue("lhs").jsonObject)
        private val right = row(input.getValue("rhs").jsonObject)
        private val combined = row(input.getValue("combined").jsonObject)
        private val expected = row(input.getValue("reduced").jsonObject)
        private val pivot = input.getValue("pivot").jsonPrimitive.int
        private val domains = input.getValue("declaredBounds").jsonArray.associate {
            val interval = it.jsonArray
            interval[0].jsonPrimitive.int to IntDomain(interval[1].jsonPrimitive.long, interval[2].jsonPrimitive.long)
        }
        private val state = PropagationState(Problem(0, domains.keys.max() + 1,
            Array(domains.keys.max() + 1) { domains[it] ?: IntDomain(0, 0) }, emptyArray()), Assumptions.None)

        private fun run(compact: Boolean, limits: ArithmeticLearningLimits, verify: Boolean = false): Int {
            val budget = ArithmeticLearningBudget(state, limits)
            val resolved = checkNotNull(left.resolve(right, pivot, budget, compact))
            val reduced = resolved.reduced(state, budget = budget) ?: resolved
            if (verify) {
                verifyRow(resolved, combined)
                verifyRow(reduced, expected)
            }
            return 31 * reduced.directionHash + reduced.bound.hashCode()
        }

        private fun minimumBytes(compact: Boolean): Long {
            var low = 0L
            var high = ArithmeticLearningLimits().allocationBytes
            while (low < high) {
                val mid = low + (high - low) / 2
                try {
                    run(compact, ArithmeticLearningLimits(allocationBytes = mid), verify = true)
                    high = mid
                } catch (declined: ArithmeticLearningDeclined) {
                    check(declined.reason == "allocation")
                    low = mid + 1
                }
            }
            return low
        }

        private fun observePoll(compact: Boolean, stopAt: Int): Pair<Int, Long> {
            val start = state.work
            var polls = 0
            state.finiteWork.cancellation = ExecutionControl { ++polls >= stopAt }
            return try {
                run(compact, ArithmeticLearningLimits(), verify = true)
                polls to -(state.work - start)
            } catch (_: FinitePropagationInterrupted) {
                polls to (state.work - start)
            } finally {
                state.finiteWork.cancellation = ExecutionControl.Never
            }
        }

        fun measure(index: Int, cycles: Int, bean: ThreadMXBean): JsonObject {
            val limits = ArithmeticLearningLimits()
            val start = state.work
            check(run(false, limits, verify = true) == run(true, limits, verify = true))
            val baseWork = (state.work - start) / 2
            check(run(true, limits.copy(work = baseWork), verify = true) ==
                run(false, limits.copy(work = baseWork), verify = true))
            val modeledBytes = minimumBytes(false)
            check(modeledBytes == minimumBytes(true))
            val polls = observePoll(false, Int.MAX_VALUE).first
            for (stopAt in 1..polls + 1) check(observePoll(false, stopAt) == observePoll(true, stopAt))
            repeat(4) {
                sample(false, cycles, bean, limits)
                sample(true, cycles, bean, limits)
            }
            return buildJsonObject {
                put("frontier", index)
                put("cycles", cycles)
                put("workPerReduction", baseWork)
                put("modeledBytesPerReduction", modeledBytes)
                put("stopPolls", polls)
                put("pairs", JsonArray(List(7) { repeat ->
                    val order = if (repeat % 2 == 0) listOf(false, true) else listOf(true, false)
                    JsonArray(order.map { sample(it, cycles, bean, limits) })
                }))
            }
        }

        private fun sample(
            compact: Boolean, cycles: Int, bean: ThreadMXBean, limits: ArithmeticLearningLimits,
        ): JsonObject {
            val thread = Thread.currentThread().threadId()
            val bytesBefore = bean.getThreadAllocatedBytes(thread)
            val cpuBefore = bean.currentThreadCpuTime
            val wallBefore = System.nanoTime()
            var checksum = 0
            repeat(cycles) { checksum = 31 * checksum + run(compact, limits) }
            val wall = System.nanoTime() - wallBefore
            val cpu = bean.currentThreadCpuTime - cpuBefore
            val bytes = bean.getThreadAllocatedBytes(thread) - bytesBefore
            consumed = checksum
            return buildJsonObject {
                put("compact", compact)
                put("wallNs", wall)
                put("cpuNs", cpu)
                put("threadBytes", bytes)
                put("checksum", checksum)
            }
        }
    }

    private fun row(input: JsonObject): IntegerConflictRow {
        val terms = input.getValue("terms").jsonArray
        return checkNotNull(IntegerConflictRow.source(
            IntArray(terms.size) { terms[it].jsonArray[0].jsonPrimitive.int },
            Array(terms.size) { parseBigInt(terms[it].jsonArray[1].jsonPrimitive.content) },
            parseBigInt(input.getValue("bound").jsonPrimitive.content),
            useLo = true,
            guard = input.getValue("guard").jsonPrimitive.int,
        ))
    }

    private fun verifyRow(actual: IntegerConflictRow, expected: IntegerConflictRow) {
        check(actual.variables.contentEquals(expected.variables))
        check(actual.coefficients.contentEquals(expected.coefficients))
        check(actual.bound == expected.bound && actual.guard == expected.guard)
    }
}

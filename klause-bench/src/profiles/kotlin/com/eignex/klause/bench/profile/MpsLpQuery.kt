package com.eignex.klause.bench.profile

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.LpCertifierStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.sun.management.ThreadMXBean
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put
import java.io.File
import java.lang.management.ManagementFactory
import kotlin.time.Duration.Companion.seconds

internal object MpsLpQuery {
    private val defaultModes = listOf(
        "full-cold", "full-retained", "prepared-cold", "prepared-retained", "prepared-session",
        "feedback-cold", "feedback-session",
        "query-session", "checkpoint-session",
    )

    fun measure(
        problem: Problem,
        objective: LinearObjective,
        out: File,
        modes: List<String> = defaultModes,
        containingStop: () -> ExecutionControl = { ExecutionControl.after(30.seconds) },
        queryStop: () -> ExecutionControl = { ExecutionControl.after(10.seconds) },
    ) {
        val bean = ManagementFactory.getThreadMXBean() as ThreadMXBean
        check(bean.isThreadAllocatedMemorySupported)
        bean.isThreadAllocatedMemoryEnabled = true
        out.resolve("queries.jsonl").bufferedWriter().use { output ->
            for (mode in modes) {
                queryMode(problem, objective, mode, bean, containingStop, queryStop) { report ->
                    output.appendLine(report.toString())
                    output.flush()
                    println(report)
                }
            }
        }
    }

    private fun queryMode(
        problem: Problem,
        objective: LinearObjective,
        mode: String,
        bean: ThreadMXBean,
        containingStop: () -> ExecutionControl,
        queryStop: () -> ExecutionControl,
        emit: (JsonObject) -> Unit,
    ) {
        val plan = LpPlan(bounding = true, boundMaxDepth = 0, probe = false, cuts = false, rootMaxWork = 0L)
        val containing = containingStop()
        var callStop: ExecutionControl = containing
        val token = object : ExecutionControl() {
            override fun isCancelled(): Boolean = callStop()
            override fun deadline() = callStop.deadline()
            override val accounting get() = callStop.accounting
        }
        var owner: Pair<AutoCloseable, Any>? = null
        val sameRoot = mode.endsWith("-session")
        val nodeOnly = mode == "query-session" || mode == "checkpoint-session"
        val rootPolicy = when {
            mode == "checkpoint-session" -> "CHECKPOINTED_WORK"
            mode.startsWith("feedback-") || nodeOnly -> "INTERRUPTED_WORK"
            mode.startsWith("prepared-") -> "SEPARATE_PREPARATION"
            else -> "SHARED_WORK"
        }
        var retainedRoot: PropagationSession? = null
        var rootDomains = emptyList<IntDomain>()
        var rootBooleans = emptyList<Boolean?>()
        val thread = Thread.currentThread().threadId()
        try {
            var repeat = 0
            while (true) {
                callStop = containing or queryStop()
                val startNs = System.nanoTime()
                val startBytes = bean.getThreadAllocatedBytes(thread)
                val reused = owner != null
                val active = owner ?: newOwner(problem, objective, plan, token, rootPolicy).also {
                    owner = it
                }
                val setupNs = System.nanoTime() - startNs
                val setupBytes = bean.getThreadAllocatedBytes(thread) - startBytes
                val before = stats(active.first, active.second)
                val boundNs = System.nanoTime()
                val boundBytes = bean.getThreadAllocatedBytes(thread)
                var lower = if (nodeOnly) Double.NaN else checkedRootBound(active.first, token)
                val boundElapsed = if (nodeOnly) 0L else System.nanoTime() - boundNs
                val boundAllocated = if (nodeOnly) 0L else bean.getThreadAllocatedBytes(thread) - boundBytes
                val afterBound = stats(active.first, active.second)
                val pruneNs = System.nanoTime()
                val pruneBytes = bean.getThreadAllocatedBytes(thread)
                val session = retainedRoot ?: PropagationSession(problem, token).also {
                    if (sameRoot) {
                        retainedRoot = it
                        rootDomains = List(problem.numIntVars, it::intDomain)
                        rootBooleans = List(problem.numBoolVars, it::boolValue)
                    }
                }
                val prune = active.first.javaClass.methods.single {
                    it.name == "pruneNode" && it.parameterCount == 5
                }.invoke(
                    active.first, session, Double.POSITIVE_INFINITY, -1, true, false,
                ) as Boolean
                val pruneElapsed = System.nanoTime() - pruneNs
                val pruneAllocated = bean.getThreadAllocatedBytes(thread) - pruneBytes
                val afterPrune = stats(active.first, active.second)
                if (nodeOnly) {
                    lower = active.first.javaClass.methods.single { it.name.startsWith("getMeasuredRootLowerBound") }
                        .invoke(active.first) as Double? ?: Double.NaN
                }
                val rootUnchanged = !sameRoot || (
                    rootDomains.indices.all { session.intDomain(it) === rootDomains[it] } &&
                        rootBooleans.indices.all { session.boolValue(it) == rootBooleans[it] })
                val floatTermination = (afterPrune["scopedPreparation"] as? JsonObject)
                    ?.get("floatTermination")?.jsonPrimitive?.content
                val completedRoot = nodeOnly && lower.isFinite() && floatTermination == "OPTIMAL_CANDIDATE"
                val stopReason = when {
                    !sameRoot && repeat == 2 -> "three-repeats"
                    sameRoot && !rootUnchanged -> "root-deduction"
                    sameRoot && prune -> "certified-prune"
                    sameRoot && token() -> "cancelled"
                    sameRoot && completedRoot -> "completed-root-with-checked-bound"
                    sameRoot && afterPrune["workAllowanceSpent"].toString() == "true" -> "work-allowance"
                    sameRoot && afterPrune["demoted"].toString() == "true" -> "governor-demotion"
                    else -> null
                }
                val closeNs = System.nanoTime()
                val closeBytes = bean.getThreadAllocatedBytes(thread)
                if ((!mode.endsWith("retained") && !sameRoot) || stopReason != null) {
                    active.first.close()
                    owner = null
                }
                val closeElapsed = System.nanoTime() - closeNs
                val closeAllocated = bean.getThreadAllocatedBytes(thread) - closeBytes
                emit(buildJsonObject {
                    put("scope", "native-prepared-root-queries")
                    put("sourceVerdictClaim", false)
                    put("threadAllocationOnly", true)
                    put("jvmMaxHeapBytes", Runtime.getRuntime().maxMemory())
                    put("mode", mode)
                    put("repeat", repeat)
                    put("ownerReused", reused)
                    put("freshRootSession", !sameRoot || repeat == 0)
                    put("rootUnchanged", rootUnchanged)
                    put("stopReason", stopReason)
                    put("rootQueryPolicy", rootPolicy)
                    put("checkedBoundOrigin", if (nodeOnly) "node-query" else "fresh-root")
                    put("checkedRootBoundExecuted", !nodeOnly)
                    put("plan", plan.toString())
                    put("containingSeconds", 30)
                    put("querySeconds", 10)
                    put("cutoff", "positive-infinity")
                    if (lower.isFinite()) put("checkedNativeLowerBound", lower) else {
                        put("checkedNativeLowerBound", JsonNull)
                    }
                    put("certifiedNodePrune", prune)
                    put("cancelled", token())
                    put("setupNs", setupNs)
                    put("setupThreadBytes", setupBytes)
                    put("checkedRootBoundNs", boundElapsed)
                    put("checkedRootBoundThreadBytes", boundAllocated)
                    put("nodeSessionAndPruneNs", pruneElapsed)
                    put("nodeSessionAndPruneThreadBytes", pruneAllocated)
                    put("closeNs", closeElapsed)
                    put("closeThreadBytes", closeAllocated)
                    put("before", before)
                    put("afterCheckedRootBound", afterBound)
                    put("afterNodePrune", afterPrune)
                })
                if (stopReason != null) break
                repeat++
            }
        } finally {
            owner?.first?.close()
        }
    }

    @Suppress("SpreadOperator") // Java reflection requires varargs at the constructor boundary.
    private fun newOwner(
        problem: Problem,
        objective: LinearObjective,
        plan: LpPlan,
        token: ExecutionControl,
        rootPolicy: String,
    ): Pair<AutoCloseable, Any> {
        val routeType = Class.forName("com.eignex.klause.stats.LpRoute")
        val route = routeType.enumConstants.single { it.toString() == "NODE" }
        val sinkType = Class.forName("com.eignex.klause.stats.SolveStatsSink")
        val sink = sinkType.getConstructor(String::class.java, routeType).newInstance("mps-lp-query", route)
        val type = Class.forName("com.eignex.klause.lp.bounding.LpEngine")
        val constructor = type.constructors.single { it.parameterTypes.last().simpleName == "DefaultConstructorMarker" }
        val count = constructor.parameterCount - 2
        require(count in 5..31)
        val policyType = Class.forName("com.eignex.klause.lp.bounding.LpRootQueryPolicy")
        val policyIndex = constructor.parameterTypes.indexOf(policyType)
        require(policyIndex in 4 until count)
        val values = arrayOfNulls<Any>(constructor.parameterCount)
        values[0] = problem
        values[1] = objective
        values[2] = LpParams(plan, cancellation = token, solveBudgetMillis = 30_000, randomSeed = 3)
        values[3] = sink
        for (index in 4 until count) {
            values[index] = when (constructor.parameterTypes[index]) {
                Boolean::class.javaPrimitiveType -> false
                Int::class.javaPrimitiveType -> 0
                Long::class.javaPrimitiveType -> 0L
                Double::class.javaPrimitiveType -> 0.0
                else -> null
            }
        }
        values[policyIndex] = policyType.enumConstants.single { it.toString() == rootPolicy }
        values[count] = ((1 shl 0) or (1 shl 1) or (1 shl 2) or (1 shl 3) or (1 shl policyIndex)).inv()
        return (constructor.newInstance(*values) as AutoCloseable) to sink
    }

    private fun checkedRootBound(owner: AutoCloseable, token: ExecutionControl): Double {
        val relaxer = owner.javaClass.methods.single { it.name.startsWith("getLpRelaxer") }
            .invoke(owner)
        val type = Class.forName("com.eignex.klause.lp.bounding.LpRootBoundingKt")
        val method = type.methods.single { it.name == "rootLpRelaxationBound" && it.parameterCount == 4 }
        return method.invoke(null, owner, requireNotNull(relaxer), emptyList<Any>(), token) as Double
    }

    private fun stats(owner: AutoCloseable, sink: Any): JsonObject {
        val lp = (sink.javaClass.getMethod("snapshot").invoke(sink) as SolveStats).lp
        return buildJsonObject {
            put("offeredNodeWork", owner.javaClass.methods.single {
                it.name.startsWith("nodeWorkBudget") && it.parameterCount == 0
            }.invoke(owner) as Long)
            put("offeredPreparationWork", owner.javaClass.methods.single {
                it.name.startsWith("nodePreparationWorkBudget") && it.parameterCount == 0
            }.invoke(owner) as Long)
            put("scopedPreparation", scopedPreparation(owner))
            put("nodePasses", lp.nodePasses.sum)
            put("nodeSolves", lp.solves.sum)
            put("nodePruned", lp.pruned.sum)
            put("nodeInfeasible", lp.infeasible.sum)
            put("nodeFixed", lp.fixed.sum)
            put("nodePivots", lp.pivots.sum)
            put("nodeWork", lp.workOps.sum)
            put("nodeOverheadWork", lp.overheadOps.sum)
            put("rootPasses", lp.rootPasses.sum)
            put("rootPivots", lp.rootPivots.sum)
            put("rootWork", lp.rootWorkOps.sum)
            put("warmAttempts", lp.warmStartAttempts.sum)
            put("warmHits", lp.warmStartHits.sum)
            put("refactorizations", lp.refactorizations.sum)
            put("workAllowanceSpent", lp.workAllowanceSpent)
            put("demoted", lp.demoted)
            put("certifiers", buildJsonObject {
                for ((name, value) in listOf(
                    "integer" to lp.integerCertify,
                    "safeBound" to lp.safeObjectiveLowerBound,
                    "farkas" to lp.exactFarkasRay,
                    "rational" to lp.rationalOutcome,
                )) {
                    put(name, certifier(value))
                }
            })
        }
    }

    private fun scopedPreparation(owner: AutoCloseable): JsonElement {
        val propagator = owner.javaClass.methods.single { it.name.startsWith("getPropagator") }.invoke(owner)
        val metrics = propagator.javaClass.getMethod("getMetrics").invoke(propagator) ?: return JsonNull
        return buildJsonObject {
            put("floatTermination", propagator.javaClass.getMethod("getFloatTermination")
                .invoke(propagator)?.toString())
            put("floatPaused", propagator.javaClass.getMethod("getFloatPaused").invoke(propagator) as Boolean)
            for (name in listOf(
                "EditAttempts", "EditDeclines", "PreparationAttempts", "PreparationDeclines", "PreparationWork",
                "CreatedOwners", "ClosedOwners", "RetainedRows", "ActiveRows", "ReservedConstructionWork",
                "ConstructionWork", "AppendBasisWork", "AppendUnknownWork",
            )) {
                val number = metrics.javaClass.getMethod("get$name").invoke(metrics) as Number
                put(name.replaceFirstChar { it.lowercase() }, number.toLong())
            }
        }
    }

    private fun certifier(stats: LpCertifierStats): JsonObject = buildJsonObject {
        put("attempts", stats.attempts.sum)
        put("successes", stats.successes.sum)
        put("declines", stats.declines.sum)
        put("nodeAttempts", stats.node.attempts.sum)
        put("nodeSuccesses", stats.node.successes.sum)
        put("rootAttempts", stats.root.attempts.sum)
        put("rootSuccesses", stats.root.successes.sum)
    }
}

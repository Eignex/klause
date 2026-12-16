package com.eignex.klause.portfolio

import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.localsearch.Invariant
import com.sun.management.HotSpotDiagnosticMXBean
import java.lang.management.ManagementFactory
import java.lang.reflect.Field
import javax.management.ObjectName
import sun.misc.Unsafe

internal actual val sheepCensus = java.lang.Boolean.getBoolean("klause.sheep.heap")
private val censusPhases = mutableSetOf("worker-opening", "worker-opened", "segment-start", "segment-end")
private val markers = HashMap<String, Int>()
private val layout by lazy {
    Unsafe::class.java.getDeclaredField("theUnsafe").apply { isAccessible = true }.get(null) as Unsafe
}
private val alignment by lazy {
    ManagementFactory.getPlatformMXBean(HotSpotDiagnosticMXBean::class.java)
        .getVMOption("ObjectAlignmentInBytes").value.toLong()
}
private val signedFields = HashMap<Class<*>, Field?>()
private val backingFields = HashMap<Class<*>, Array<Field>>()
private val weightsCache by lazy {
    Class.forName("com.eignex.klause.factor.bool.internals.PseudoBooleanTerms")
        .getDeclaredField("cachedWeights").apply { isAccessible = true }
}
private val pbTerms by lazy { PseudoBoolean::class.java.getDeclaredField("terms").apply { isAccessible = true } }
private val reifiedPbTerms by lazy { ReifiedPseudoBoolean::class.java.getDeclaredField("terms").apply { isAccessible = true } }

internal actual fun sheepCachedWeights(factor: Factor): LongArray? = when (factor) {
    is ReifiedPseudoBoolean -> weightsCache.get(reifiedPbTerms.get(factor)) as LongArray?
    is PseudoBoolean -> weightsCache.get(pbTerms.get(factor)) as LongArray?
    else -> null
}

private val mapBacking by lazy {
    Class.forName("com.eignex.util.collections.IntLongMap")
        .getDeclaredField("backing").apply { isAccessible = true }
}

internal actual fun sheepBackingBytes(array: Any?): Long {
    array ?: return 0L
    val type = array.javaClass
    val raw = layout.arrayBaseOffset(type).toLong() +
        layout.arrayIndexScale(type).toLong() * java.lang.reflect.Array.getLength(array)
    return (raw + alignment - 1) and -alignment
}

internal actual fun sheepIntArrayBytes(length: Int): Long {
    val raw = layout.arrayBaseOffset(IntArray::class.java).toLong() + 4L * length
    return (raw + alignment - 1) and -alignment
}

internal actual fun sheepSignedBackingBytes(invariant: Invariant): Long {
    val type = invariant.javaClass
    if (!signedFields.containsKey(type)) {
        signedFields[type] = type.declaredFields.firstOrNull {
            it.name == "signedByVar" && it.type.name == "com.eignex.util.collections.IntLongMap"
        }?.apply { isAccessible = true }
    }
    val map = signedFields[type]?.get(invariant) ?: return -1L
    val backing = mapBacking.get(map)
    val fields = backingFields.getOrPut(backing.javaClass) {
        backing.javaClass.declaredFields.filter {
            it.type.isArray && it.type.componentType.isPrimitive
        }.onEach { it.isAccessible = true }.toTypedArray()
    }
    var bytes = 0L
    for (field in fields) bytes += sheepBackingBytes(field.get(backing))
    return bytes
}

@Synchronized
internal actual fun sheepHeapCheckpoint(phase: String, detail: String) {
    if (!sheepCensus) return
    val n = markers.getOrDefault(phase, 0)
    markers[phase] = n + 1
    if (n >= 15 && phase != "row-widths") return
    val runtime = Runtime.getRuntime()
    val used = runtime.totalMemory() - runtime.freeMemory()
    System.err.println("SHEEP_HEAP $phase $detail uptimeMs=${ManagementFactory.getRuntimeMXBean().uptime} used=$used")
    if (!censusPhases.remove(phase) || phase == "worker-opening") return
    val histogram = ManagementFactory.getPlatformMBeanServer().invoke(
        ObjectName("com.sun.management:type=DiagnosticCommand"),
        "gcClassHistogram",
        arrayOf<Any>(emptyArray<String>()),
        arrayOf("[Ljava.lang.String;"),
    ) as String
    for (line in histogram.lineSequence().withIndex()) {
        if (line.index < 37 || line.value.startsWith("Total")) {
            System.err.println("SHEEP_HIST $phase ${line.value}")
        }
    }
}

@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.projection

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.RelaxationCapability
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.ir.VarRemap
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

@InternalKlauseApi
interface ProjectionRoleKey<D : Any>

@InternalKlauseApi
class FactorCapabilityBuilder {
    var propagation: PropagationCapability = PropagationCapability.UNSUPPORTED
    var propagationCheck: AssignmentCheckCapability = AssignmentCheckCapability.UNSUPPORTED
    var assignmentCheck: AssignmentCheckCapability = AssignmentCheckCapability.UNSUPPORTED
    var scoring: ScoringCapability = ScoringCapability.UNSUPPORTED
    var relaxation: RelaxationCapability = RelaxationCapability.NONE
    var propagationInertReason: String? = null
    var scoringInertReason: String? = null

    fun build(): FactorExecutionCapabilities = FactorExecutionCapabilities(
        propagation = propagation,
        propagationCheck = propagationCheck,
        assignmentCheck = assignmentCheck,
        scoring = scoring,
        relaxation = relaxation,
        inertReason = propagationInertReason ?: scoringInertReason,
    )
}

@InternalKlauseApi
interface RolePreparationState {
    fun inherited(): RolePreparationState

    fun inheritedForIdenticalFactors(): RolePreparationState
}

@InternalKlauseApi
class ProjectionRoleBinding<D : Any>(
    val key: ProjectionRoleKey<D>,
    val provider: Any,
    val isBuiltIn: Boolean,
    val select: (Factor, FactorProjectionProviders) -> D?,
    val contributeCapabilities: ((D?, FactorCapabilityBuilder) -> Unit)? = null,
    val remap: ((D, VarRemap) -> D)? = null,
    val hasRequirements: ((D) -> Boolean)? = null,
    val createPreparationState: (() -> RolePreparationState)? = null,
    val support: Any? = null,
) {
    @Suppress("UNCHECKED_CAST")
    internal fun contribute(descriptor: Any?, builder: FactorCapabilityBuilder) {
        contributeCapabilities?.invoke(descriptor as D?, builder)
    }

    @Suppress("UNCHECKED_CAST")
    internal fun remapValue(descriptor: Any?, mapping: VarRemap): Any? {
        if (descriptor == null || remap == null) return descriptor
        return remap(descriptor as D, mapping)
    }

    @Suppress("UNCHECKED_CAST")
    internal fun hasRequirementsValue(descriptor: Any?): Boolean =
        descriptor != null && hasRequirements?.invoke(descriptor as D) == true
}

@InternalKlauseApi
class ProjectionSlotKey<T>(val name: String)

internal class ProjectionSlotMap {
    private val entries = AtomicReference<Array<SlotEntry>>(emptyArray())

    @Suppress("UNCHECKED_CAST")
    fun <T> getOrCompute(key: ProjectionSlotKey<T>, compute: () -> T): T {
        find(entries.load(), key)?.let { return it.value as T }
        val computed = compute()
        while (true) {
            val current = entries.load()
            find(current, key)?.let { return it.value as T }
            val next = Array(current.size + 1) { index ->
                if (index < current.size) current[index] else SlotEntry(key, computed)
            }
            if (entries.compareAndSet(current, next)) return computed
        }
    }

    private fun find(table: Array<SlotEntry>, key: ProjectionSlotKey<*>): SlotEntry? {
        for (entry in table) if (entry.key === key) return entry
        return null
    }

    private class SlotEntry(val key: ProjectionSlotKey<*>, val value: Any?)
}

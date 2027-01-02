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
class ProjectionRoleKey<D : Any>(val name: String)

@InternalKlauseApi
class ProjectionKeyedRoleKey<K : Any, D : Any>(val name: String)

@InternalKlauseApi
const val CLAUSE_FAST_PATH_TOKEN: String = "clause"

@InternalKlauseApi
class UniformFactorFastPath(
    val token: Any,
    val matches: (Factor) -> Boolean,
)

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
    val select: (Factor) -> D?,
    val contributeCapabilities: ((D?, FactorCapabilityBuilder) -> Unit)? = null,
    val uniformFastPath: UniformFactorFastPath? = null,
    val createPreparationState: (() -> RolePreparationState)? = null,
    val support: Any? = null,
    val selectWithProviders: ((Factor, FactorProjectionProviders) -> D?)? = null,
) {
    internal fun selectValue(factor: Factor, providers: FactorProjectionProviders): Any? =
        selectWithProviders?.invoke(factor, providers) ?: select(factor)

    @Suppress("UNCHECKED_CAST")
    internal fun contribute(descriptor: Any?, builder: FactorCapabilityBuilder) {
        contributeCapabilities?.invoke(descriptor as D?, builder)
    }
}

@InternalKlauseApi
class ProjectionKeyedRoleBinding<K : Any, D : Any>(
    val key: ProjectionKeyedRoleKey<K, D>,
    val provider: Any,
    val keys: Set<K>,
    val isBuiltIn: Boolean,
    val select: (Factor, K) -> D,
    val remap: ((D, VarRemap) -> D)? = null,
    val uniformFastPath: UniformFactorFastPath? = null,
    val hasRequirements: ((D) -> Boolean)? = null,
) {
    @Suppress("UNCHECKED_CAST")
    internal fun selectValue(factor: Factor, subKey: Any): Any = select(factor, subKey as K)

    @Suppress("UNCHECKED_CAST")
    internal fun remapValue(descriptor: Any?, mapping: VarRemap): Any? {
        val mapper = remap ?: return descriptor
        return mapper(descriptor as D, mapping)
    }

    @Suppress("UNCHECKED_CAST")
    internal fun hasRequirementsValue(descriptor: Any?): Boolean =
        hasRequirements?.invoke(descriptor as D) == true
}

@InternalKlauseApi
class ProjectionSlotKey<T>(val name: String)

internal class ProjectionSlotMap {
    private val entries = AtomicReference<Array<SlotEntry>>(emptyArray())

    @Suppress("UNCHECKED_CAST")
    fun <T> getOrCompute(key: ProjectionSlotKey<T>, compute: () -> T): T {
        find(entries.load(), key)?.let { return it.unwrapped() as T }
        val computed = compute()
        val wrapped = wrap(computed)
        while (true) {
            val current = entries.load()
            find(current, key)?.let { return it.unwrapped() as T }
            val next = Array(current.size + 1) { index ->
                if (index < current.size) current[index] else SlotEntry(key, wrapped)
            }
            if (entries.compareAndSet(current, next)) return computed
        }
    }

    private fun find(table: Array<SlotEntry>, key: ProjectionSlotKey<*>): SlotEntry? {
        for (entry in table) if (entry.key === key) return entry
        return null
    }

    private class SlotEntry(val key: ProjectionSlotKey<*>, private val value: Any) {
        fun unwrapped(): Any? = if (value === NULL_VALUE) null else value
    }

    private companion object {
        val NULL_VALUE = Any()
        fun wrap(value: Any?): Any = value ?: NULL_VALUE
    }
}

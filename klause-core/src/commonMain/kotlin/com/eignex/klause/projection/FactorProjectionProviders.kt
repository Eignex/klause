package com.eignex.klause.projection

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem

/**
 * Engine-owned mechanism selection for one preparation. Providers borrow immutable factor data;
 * their selected factories must keep mutable mechanisms private to each live engine.
 */
class FactorProjectionProviders private constructor(
    @InternalKlauseApi
    val roles: Map<ProjectionRoleKey<*>, ProjectionRoleBinding<*>>,
    @InternalKlauseApi
    val keyedRoles: Map<ProjectionKeyedRoleKey<*, *>, ProjectionKeyedRoleBinding<*, *>>,
    @InternalKlauseApi
    val isBuiltInDefault: Boolean,
) {
    @InternalKlauseApi
    val usesBuiltInRoleProviders: Boolean = roles.values.all { it.isBuiltIn }

    @InternalKlauseApi
    val uniformFastPath: UniformFactorFastPath? = run {
        if (!usesBuiltInRoleProviders || !keyedRoles.values.all { it.isBuiltIn }) return@run null
        var common: UniformFactorFastPath? = null
        for (binding in roles.values) {
            val fastPath = binding.uniformFastPath ?: return@run null
            if (common == null) common = fastPath else if (common.token != fastPath.token) return@run null
        }
        for (binding in keyedRoles.values) {
            val fastPath = binding.uniformFastPath ?: return@run null
            if (common == null) common = fastPath else if (common.token != fastPath.token) return@run null
        }
        common
    }

    @InternalKlauseApi
    fun isBuiltIn(key: ProjectionRoleKey<*>): Boolean = roles[key]?.isBuiltIn == true

    @InternalKlauseApi
    fun isBuiltIn(key: ProjectionKeyedRoleKey<*, *>): Boolean = keyedRoles[key]?.isBuiltIn == true

    @Suppress("UNCHECKED_CAST")
    @InternalKlauseApi
    fun <D : Any> roleBinding(key: ProjectionRoleKey<D>): ProjectionRoleBinding<D>? =
        roles[key] as? ProjectionRoleBinding<D>

    @Suppress("UNCHECKED_CAST")
    @InternalKlauseApi
    fun <K : Any, D : Any> keyedBinding(
        key: ProjectionKeyedRoleKey<K, D>,
    ): ProjectionKeyedRoleBinding<K, D>? = keyedRoles[key] as? ProjectionKeyedRoleBinding<K, D>

    @InternalKlauseApi
    fun <D : Any> withRole(binding: ProjectionRoleBinding<D>): FactorProjectionProviders =
        FactorProjectionProviders(roles + (binding.key to binding), keyedRoles, isBuiltInDefault = false)

    @InternalKlauseApi
    fun <K : Any, D : Any> withKeyedRole(
        binding: ProjectionKeyedRoleBinding<K, D>,
    ): FactorProjectionProviders =
        FactorProjectionProviders(roles, keyedRoles + (binding.key to binding), isBuiltInDefault = false)

    /** Capture selected descriptors for this immutable source, before opening mutable engine state. */
    fun prepare(problem: Problem): PreparedFactorProjections = PreparedFactorProjections.create(problem, this)

    @InternalKlauseApi
    fun capabilities(factor: Factor): FactorExecutionCapabilities {
        val builder = FactorCapabilityBuilder()
        for (binding in roles.values) {
            binding.contribute(binding.selectValue(factor, this), builder)
        }
        return builder.build()
    }

    /** Receiver for role provider sets and built-in assembly factories. */
    companion object {
        /** Provider set with no registered engine roles. */
        val Empty: FactorProjectionProviders =
            FactorProjectionProviders(emptyMap(), emptyMap(), isBuiltInDefault = false)

        @InternalKlauseApi
        fun builtInDefault(
            roles: Map<ProjectionRoleKey<*>, ProjectionRoleBinding<*>>,
            keyedRoles: Map<ProjectionKeyedRoleKey<*, *>, ProjectionKeyedRoleBinding<*, *>>,
        ): FactorProjectionProviders = FactorProjectionProviders(roles, keyedRoles, isBuiltInDefault = true)
    }
}

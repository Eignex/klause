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
    val targets: Map<ProjectionRoleKey<*>, ProjectionRoleBinding<*>>,
    @InternalKlauseApi
    val isBuiltInDefault: Boolean,
) {
    @InternalKlauseApi
    val usesBuiltInRoleProviders: Boolean = roles.values.all { it.isBuiltIn }

    internal val selections = if (targets.isEmpty()) roles else roles + targets
    internal val supportsUniformClauses = selections.isNotEmpty() && selections.values.all { it.isBuiltIn }

    @InternalKlauseApi
    fun isBuiltIn(key: ProjectionRoleKey<*>): Boolean = roles[key]?.isBuiltIn == true

    @Suppress("UNCHECKED_CAST")
    @InternalKlauseApi
    fun <D : Any> roleBinding(key: ProjectionRoleKey<D>): ProjectionRoleBinding<D>? =
        selections[key] as? ProjectionRoleBinding<D>

    @InternalKlauseApi
    fun <D : Any> withRole(binding: ProjectionRoleBinding<D>): FactorProjectionProviders =
        FactorProjectionProviders(roles + (binding.key to binding), targets, isBuiltInDefault = false)

    @InternalKlauseApi
    fun withTargets(bindings: Map<ProjectionRoleKey<*>, ProjectionRoleBinding<*>>): FactorProjectionProviders =
        FactorProjectionProviders(roles, bindings, isBuiltInDefault = false)

    /** Capture selected descriptors for this immutable source, before opening mutable engine state. */
    fun prepare(problem: Problem): PreparedFactorProjections = PreparedFactorProjections.create(problem, this)

    @InternalKlauseApi
    fun capabilities(factor: Factor): FactorExecutionCapabilities {
        val builder = FactorCapabilityBuilder()
        for (binding in roles.values) {
            binding.contribute(binding.select(factor, this), builder)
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
            targets: Map<ProjectionRoleKey<*>, ProjectionRoleBinding<*>>,
        ): FactorProjectionProviders = FactorProjectionProviders(roles, targets, isBuiltInDefault = true)
    }
}

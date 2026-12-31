package com.eignex.klause.projection

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RetainedFactors
import com.eignex.klause.ir.VarRemap

/**
 * Immutable source-associated mechanism selection. Factories are retained, never mutable workspaces;
 * each engine opens its own projections. Rewrites require a new binding; checked source deletions
 * can retain descriptors through their explicit factor mapping. Compatible views inherit role-owned
 * preparation state carried by this selection.
 */
class PreparedFactorProjections @InternalKlauseApi constructor(
    /** Canonical model whose factor indices these selections describe. */
    val problem: Problem,
    /** Selectors retained for a later source rewrite. */
    val providers: FactorProjectionProviders,
    private val roleTables: Map<ProjectionRoleKey<*>, ProjectionTable<Any?>> =
        providers.roles.mapValues { (_, binding) ->
            ProjectionTable.capture(problem.numFactors, compact = binding.isBuiltIn) {
                binding.selectValue(problem.factors[it])
            }
        },
    private val keyedRoleTables: Map<ProjectionKeyedRoleKey<*, *>, Map<Any, ProjectionTable<Any?>>> =
        providers.keyedRoles.mapValues { (_, binding) ->
            binding.keys.associateWith { subKey ->
                ProjectionTable.capture(problem.numFactors, compact = binding.isBuiltIn) {
                    binding.selectValue(problem.factors[it], subKey)
                }
            }
        },
    private val roleStates: Map<ProjectionRoleKey<*>, RolePreparationState> = freshRoleStates(providers),
    private val uniformFastPath: UniformFactorFastPath? = null,
) {
    private val localSlots = ProjectionSlotMap()

    @InternalKlauseApi
    val uniformFastPathToken: Any? get() = uniformFastPath?.token

    private val declarations = run {
        val prefix = roleTables.values.minOfOrNull { it.uniformSpan } ?: problem.numFactors
        when {
            problem.numFactors == 0 ->
                ProjectionTable.capture(0, providers.usesBuiltInRoleProviders, ::declaration)
            prefix == problem.numFactors ->
                ProjectionTable.uniform(problem.numFactors, providers.usesBuiltInRoleProviders, declaration(0))
            providers.usesBuiltInRoleProviders && prefix > 0 ->
                ProjectionTable.prefixed(
                    problem.numFactors,
                    compact = true,
                    prefix = prefix,
                    prefixValue = declaration(0),
                    selectSuffix = ::declaration,
                )
            else -> ProjectionTable.capture(problem.numFactors, providers.usesBuiltInRoleProviders, ::declaration)
        }
    }

    private fun declaration(id: Int): FactorExecutionCapabilities {
        val builder = FactorCapabilityBuilder()
        for ((key, table) in roleTables) {
            providers.roles[key]?.contribute(table[id], builder)
        }
        return builder.build()
    }

    @InternalKlauseApi
    val uniformDeclarations: Boolean get() = declarations.isUniform

    @InternalKlauseApi
    fun allCapabilities(predicate: (FactorExecutionCapabilities) -> Boolean): Boolean =
        declarations.all(predicate)

    @InternalKlauseApi
    fun <T> getOrComputeLocal(key: ProjectionSlotKey<T>, compute: () -> T): T =
        localSlots.getOrCompute(key, compute)

    @InternalKlauseApi
    fun rolePreparationState(key: ProjectionRoleKey<*>): RolePreparationState? = roleStates[key]

    @Suppress("UNCHECKED_CAST")
    @InternalKlauseApi
    fun <D : Any> roleTable(key: ProjectionRoleKey<D>): ProjectionTable<D?>? =
        roleTables[key] as? ProjectionTable<D?>

    @Suppress("UNCHECKED_CAST")
    @InternalKlauseApi
    fun <D : Any> roleDescriptor(key: ProjectionRoleKey<D>, factorId: Int): D? =
        roleTables[key]?.get(factorId) as D?

    @Suppress("UNCHECKED_CAST")
    @InternalKlauseApi
    fun <K : Any, D : Any> keyedRoleTables(
        key: ProjectionKeyedRoleKey<K, D>,
    ): Map<K, ProjectionTable<D>>? = keyedRoleTables[key] as? Map<K, ProjectionTable<D>>

    @Suppress("UNCHECKED_CAST")
    @InternalKlauseApi
    fun <K : Any, D : Any> keyedRoleTable(
        key: ProjectionKeyedRoleKey<K, D>,
        subKey: K,
    ): ProjectionTable<D>? = keyedRoleTables[key]?.get(subKey) as? ProjectionTable<D>

    @InternalKlauseApi
    fun <D : Any> withRoleTable(
        key: ProjectionRoleKey<D>,
        table: ProjectionTable<D?>,
    ): PreparedFactorProjections = PreparedFactorProjections(
        problem = problem,
        providers = providers,
        roleTables = roleTables + (key to table),
        keyedRoleTables = keyedRoleTables,
    )

    /** Retain selection only for the identical canonical source; rewrites select against their own factors. */
    fun forProblem(problem: Problem): PreparedFactorProjections =
        if (this.problem === problem) this else providers.prepare(problem)

    @InternalKlauseApi
    fun forEngineView(view: Problem): PreparedFactorProjections = when {
        view === problem -> this
        hasSameOrderedFactors(view) -> bindOrderedView(view, inheritRoleStates(identicalFactors = true))
        else -> create(view, providers, roleStates = inheritRoleStates(identicalFactors = false))
    }

    @InternalKlauseApi
    fun projectedOnSameFactors(view: Problem): PreparedFactorProjections {
        require(hasSameOrderedFactors(view)) { "projection must retain the prepared coordinates and factor order" }
        return bindOrderedView(view, inheritRoleStates(identicalFactors = false))
    }

    // Array identity establishes order without a scan; separately owned arrays need reference checks
    // because a descriptor's factories must open against the corresponding factor in the view.
    private fun hasSameOrderedFactors(view: Problem): Boolean =
        view.numBoolVars == problem.numBoolVars && view.numIntVars == problem.numIntVars &&
            view.numRealVars == problem.numRealVars && view.numFactors == problem.numFactors &&
            (view.factors === problem.factors || view.factors.indices.all { view.factors[it] === problem.factors[it] })

    private fun bindOrderedView(
        view: Problem,
        inherited: Map<ProjectionRoleKey<*>, RolePreparationState>,
    ): PreparedFactorProjections =
        PreparedFactorProjections(view, providers, roleTables, keyedRoleTables, inherited, uniformFastPath)

    private fun inheritRoleStates(identicalFactors: Boolean): Map<ProjectionRoleKey<*>, RolePreparationState> =
        if (roleStates.isEmpty()) {
            roleStates
        } else {
            roleStates.mapValues { (_, state) ->
                if (identicalFactors) state.inheritedForIdenticalFactors() else state.inherited()
            }
        }

    @InternalKlauseApi
    fun projected(
        view: Problem,
        factorIndices: IntArray,
        remap: VarRemap? = null,
    ): PreparedFactorProjections {
        require(factorIndices.size == view.numFactors && factorIndices.all { it in problem.factors.indices }) {
            "projection factor mapping differs from its prepared source"
        }
        return PreparedFactorProjections(
            problem = view,
            providers = providers,
            roleTables = roleTables.mapValues { (_, table) ->
                table.projectUniformOrReselect(factorIndices.size, { it }) { table[factorIndices[it]] }
            },
            keyedRoleTables = keyedRoleTables.mapValues { (key, tables) ->
                val binding = providers.keyedRoles[key]
                tables.mapValues { (_, table) ->
                    table.projectUniformOrReselect(
                        factorIndices.size,
                        { if (remap == null || binding == null) it else binding.remapValue(it, remap) },
                    ) {
                        val descriptor = table[factorIndices[it]]
                        if (remap == null || binding == null) descriptor else binding.remapValue(descriptor, remap)
                    }
                }
            },
            roleStates = if (remap == null) inheritRoleStates(identicalFactors = false) else freshRoleStates(providers),
            uniformFastPath = uniformFastPath.takeIf { view.numFactors > 0 },
        )
    }

    @InternalKlauseApi
    fun retained(mapping: RetainedFactors): PreparedFactorProjections {
        requireSource(mapping.source)
        return projected(mapping.target, mapping.sourceIndices())
    }

    @InternalKlauseApi
    fun withAppendedFactors(view: Problem): PreparedFactorProjections {
        require(view.numFactors >= problem.numFactors &&
            problem.factors.indices.all { view.factors[it] === problem.factors[it] }) {
            "augmented factors must retain their prepared source prefix"
        }
        return appendSelections(view)
    }

    @InternalKlauseApi
    fun appended(view: Problem): PreparedFactorProjections {
        require(view.numFactors == problem.numFactors + 1)
        return appendSelections(view)
    }

    private fun appendSelections(view: Problem): PreparedFactorProjections {
        val fastPath = uniformFastPath
        if (fastPath != null &&
            problem.numFactors > 0 &&
            (problem.numFactors until view.numFactors).all { fastPath.matches(view.factors[it]) }
        ) {
            return uniformFactors(view, providers, freshRoleStates(providers), fastPath)
        }
        return keepingFirst(problem.numFactors, view)
    }

    // The first [kept] selections, with the later factors of [view] selected afresh.
    private fun keepingFirst(kept: Int, view: Problem): PreparedFactorProjections = PreparedFactorProjections(
        problem = view,
        providers = providers,
        roleTables = roleTables.mapValues { (key, table) ->
            val binding = checkNotNull(providers.roles[key])
            table.keepingPrefix(kept, view.numFactors) { binding.selectValue(view.factors[it]) }
        },
        keyedRoleTables = keyedRoleTables.mapValues { (key, tables) ->
            val binding = checkNotNull(providers.keyedRoles[key])
            tables.mapValues { (subKey, table) ->
                table.keepingPrefix(kept, view.numFactors) { binding.selectValue(view.factors[it], subKey) }
            }
        },
    )

    @InternalKlauseApi
    fun requireSource(problem: Problem) {
        require(this.problem === problem) { "projection selection belongs to a different canonical source" }
    }

    /** Inspect captured roles for a canonical factor. */
    fun capabilities(factorId: Int): FactorExecutionCapabilities = declarations[factorId]

    @InternalKlauseApi
    fun replacedLast(view: Problem): PreparedFactorProjections {
        require(view.numFactors == problem.numFactors && view.numFactors > 0)
        return keepingFirst(view.numFactors - 1, view)
    }

    @InternalKlauseApi
    companion object {
        // Built-in providers select identical descriptors for uniform factor models; scanning once avoids
        // repeated full factor passes across large SAT/MaxSAT models.
        fun create(
            problem: Problem,
            providers: FactorProjectionProviders,
            roleStates: Map<ProjectionRoleKey<*>, RolePreparationState> = freshRoleStates(providers),
        ): PreparedFactorProjections {
            val fastPath = providers.uniformFastPath
            if (fastPath != null && problem.numFactors > 0 && problem.factors.all(fastPath.matches)) {
                return uniformFactors(problem, providers, roleStates, fastPath)
            }
            return PreparedFactorProjections(problem, providers, roleStates = roleStates)
        }

        private fun freshRoleStates(
            providers: FactorProjectionProviders,
        ): Map<ProjectionRoleKey<*>, RolePreparationState> {
            var states: MutableMap<ProjectionRoleKey<*>, RolePreparationState>? = null
            for ((key, binding) in providers.roles) {
                val factory = binding.createPreparationState ?: continue
                val map = states ?: LinkedHashMap<ProjectionRoleKey<*>, RolePreparationState>().also { states = it }
                map[key] = factory()
            }
            return states ?: emptyMap()
        }

        private fun uniformFactors(
            problem: Problem,
            providers: FactorProjectionProviders,
            roleStates: Map<ProjectionRoleKey<*>, RolePreparationState>,
            fastPath: UniformFactorFastPath,
        ): PreparedFactorProjections {
            val sample = problem.factors[0]
            val count = problem.numFactors
            return PreparedFactorProjections(
                problem = problem,
                providers = providers,
                roleTables = providers.roles.mapValues { (_, binding) ->
                    ProjectionTable.uniform(count, compact = true, binding.selectValue(sample))
                },
                keyedRoleTables = providers.keyedRoles.mapValues { (_, binding) ->
                    binding.keys.associateWith { subKey ->
                        ProjectionTable.uniform(count, compact = true, binding.selectValue(sample, subKey))
                    }
                },
                roleStates = roleStates,
                uniformFastPath = fastPath,
            )
        }
    }
}

@InternalKlauseApi
fun Problem.attachedFactorProjections(): PreparedFactorProjections? =
    attachedProjections as? PreparedFactorProjections

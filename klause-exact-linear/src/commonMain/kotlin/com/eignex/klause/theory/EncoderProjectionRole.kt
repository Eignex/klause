package com.eignex.klause.theory

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.CLAUSE_FAST_PATH_TOKEN
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.ProjectionKeyedRoleBinding
import com.eignex.klause.projection.ProjectionKeyedRoleKey
import com.eignex.klause.projection.UniformFactorFastPath
import com.eignex.klause.propagation.attachedFactorProjections

@InternalKlauseApi
val EncoderProjectionRole = ProjectionKeyedRoleKey<EncodingTarget, Encoder>("encoder")

private val clauseFastPath = UniformFactorFastPath(CLAUSE_FAST_PATH_TOKEN) { it is Clause }

@InternalKlauseApi
fun encoderRoleBinding(
    provider: EncoderProvider,
    encodingTargets: Set<EncodingTarget> = emptySet(),
): ProjectionKeyedRoleBinding<EncodingTarget, Encoder> {
    val builtIn = provider === BuiltInEncoderProvider
    val selectedTargets = EncodingTarget.entries.toSet() + encodingTargets
    return ProjectionKeyedRoleBinding(
        key = EncoderProjectionRole,
        provider = provider,
        keys = selectedTargets,
        isBuiltIn = builtIn,
        select = provider::select,
        remap = { encoder, mapping -> encoder.remapped(mapping) },
        uniformFastPath = if (builtIn) clauseFastPath else null,
        hasRequirements = { it.requiredBooleans.isNotEmpty() || it.requiredIntegers.isNotEmpty() },
    )
}

internal val defaultEncoderProviders: FactorProjectionProviders =
    FactorProjectionProviders.Empty.withEncoder(BuiltInEncoderProvider)

/** Relation-encoder selector registered on these providers, or `null` when absent. */
val FactorProjectionProviders.encoder: EncoderProvider?
    get() = keyedBinding(EncoderProjectionRole)?.provider as? EncoderProvider

/** Consumer languages captured at preparation, including every built-in target when an encoder is registered. */
val FactorProjectionProviders.encodingTargets: Set<EncodingTarget>
    get() = keyedBinding(EncoderProjectionRole)?.keys?.toSet().orEmpty()

/** Return a copy of these providers with [provider] selecting relation encoders across [encodingTargets]. */
fun FactorProjectionProviders.withEncoder(
    provider: EncoderProvider,
    encodingTargets: Set<EncodingTarget> = emptySet(),
): FactorProjectionProviders = withKeyedRole(encoderRoleBinding(provider, encodingTargets))

/** Immutable whole-relation selection in this canonical source's factor namespace. */
fun PreparedFactorProjections.encoder(factorId: Int, target: EncodingTarget): Encoder =
    keyedRoleTable(EncoderProjectionRole, target)?.get(factorId)
        ?: throw NoSuchElementException("encoding target ${target.id} was not captured")

@InternalKlauseApi
fun PreparedFactorProjections.capturedEncoder(factorId: Int, target: EncodingTarget): Encoder? =
    keyedRoleTable(EncoderProjectionRole, target)?.getOrNull(factorId)

@InternalKlauseApi
fun PreparedFactorProjections.encoderForRequest(factorId: Int, target: EncodingTarget): Encoder? {
    val selected = capturedEncoder(factorId, target) ?: return null
    if (target != EncodingTarget.LINEAR || selected.enforcesSource || problem.numRealVars != 0) return selected
    val difference = capturedEncoder(factorId, EncodingTarget.DIFFERENCE)
        ?.takeIf { it.enforcesSource } ?: return selected
    return Encoder(difference.support) { factor, receiver ->
        difference.install(factor, object : TheoryEncoding by receiver {
            override val target: EncodingTarget get() = EncodingTarget.DIFFERENCE
        })
    }
}

internal fun PreparedFactorProjections.hasCapturedTarget(target: EncodingTarget): Boolean =
    keyedRoleTable(EncoderProjectionRole, target) != null

@InternalKlauseApi
val PreparedFactorProjections.hasEncoderRequirements: Boolean
    get() = keyedRoleTables(EncoderProjectionRole)?.values?.any { table ->
        !table.all { it.requiredBooleans.isEmpty() && it.requiredIntegers.isEmpty() }
    } == true

@InternalKlauseApi
fun Problem.selectedEncoderProjections(): PreparedFactorProjections =
    attachedFactorProjections() ?: defaultEncoderProviders.prepare(this)

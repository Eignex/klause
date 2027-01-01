package com.eignex.klause.theory

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.ProjectionRoleBinding
import com.eignex.klause.projection.ProjectionRoleKey
import com.eignex.klause.propagation.attachedFactorProjections
import kotlin.jvm.JvmInline

@JvmInline
private value class EncoderKey(val target: EncodingTarget) : ProjectionRoleKey<Encoder>

@InternalKlauseApi
fun encoderRoleBindings(
    provider: EncoderProvider,
    encodingTargets: Set<EncodingTarget> = emptySet(),
): Map<ProjectionRoleKey<*>, ProjectionRoleBinding<*>> =
    (EncodingTarget.entries.toSet() + encodingTargets).associate { target ->
        val key = EncoderKey(target)
        key to ProjectionRoleBinding(
            key = key,
            provider = provider,
            isBuiltIn = provider === BuiltInEncoderProvider,
            select = { factor, _ -> provider.select(factor, target) },
            remap = { encoder, mapping -> encoder.remapped(mapping) },
            hasRequirements = { it.requiredBooleans.isNotEmpty() || it.requiredIntegers.isNotEmpty() },
        )
    }

internal val defaultEncoderProviders: FactorProjectionProviders =
    FactorProjectionProviders.Empty.withEncoder(BuiltInEncoderProvider)

/** Relation-encoder selector registered on these providers, or `null` when absent. */
val FactorProjectionProviders.encoder: EncoderProvider?
    get() = roleBinding(EncoderKey(EncodingTarget.LINEAR))?.provider as? EncoderProvider

/** Consumer languages captured at preparation, including every built-in target when an encoder is registered. */
val FactorProjectionProviders.encodingTargets: Set<EncodingTarget>
    get() = targets.keys.mapNotNullTo(linkedSetOf()) { (it as? EncoderKey)?.target }

/** Return a copy of these providers with [provider] selecting relation encoders across [encodingTargets]. */
fun FactorProjectionProviders.withEncoder(
    provider: EncoderProvider,
    encodingTargets: Set<EncodingTarget> = emptySet(),
): FactorProjectionProviders = withTargets(encoderRoleBindings(provider, encodingTargets))

/** Immutable whole-relation selection in this canonical source's factor namespace. */
fun PreparedFactorProjections.encoder(factorId: Int, target: EncodingTarget): Encoder =
    roleTable(EncoderKey(target))?.get(factorId)
        ?: throw NoSuchElementException("encoding target ${target.id} was not captured")

@InternalKlauseApi
fun PreparedFactorProjections.capturedEncoder(factorId: Int, target: EncodingTarget): Encoder? =
    roleTable(EncoderKey(target))?.getOrNull(factorId)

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
    roleTable(EncoderKey(target)) != null

@InternalKlauseApi
fun Problem.selectedEncoderProjections(): PreparedFactorProjections =
    attachedFactorProjections() ?: defaultEncoderProviders.prepare(this)

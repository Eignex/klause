package com.eignex.klause.theory

import com.eignex.klause.ir.Factor
import com.eignex.klause.solver.FactorProjectionProviders

// Keeps the built-in encoder unless `wraps` holds for it; there, the installation runs `install` around it.
internal fun wrappedEncoders(
    wraps: (factor: Factor, target: EncodingTarget, selected: Encoder) -> Boolean,
    support: (Encoder) -> EncoderSupport = { EncoderSupport.EQUIVALENT },
    install: (selected: Encoder, view: Factor, encoding: TheoryEncoding) -> EncoderDecline?,
): FactorProjectionProviders = FactorProjectionProviders(
    encoder = EncoderProvider { factor, target ->
        val selected = BuiltInEncoderProvider.select(factor, target)
        if (!wraps(factor, target, selected)) {
            selected
        } else {
            Encoder(support(selected)) { view, encoding -> install(selected, view, encoding) }
        }
    },
)

// Installs through `install` where `replaces` holds, without selecting the built-in encoder there.
internal fun replacedEncoders(
    replaces: (factor: Factor, target: EncodingTarget) -> Boolean,
    support: EncoderSupport = EncoderSupport.EQUIVALENT,
    install: (view: Factor, encoding: TheoryEncoding) -> EncoderDecline?,
): FactorProjectionProviders = FactorProjectionProviders(
    encoder = EncoderProvider { factor, target ->
        if (!replaces(factor, target)) {
            BuiltInEncoderProvider.select(factor, target)
        } else {
            Encoder(support, installer = install)
        }
    },
)

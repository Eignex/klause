package com.eignex.klause

/**
 * Marks declarations shared across Klause modules that are not part of the stable public API.
 */
@RequiresOptIn(
    message = "Internal Klause cross-module API. Not covered by binary or source compatibility guarantees.",
    level = RequiresOptIn.Level.ERROR,
)
@Retention(AnnotationRetention.BINARY)
@Target(
    AnnotationTarget.CLASS,
    AnnotationTarget.PROPERTY,
    AnnotationTarget.FUNCTION,
    AnnotationTarget.TYPEALIAS,
    AnnotationTarget.CONSTRUCTOR,
)
annotation class InternalKlauseApi

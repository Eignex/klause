package com.eignex.klause.config

/** Invalid solver-policy configuration. */
class PipelineConfigException(message: String) : RuntimeException(message)

@Suppress("UndocumentedPublicFunction")
fun pipelineConfigError(message: String): Nothing = throw PipelineConfigException(message)

package com.eignex.klause.cli

// Runs `block` under the given system properties and puts the earlier values back afterwards.
internal fun withSystemProperties(vararg properties: Pair<String, String>, block: () -> Unit) {
    val earlier = properties.map { (name, _) -> name to System.getProperty(name) }
    try {
        for ((name, value) in properties) System.setProperty(name, value)
        block()
    } finally {
        for ((name, value) in earlier) {
            if (value == null) System.clearProperty(name) else System.setProperty(name, value)
        }
    }
}

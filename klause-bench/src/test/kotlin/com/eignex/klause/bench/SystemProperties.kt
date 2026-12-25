package com.eignex.klause.bench

internal fun <T> withSystemProperties(vararg values: Pair<String, String?>, block: () -> T): T {
    val saved = values.map { (name) -> name to System.getProperty(name) }
    try {
        values.forEach { (name, value) ->
            if (value == null) System.clearProperty(name) else System.setProperty(name, value)
        }
        return block()
    } finally {
        saved.forEach { (name, value) ->
            if (value == null) System.clearProperty(name) else System.setProperty(name, value)
        }
    }
}

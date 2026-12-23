package com.eignex.klause.formats.xcsp3

// The last value computed from a constraint's text. Group rows share one String object and distinct constraints hold
// distinct objects, so `===` reuses within a group and never conflates unrelated text. A throw is not cached.
internal class GroupCache<T : Any> {
    private var text: String? = null
    private var value: T? = null

    @Suppress("AvoidReferentialEquality")
    fun get(text: String, compute: () -> T): T {
        value?.let { if (text === this.text) return it }
        return compute().also {
            this.text = text
            value = it
        }
    }
}

package com.eignex.klause.formats.xcsp3

// The last value computed from a constraint's text. Group rows share one String object and distinct constraints hold
// distinct objects, so `===` reuses within a group and never conflates unrelated text. Optional secondary keys
// distinguish rows whose auxiliary elements (such as `<start>` and `<final>`) vary across a group. A throw is not
// cached.
internal class GroupCache<T : Any> {
    private var text: String? = null
    private var first: String? = null
    private var second: String? = null
    private var value: T? = null

    @Suppress("AvoidReferentialEquality")
    fun get(text: String, first: String? = null, second: String? = null, compute: () -> T): T {
        value?.let { if (text === this.text && first == this.first && second == this.second) return it }
        return compute().also {
            this.text = text
            this.first = first
            this.second = second
            value = it
        }
    }
}

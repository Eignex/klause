@file:JvmName("KlauseConfigSchemaKt")

package com.eignex.klause.config

import kotlin.jvm.JvmName
import kotlin.properties.PropertyDelegateProvider
import kotlin.properties.ReadOnlyProperty

private val CAMEL_BOUNDARY = Regex("([a-z0-9])([A-Z])")

/** The dotted property/env key for a knob [name]: camelCase boundaries become `.` under a `klause.`
 *  prefix, e.g. `bitsetThreshold` → `klause.bitset.threshold`; the env var is this uppercased with
 *  `.` → `_` (`KLAUSE_BITSET_THRESHOLD`). */
fun klausePropertyKey(name: String): String = "klause." + name.replace(CAMEL_BOUNDARY, "$1.$2").lowercase()

/**
 * A property delegate that yields the [klausePropertyKey] of the property it is declared on, so a
 * `klause.*` env/property knob's key comes from its Kotlin name rather than a duplicated string:
 * `val portfolioArms by propertyKnob()` makes `portfolioArms == "klause.portfolio.arms"`.
 */
fun propertyKnob(): PropertyDelegateProvider<Any?, ReadOnlyProperty<Any?, String>> =
    PropertyDelegateProvider { _, property ->
        val key = klausePropertyKey(property.name)
        ReadOnlyProperty { _, _ -> key }
    }

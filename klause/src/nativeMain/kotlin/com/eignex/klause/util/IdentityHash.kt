@file:OptIn(kotlin.experimental.ExperimentalNativeApi::class)

package com.eignex.klause.util

import kotlin.native.identityHashCode as nativeIdentityHashCode

internal actual fun identityHashCode(value: Any): Int = value.nativeIdentityHashCode()

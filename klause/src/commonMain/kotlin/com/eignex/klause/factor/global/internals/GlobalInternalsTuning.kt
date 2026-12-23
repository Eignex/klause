package com.eignex.klause.factor.global.internals

// Every tuning constant of the matching and flow kernels, in one place so that each can be read against the
// others.

// Nodes or edges that a flow repair inspects between two work checks.
internal const val GCC_REPAIR_POLL_INTERVAL: Int = 1024

// A node limit bounds both the retained row count and each row's maximum degree.
internal const val REGIN_RETAINED_DIRTY_NODES: Int = 512

// Seven primitive arrays per traversal. Keep at most 50 KiB of payload per search state.
internal const val REGIN_RETAINED_TARJAN_NODES: Int = 2048

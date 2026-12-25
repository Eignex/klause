package com.eignex.klause.formats.opb

// Every tuning constant of the OPB reader, in one place so that each can be read against the others.

// Statement buffers: initial sizes, grown dynamically when a statement exceeds them.
internal const val OPB_STATEMENT_INITIAL_CHARS: Int = 1 shl 12
internal const val OPB_STATEMENT_INITIAL_TOKENS: Int = 1 shl 10

// Cache of recent numeric rows: wider rows bypass the cache, and collisions overwrite existing slots.
internal const val OPB_ROW_CACHE_SIZE: Int = 128
internal const val OPB_ROW_CACHE_WIDTH: Int = 16

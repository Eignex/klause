package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi

// A `SharedClause` carries an atom's kind as its ordinal, decoded by PropagationSession.tryImportClause,
// so the declaration order must not change.
@InternalKlauseApi
enum class AtomKind {
    GE,

    LE,

    EQ,
}

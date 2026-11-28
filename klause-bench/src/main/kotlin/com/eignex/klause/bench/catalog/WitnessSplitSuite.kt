package com.eignex.klause.bench.catalog

internal object WitnessSplitSuite {
    val suite = suite("smtlib-witness-split-controls", "Exact witness probe controls") {
        format = Format.SMTLIB
        license = "Apache-2.0 (self-authored Eignex Klause fixtures)"
        for (name in listOf(
            "product", "bounded-product", "circle-line", "affine-line", "guarded-affine",
            "product-repeated", "bounded-product-repeated",
        )) {
            vendored(name, expected = Expected.Sat, relPath = "witness-split-controls/$name.smt2")
        }
    }
}

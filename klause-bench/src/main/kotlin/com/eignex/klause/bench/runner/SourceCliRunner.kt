package com.eignex.klause.bench.runner

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef

internal object SourceCliRunner : Runner {
    override val id = "source-cli"

    override fun supports(ref: ProblemRef): Boolean = ref.format == Format.LP || ref.format == Format.AMPL_NL

    override fun resolve(ref: ProblemRef): ResolvedProblem =
        ResolvedProblem(ref, lazy { error("${ref.name}: ${ref.format} requires the subprocess runner") })
}

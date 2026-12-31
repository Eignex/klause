package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
enum class SearchStep {
    Select,
    Evaluate,
    Candidate,
    Split,
    Refuted,
    Unresolved,
    Restart,
    Next,
    Exhausted,
    Pause,
    Return,
}

// The current node stays owned through witness publication and branching. Only a completed
// transition can release its coverage. An exception or a suspended evaluation keeps it live.
@InternalKlauseApi
abstract class SearchEngine<R : Any> {
    private var result: R? = null

    protected fun emit(value: R): SearchStep {
        result = value
        return SearchStep.Return
    }

    protected abstract fun admit(): SearchStep
    protected open fun select(): SearchStep = SearchStep.Evaluate
    protected abstract fun evaluate(): SearchStep
    protected abstract fun accept(): SearchStep
    protected abstract fun split(): SearchStep
    protected abstract fun refuted(): SearchStep
    protected abstract fun unresolved(): SearchStep
    protected abstract fun restart(): SearchStep
    protected open fun release(retry: Boolean) = Unit
    protected open fun afterNode(): SearchStep = SearchStep.Next
    protected abstract fun exhausted(): R
    protected abstract fun pause(): R?

    fun drive(): R? {
        result = null
        while (true) {
            var step = admit()
            if (step == SearchStep.Restart) step = restart()
            if (step == SearchStep.Select) step = select()
            if (step == SearchStep.Evaluate) {
                var retry = true
                try {
                    step = evaluate()
                    // A checked incumbent can tighten the cutoff and still leave a region to split.
                    while (step == SearchStep.Candidate) step = accept()
                    if (step == SearchStep.Split) step = split()
                    if (step == SearchStep.Unresolved) step = unresolved()
                    if (step == SearchStep.Refuted) step = refuted()
                    retry = step == SearchStep.Pause
                } finally {
                    release(retry)
                }
                if (step == SearchStep.Next) step = afterNode()
                if (step == SearchStep.Restart) step = restart()
            }
            when (step) {
                SearchStep.Next -> continue
                SearchStep.Exhausted -> return exhausted()
                SearchStep.Pause -> return pause()
                SearchStep.Return -> return checkNotNull(result).also { result = null }
                else -> error("Incomplete search transition $step")
            }
        }
    }
}

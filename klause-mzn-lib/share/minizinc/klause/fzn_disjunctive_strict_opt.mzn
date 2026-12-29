include "fzn_disjunctive_opt.mzn";
include "fzn_disjunctive_strict_opt_decomp.mzn";

predicate fzn_disjunctive_strict_opt(array[int] of var opt int: s, array[int] of var int: d) =
  if forall(di in d)(lb(di) > 0) then
    fzn_disjunctive_opt(s, d)
  else
    fzn_disjunctive_strict_opt_decomp(s, d)
  endif;

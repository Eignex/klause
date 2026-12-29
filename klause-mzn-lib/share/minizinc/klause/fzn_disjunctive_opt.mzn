predicate klause_disjunctive_opt_var(array[int] of var bool: presents,
                                    array[int] of var int: starts, array[int] of var int: durations);

predicate fzn_disjunctive_opt(array[int] of var opt int: s, array[int] of var int: d) =
  if length(d) > 1 then
    let {
      array[int] of var bool: presents = [occurs(si) | si in s];
      array[int] of var int: starts =
        [if is_fixed(occurs(si)) then
           if fix(occurs(si)) then deopt(si) else 0 endif
         else deopt(si) endif | si in s];
    } in
      if forall(di in d)(is_fixed(di) /\ lb(di) > 0) then
        klause_disjunctive_opt(presents, starts, [fix(di) | di in d])
      else
        klause_disjunctive_opt_var(presents, starts, array1d(d))
      endif
  endif;

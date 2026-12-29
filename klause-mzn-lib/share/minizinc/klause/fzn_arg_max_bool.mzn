predicate fzn_maximum_arg_bool(array[int] of var bool: xs, var int: idx) =
  if length(xs) = 0 then
    false
  else
    let {
      int: last = max(index_set(xs));
      % Count back from the last index. All false is a tie at the first index.
      var 0..length(xs) - 1: fallback = (length(xs) - 1) * bool2int(not exists(xs));
    } in
    idx = last - max([(last - i) * bool2int(xs[i]) | i in index_set(xs)] ++ [fallback])
  endif;

predicate klause_bin_packing(int: c, array[int] of var int: bin, array[int] of int: w);

% When unit items fill the entire label interval, every count must equal capacity.
% Subtract from a positive upper bound or add to a nonpositive lower bound to avoid overflow.
function bool: klause_full_bins(int: c, array[int] of var int: bin, array[int] of int: w) =
  if c > 0 /\ length(bin) >= c /\ forall(wi in w)(wi = 1) /\ forall(x in bin)(has_bounds(x)) then
    let {
      int: width = (length(bin) div c) - 1;
      int: lo = lb_array(bin);
      int: hi = ub_array(bin);
    } in
    length(bin) mod c = 0 /\ (if lo > 0 then hi - width = lo else lo + width = hi endif)
  else
    false
  endif;

predicate fzn_bin_packing(int: c, array[int] of var int: bin, array[int] of int: w) =
  if length(bin) = 0 then
    true
  elseif klause_full_bins(c, bin, w) then
    let { set of int: labels = lb_array(bin)..ub_array(bin) } in
    forall(b in labels)(bool_lin_le(array1d(w), [x = b | x in bin], c))
  else
    klause_bin_packing(c, bin, w)
  endif;

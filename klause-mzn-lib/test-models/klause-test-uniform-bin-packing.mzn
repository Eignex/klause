include "bin_packing.mzn";

array[1..3] of var {1, 8}: bin;
constraint bin_packing(0, [], []);
constraint bin_packing(3, bin, [2, 2, 2]);
solve satisfy;

% Keep sparse labels intact so flattening does not enumerate the interval between them.
predicate fzn_bin_packing(int: c, array [int] of var int: bin, array [int] of int: w);

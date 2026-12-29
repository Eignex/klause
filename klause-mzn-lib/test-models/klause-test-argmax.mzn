include "globals.mzn";

array[1..4] of var 0..3: x;
var 1..4: m;
constraint m = arg_max(x);
constraint x[3] = 3;

array[-2..1] of var bool: flags = array1d(-2..1, [v = 3 | v in x]);
constraint flags[1];
constraint arg_max(flags) = m - 3;
constraint arg_max(array1d(-2..1, [v > 3 | v in x])) = -2;

solve satisfy;

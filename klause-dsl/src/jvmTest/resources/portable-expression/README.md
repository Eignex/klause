# Portable expressions

## Profile

Schema JSON and Kumulant share one expression profile, so a fragment such as
`{"ge": [{"ref": "value"}, 0]}` is a schema constraint or a statistical filter. The
host fixes the numeric environment: schema integer expressions evaluate exactly,
Kumulant scalar expressions in binary64, rounding each node in the nesting given. A
key names one mathematical operation everywhere; an environment that cannot
evaluate it rejects the expression rather than reinterpreting it.

| Shape | Keys |
|---|---|
| reference | `{"ref": name}` |
| literal | bare number |
| single bare operand | `abs`, `not` |
| two operands, left then right | `add`, `mul`, `min`, `max`, `pow`, `and`, `or`, `lt`, `le`, `eq`, `ge`, `gt` |
| condition, then, else | `if` |

A schema binds each reference to the declared variable of its operand's sort, and
compilation fails naming an unbound one. An integer literal is a number with an
integral value in 32-bit range, in any notation such as `100`, `100.0` or `1e2`, and
`pow` takes a nonnegative integer literal exponent with `0^0 = 1`. Literals such as
`2.5`, and any other exponent, are binary64 only, and integer vocabularies reject
them. Both environments write integral values as integer tokens, so integral
fragments stay portable. Two-operand keys take exactly two operands in binary64,
where a longer list would hide the rounding order. Integer vocabularies also decode
`add`, `min`, `max`, `and` and `or` over any nonempty list, and name truncating
division `truncDiv` and `truncMod`, whose remainder takes the dividend's sign.
`div` is binary64 division with IEEE 754 non-finite results, and integer
vocabularies reject it. Klause's other keys, and Kumulant's `sub`, `neg` and
transcendental functions, are extensions of one side.

Schema JSON writes the Kotlin DSL's integer and Boolean trees in portable shapes.
`add`, `min`, `max`, `and` and `or` nodes with more than two children nest to the
left, so `x + 1 + 2` is `{"add": [{"add": [x, 1]}, 2]}`. Subtraction adds the
negated operand, and negation and constant multiplication are `mul` with the integer
constant first, so `x - y` is `{"add": [x, {"mul": [-1, y]}]}`. Integer evaluation
is exact, so the nesting never changes a value. Decoding keeps every grouping except
an `add`, `and` or `or` chain nested in the first operand, which merges into its
parent as the DSL's `+`, `and` and `or` build it, and reads `mul` with a numeric
left operand as a scaled term. Canonical documents therefore re-encode unchanged,
and trees built with the DSL operators and receiver helpers such as `x.min(y)`
decode to the trees that encoded them; an n-ary `minOf` or `maxOf` decodes as its
nested chain.

The Kotlin builders of both libraries spell the shared operations alike: infix
`lt`, `le`, `eq`, `ne`, `ge` and `gt` with a literal on either side, arithmetic
operators with literal operands, the receiver helpers `x.abs()`, `x.min(y)`,
`x.max(y)` and `x.pow(n)`, and `ifThenElse(cond, then, otherwise)` with literal or
expression branches. Integer `/` and `%` build `truncDiv` and `truncMod`, and
`minOf` and `maxOf` build the variadic integer forms. Each library keeps its own
nodes, so equal spellings can still encode differently: Klause writes `ne` with its
own `ne` key.

## Conformance fixture

`conformance.json` is the shared conformance fixture of this profile.
It is self-authored. Kumulant keeps a byte-identical copy, so change both together.

Each case gives an `expr`, the operand sort `type` (`number` or `boolean`), numeric
`bindings` for its references and one outcome per environment: `integer` for Klause
integer expressions and `binary64` for Kumulant scalar expressions. An outcome is the
value the expression evaluates to (`"NaN"`, `"Infinity"` or `"-Infinity"` for
non-finite binary64 values), `"accept"` when the environment accepts the shape but the
bindings lie outside its domain, or `"reject"` when it must refuse the case before
producing a value. An accepted case re-encodes to `canonical`, or to `expr` when absent.

A case with `dsl` names the Klause Kotlin DSL construction over integer references
`a`, `b` and `c` that encodes to `expr` and decodes back to the same tree.

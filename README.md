Optimizations:
- Constant propagation
- Inlining
- Common subexpression elimination

### Running the optimizer and compiler

You can run the compiler with specific optimization passes enabled using the
`bin/compile.exe` executable, by passing the `-p` argument one or more
times. For instance:

```sh
dune exec bin/compile.exe -- examples/ex1.lisp output -r -p propagate-constants -p uniquify-variables -p inline
```

will execute the compiler with constant propagation, globally unique names, and
inlining enabled. You can also use this to execute an optimization more than
once—for instance, doing constant propagation, then inlining, then constant
propagation again.

You can also pass `-o` instead to enable all optimizations.


## Globablly unique names

Many optimizations can benefit from a pass that ensures all names are globally
unique.

Implement this pass using `gensym`.

This pass should be run before inlining and common subexpression elimination,
and both of those optimizations can then assume globally-unique names (this is
an exception to the usual principle that the order of optimizations shouldn't
matter for correctness). The `validate_passes` function in `optimize.ml` ensures
that this optimization is executed before inlining and common subexpression
elimination.


## Constant propagation

Constant propagation is a crucial optimization in which as much computation as
possible is done at _compile time_ instead of at _run time_.

Implement constant propagation, which should support:

- Replacing the primitive operations `add1`, `sub1`, `plus`, `minus`, `eq`, and
  `lt` with their statically-determined result when possible;
- Replacing `let`-bound names with constant boolean or number values when
  possible;
- Eliminating `if` expressions where the test expression's value can be
  statically determined.

## Inlining

In general, inlining functions can be tricky because of variable names; consider
the following code:

```scheme
(define (f x y) (+ x y))

(let ((x 2))
  (let ((y 3))
    (f y x)))
```

A naive inlining implementation might result in code like this:

```scheme
(let ((x 2))
  (let ((y 3))
    (let ((x y))
      (let ((y x))
        (+ x y)))))
```


1. Find a function to inline. This function should satisfy your heuristics and
   be a *leaf* function, i.e., one that doesn't contain any function calls.
2. Inline the function, and remove the function's definition.
3. Go back to Step 1. Now that you've inlined a function, more functions may now
   be leaf functions.

This process will never inline recursive functions, including mutually-recursive
functions.

## Common subexpression elimination

This optimization pass should find common subexpressions, add names for those
subexpressions, and replace the subexpressions with variable references.

- Optimize each definition (including the top-level program body) independently.
  For each definition:
  - Make a list of *all* of the subexpressions in the program that don't include
    calls to `(read-num)` or `(print)`
  - Find any such subexpressions that occur more than once
  - Pick a new variable name for each expression that occurs more than once
  - Replace each subexpression with this variable name
  - Add a let-binding for each common subexpression


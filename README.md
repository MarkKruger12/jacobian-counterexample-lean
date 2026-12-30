# A Lean check of the three-variable Jacobian counterexample

DOI: [10.5281/zenodo.25778345](https://doi.org/10.5281/zenodo.25778345) (all versions)

The Jacobian conjecture said that a polynomial map whose Jacobian determinant is a nonzero constant
can always be undone by another polynomial map. Levent Alpöge announced a counterexample in three
variables in July 2026, credited to Claude (Anthropic).

With u = 1 + xy:

    F(x, y, z) = ( u³z + y²u(4 + 3xy),
                   y + 3xu²z + 3xy²(4 + 3xy),
                   2x − 3x²y − x³z )

The determinant is −2 everywhere, yet (0, 0, −¼), (1, −3/2, 13/2) and (−1, 3/2, 13/2) all go to
(−¼, 0, 0). So the determinant is never zero and the map still cannot be undone.

## This is a replication, not a new result

The counterexample is not ours, and this is not the first Lean check of it. Earlier public ones:

- [alerad/alpoge-lean](https://github.com/alerad/alpoge-lean) (July 2026), which goes much further
  ([DOI 10.5281/zenodo.21461528](https://doi.org/10.5281/zenodo.21461528))
- [KitaKen1/jacobian-conjecture-counterexample-lean](https://github.com/KitaKen1/jacobian-conjecture-counterexample-lean) (July 2026)
- [Arthur742Ramos/jacobian-conjecture-lean](https://github.com/Arthur742Ramos/jacobian-conjecture-lean) (August 2026)
- [TOTOGT/jacobian-replay](https://github.com/TOTOGT/jacobian-replay) (November 2026)

Those repositories were not opened or used while this proof was written. They were looked up
afterwards, before publishing.

## What is here

`Jacobian.lean` proves, over any field of characteristic zero:

| Theorem | Says |
|---|---|
| `det_jacobian` | the Jacobian determinant is the constant −2 |
| `three_points` | the three points above have the same image |
| `not_injective` | the map is not one-to-one |
| `no_polynomial_inverse` | no polynomial map undoes it |
| `jacobian_conjecture_fails_in_three_variables` | the same, stated over the complex numbers |

The last one uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

`check_jacobian.ipynb` runs the proof, then two deliberately wrong copies that Lean must reject (a
determinant of −3, and one point moved), then repeats the arithmetic with SymPy. Its outputs are
saved in the file.

## Run it

Lean 4.31.0 and Mathlib v4.31.0, set by `lean-toolchain` and `lake-manifest.json`. With
[elan](https://github.com/leanprover/elan) installed:

    lake exe cache get
    lake build

The notebook also needs Jupyter and SymPy:

    jupyter nbconvert --to notebook --execute --inplace check_jacobian.ipynb

## Limits

- It says nothing about two variables, which is reported as still open.
- Lean confirms the statements as typed. Read the statements in `Jacobian.lean` to judge whether
  they say what the conjecture says.
- It was built and run on one Windows computer.

## Who did what

The Lean file, notebook and text were written with Claude (Anthropic) at the author's direction on
29 December 2026. The author re-ran an earlier copy of the notebook before publishing. The outputs
saved here come from a test run of this package.

MIT licence.

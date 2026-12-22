# Williams · Palomar preparation

The accompanying Lean formalization is partial. Its integer route proves
a prime-supply implication from two analytic hypotheses. Dirichlet GRH
is an additional hypothesis for the count and density consequences.
The exponent 1−τ is matched only under the lower cutoff on the number of
prime factors. No conclusion for a particular weight follows.

## What to read

1. [IntegerSpec](../IntegerSpec.lean) contains all statements and definitions and
   imports only Mathlib. The twelve statement holes specify the goals.
   The [solution](../IntegerResult.lean) imports no statement files.
2. [Metadata](../formalization.yaml) maps each target to the manuscript and
   describes the analytic inputs, earlier work, AI contributions and limitations.
3. [Comparison configuration](../comparator.json) lists the targets and permitted
   axioms: propext, Classical.choice and Quot.sound. The two deliberately
   incorrect configurations are negative controls, never submission targets.

## Reproducing the comparison

Use an isolated Linux environment with Lean 4.35.0, Git, bubblewrap,
working user namespaces and the [pinned dependencies](../lake-manifest.json).
Prepare the public dependencies before bringing in the project. Run
from a clean project directory, with no supplied project build products
or exports. From the repository root enter `lean/` once.

```sh
cd lean
sha256sum -c SOURCES.sha256
lake comparator --config comparator.json --paranoid
```

All 150 files in the [manifest](../SOURCES.sha256) must match. Require exit 0,
statement and axiom checks, and all six kernel acceptances. Run each
negative control separately and expect **exit 1 for the stated reason**:

```sh
lake comparator --config MinusSign.json
lake comparator --config MinusPower.json
```

- MinusSign substitutes p−a for the second factor p+a. The body of
  `Korselt.Almost.modulus` must be rejected.
- MinusPower changes +ε to −ε in the upper bound. The type of
  `Korselt.Almost.sharp_upper` must be rejected.

A timeout or failure to compile is not a rejection. Never disable the sandbox.

After a successful build, run the three [sanity tests](Sanity.lean):

```sh
lake env lean -j1 -DwarningAsError=true Audit/Sanity.lean
```

These check the natural subtraction when a ≤ Y, three explicit primes in
a supply and a trivial cutoff for the cube definition. They do not prove
the two asymptotic hypotheses. The formulation mirrors the solution types:
the comparison is not an independent mathematical transcription.

## Evidence by version

The [current report](Comparator.json) covers the **module port**. In a fresh
Debian 13.8 ARM64 VM the [positive run](positive2.log) finished in 504 seconds
with all twelve targets and six kernel acceptances. The [sign](badSign.log)
and [exponent](badPower.log) controls failed as intended. The [sanity
check](sanity.log) succeeded. The VM used Lean 4.35.0, Git 2.56.1 and
bubblewrap 0.12.0. Only pinned public dependencies were prepared before
disconnecting the guest. The solution was rebuilt without project artifacts.

An earlier comparison failed at `Densita.Good`: elaborating the numeral
2 in a single statement file reused a different auxiliary proof from the one
in the modular solution. The two definitions affected, `Good` and `Eligible`,
now cast the natural 2 to the reals explicitly in both files. The previous
and current expressions were checked separately by reflexivity. No target,
whitelist or comparator rule was removed or relaxed. A separate local macOS
export of that first attempt timed out; it is not evidence for the result.
The Linux checks are not a Palomar preflight or a registration decision.

The [earlier report](previous/Comparator.json) and its logs refer to the **original**
0.11 layout (151 inputs), not this module port. They remain historical
evidence. The associated checksums refer to the original versions of the
source manifest and the test file. The paper and the submitted TeX file
have not been changed to describe a later layout.

# Reproducing the formal checks

The [Linux log](linux11.log) and [machine-readable summary](Comparator.json)
record the sandboxed run on 22 December 2026, 12:29:48–12:41:41 UTC.
Debian 13.8 ARM64, Lean 4.35.0, Git 2.56.1, bubblewrap 0.12.0.
The [manifest](../lake-manifest.json) pins Mathlib and its dependencies.
The project files were introduced after external networking was disabled.
No project build products or proof exports were supplied.

## Run from the Lean project directory

Use an isolated Linux environment with user namespaces and bubblewrap enabled.
Prepare the public dependencies pinned by Lake first, and start with no
project build directory. From the repository root, enter `lean/` once and
run all checks in that directory. Check each command separately.

```sh
cd lean
sha256sum -c SOURCES.sha256
lake comparator --config comparator.json --paranoid
```

All 151 listed inputs must match. The [12 targets](../comparator.json) cover
three upper-bound statements and nine conditional implications.
The whitelist is `propext`, `Classical.choice`, `Quot.sound`.
A successful comparison requires exit 0 and six kernel acceptances.
These are checks of the stated targets, not peer review or a proof
of the analytic hypotheses. See [the final implications](../IntegerConclusion.lean).

## Negative controls

Run these separately, expecting **exit 1** for each. Never disable the sandbox.

```sh
lake comparator --config MinusSign.json
lake comparator --config MinusPower.json
```

- [MinusSign](badSign.log) changes the second factor to p−a. The body of
  `Korselt.Almost.modulus` must be rejected.
- [MinusPower](badPower.log) changes +ε to −ε in the upper bound.
  The type of `Korselt.Almost.sharp_upper` must be rejected.

A timeout or dependency error does not count. The three challenges have
intentional statement holes; the solution [IntegerResult](../IntegerResult.lean)
does not import any challenge. The reference declarations mirror the solution
signatures; this is not an independent mathematical transcription.

## Separate sanity checks

After a successful build, run
`lake env lean -j1 -DwarningAsError=true Audit/Sanity.lean`.
The [three extra tests](Sanity.lean) and [their log](Sanity.log) concern
a full smoothness threshold, non-truncated subtraction and an explicit
small prime supply. They do not prove the asymptotic inputs.

The original 151 comparison inputs are unchanged. Documentation, audit
records, artwork and paper files are not comparison inputs. The hash list
in the JSON is relative to this Audit directory, except for the project
source manifest, which is at `lean/SOURCES.sha256` from the repository root.

#!/usr/bin/env bash
# The single verification gate for tacenta-core. One source of truth for
# "does it pass": the Lean proofs, the model-vector currency check, and the Rust
# crates (fmt, clippy, tests), including the property-based decoder tests.
#
# The public workflow, `.github/workflows/ci.yml`, runs these same steps on
# every push and pull request, split into jobs so a failure names its cause;
# this script is the one-command form for a developer's machine. The two are
# meant to agree, and a step added here belongs there too, with every
# asymmetry stated below.
#
# Steps the workflow always runs and this script skips, printing a line that
# says so, when the tooling is absent from the machine: the advisory audit
# (`cargo-audit`), the MSRV compile check (a 1.87 toolchain), the 32-bit
# compile check (the armv7 target), the Linux halves of the constant-time
# disassembly gate (the x86_64 and aarch64 Linux targets; the host is always
# read), the gate's key-derivation half (the pinned nightly toolchain
# `tooling/ct-baselines/rust-toolchain.txt` names), and the translation build
# with its `sorry` scan (`no-sorry.sh`, which needs the translation's Mathlib
# cache and is the heavy one). The first five fail rather than skip when `GITHUB_ACTIONS` is set, so a runner
# cannot report green on a check it did not run. Steps this script runs and
# the workflow does not: the interoperability harness, which is not in this
# public tree and skips here, the fuzz smoke run, which needs
# `cargo-fuzz` and a nightly toolchain, and the offline lockfile check
# (`tooling/check-lockfiles.sh`; the workflow's `--locked` builds reach the
# same verdict for the workspaces they build, and its controls run there in
# `run-gate-controls.sh`). The workflow also runs steps this
# script does not: the SPQR erasure regression, the portable-backend KEM
# tests, the 32-bit run of `tacenta-core/tests/decrypt_premises.rs`
# (`i686_premises` in the `armv7` job, which needs a 32-bit Linux host), the
# receipt writers in the jobs, and the `assurance-receipts` aggregation job,
# which downloads the evidence pack it uploaded and verifies that copy against
# the commit. The
# README's "Building and checking" section lists the same six and three and
# those steps, and says what runs outside this repository altogether and why.
#
# The runner must provide: elan with Lean v4.31.0 (lake on PATH) and a Rust
# stable toolchain (cargo, clippy, rustfmt), with git and python3. A run
# without `--fast` checks these first (`tooling/check-gate-prerequisites.sh`)
# and fails before any step, naming what is missing. Everything else is
# optional, and the step that needs it says so when it skips.
#
# Fast mode (`bash tooling/ci.sh --fast`; only the flag selects it, so no
# variable left in an environment turns `bash tooling/ci.sh`, the gate, into
# its cheap part with exit 0) runs the cheap section, which is everything above the line marked
# "fast mode stops here", and then stops with a summary that lists every step
# it did not run. Seven slow case runners in that section, which hold tooling a
# change rarely touches (the workflow checker's, the container regeneration's,
# the lockfile check's, and the assurance manifest, receipts, evidence pack and
# ledger receipt ones),
# are marked `deep_only`: fast mode runs them only with `--deep` (or
# FAST_DEEP=1) and otherwise lists them as not run. A run without --fast runs
# them always. A step above the line that only the full gate runs (the
# prerequisite check) is marked `full_only`: fast mode never runs it and always
# lists it as not run. It is not the gate and says so; `tooling/fast.sh` is the
# command a developer runs, which adds the diff-scoped Rust and Lean checks to
# it. The list of steps a fast run did not run is read from this file's own
# text (`--fast-not-run` prints it and runs nothing), so a step added below the
# line is listed without anyone editing a second list, and a step added above
# it is run by fast mode without anyone editing one (or, marked `deep_only` or
# `full_only`, listed as not run). With neither switch this
# script behaves as it always has.
#
# How a run ends. A full run's last line is `ci: all checks green`, printed after the last step and nowhere
# else, so a run that stopped part way does not print it. It does not say that every step ran: a step whose
# optional tool is absent prints a `skipping` line and the run goes on, and so does the no-sorry step without
# the translation's Mathlib cache. `--fast` ends on `== fast mode: the cheap section passed ==` and the list of
# what it did not run, which is not the gate's line. The exit status agrees with the last line on macOS
# /bin/bash 3.2 too, where a shell-fatal error with the EXIT trap below set would otherwise exit 0 (the
# exit-status guard under `set -euo pipefail`).
set -euo pipefail
# Exit-status guard. With an EXIT trap set, macOS /bin/bash 3.2 and /bin/sh exit 0 when a shell-fatal error
# (an unset variable under -u, ${x:?}, a missing sourced file) stops a `set -e` script, so the trap refuses a
# run that reached neither `finished=yes` nor done_ok. Cases: tooling/tests/run-exit-trap-status-cases.sh.
finished=no
done_ok() { finished=yes; exit 0; }
exit_guard() {  # <status the EXIT trap began with>
  if [ "$1" -eq 0 ] && [ "$finished" != yes ]; then
    echo "$0: stopped before its end with status 0 (a shell-fatal error, a signal, or exit 0 without done_ok); not a pass" >&2
    exit 1
  fi
  exit "$1"
}
self="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"

fast=0
deep=0
for arg in "$@"; do
  case "$arg" in
    --fast) fast=1 ;;
    --fast-not-run) fast=2 ;;
    --deep) deep=1 ;;
  esac
done
if [ "${FAST_DEEP:-}" = "1" ]; then
  deep=1
fi

# The steps below the stop line, by their headings, read from this file; the steps above it that only the
# full gate runs (`full_only`); and without --deep, also the case runners above it that only `deep_only` runs
# (a `deep_only` or `full_only` call is found at any indentation, inside an `if` too; a heading below the line
# must be an `echo "== ... =="` line to be listed).
fast_not_run() {
  sed -n '1,/^# ---- fast mode stops here/p' "$self" \
    | sed -n 's/^[[:space:]]*full_only \(.*\)$/  \1 (fast mode never runs it; the full gate does)/p'
  sed -n '/^# ---- fast mode stops here/,$p' "$self" \
    | sed -n 's/^ *echo "== \(.*\) ==".*$/  \1/p' | sed 's/ (\$msrv)//'
  if [ "$deep" -eq 0 ]; then
    sed -n '1,/^# ---- fast mode stops here/p' "$self" \
      | sed -n 's/^[[:space:]]*deep_only \(.*\)$/  \1 (fast mode runs it only with --deep)/p'
  fi
}
if [ "$fast" -eq 2 ]; then
  fast_not_run
  exit 0
fi

# A slow case runner of tooling a change rarely touches: fast mode runs it only with --deep and
# otherwise names it (the summary lists it as not run); a run without --fast always runs it.
deep_only() {
  if [ "$fast" -eq 1 ] && [ "$deep" -eq 0 ]; then
    echo "fast mode: not running $* (only with --deep)"
    return 0
  fi
  "$@"
}

# A step above the stop line that only the full gate runs: fast mode never runs it, says so, and lists it as not
# run (fast_not_run reads these calls from this file's text, as it reads the deep_only ones).
full_only() {
  if [ "$fast" -ne 0 ]; then
    echo "fast mode: not running $* (only the full gate does)"
    return 0
  fi
  "$@"
}

# The full gate's tools, before anything runs: a missing one fails here, named, with how to provide it, rather
# than hours later or as a skip (the lockfile check skips without cargo, which only the reduced fast mode may
# do). Fast mode is the reduced check and does not require them.
full_only bash tooling/check-gate-prerequisites.sh "the full gate (tooling/ci.sh)" git python3 cargo cargo-fmt cargo-clippy lake

# Cross-file only: a workflow cannot check its own parseability, because a file
# that does not parse runs nothing. In CI this catches the *other* workflow
# files breaking; the pre-push hook in `.githooks/`, once enabled as
# CONTRIBUTING.md describes, catches all of them before they leave the machine.
echo "== Workflows parse =="
bash tooling/check-workflows.sh
# And the checker is held to its own cases, passing and refused, so a rule
# loosened by mistake fails this gate rather than the next reader.
deep_only bash tooling/tests/run-check-workflows-cases.sh

# The parts of no-sorry.sh cover its phases once each, and the workflow's matrix runs exactly the parts of the
# parts file (a part named in one and not the other, or a phase in no part or two, fails here and not after the
# hosted run). Its cases run in run-gate-controls.sh. Needs PyYAML, as the checker above does; runs no Lean.
echo "== The parts of no-sorry.sh cover its phases once, and the workflow runs them =="
python3 tooling/check-no-sorry-parts-coverage.py

# The regeneration script's comparison and --check verdict, held by their control with a stub
# docker and no toolchain. Hosted CI runs it in the checks job through run-gate-controls.sh; it
# runs here too so that a Mac, where its copy step once failed under BSD tar, is a regression check.
deep_only bash tooling/tests/run-regenerate-in-container-cases.sh

# YAML parsing and the repository-specific checks above deliberately do not
# parse GitHub expressions. The pinned actionlint release covers that grammar
# and workflow schema surface; its case runner proves this gate sees a malformed
# expression that the narrower checker accepts.
echo "== Workflow expressions and schema are valid =="
actionlint_dir="$(mktemp -d)"
cleanup_actionlint() { rm -rf "$actionlint_dir"; }
trap 'exit_guard_rc=$?; set +e; cleanup_actionlint; exit_guard "$exit_guard_rc"' EXIT
bash tooling/install-actionlint.sh "$actionlint_dir"
ACTIONLINT_BIN="$actionlint_dir/actionlint" bash tooling/check-actionlint.sh
ACTIONLINT_BIN="$actionlint_dir/actionlint" bash tooling/tests/run-check-actionlint-cases.sh

# The assembly gate allow-list must match a whole Rust identifier component;
# a helper whose longer name merely contains an allowed word must stay red.
bash tooling/tests/run-check-constant-time-asm-cases.sh

# The fast local check, `tooling/fast.sh`: its selection of steps from a diff, its failure and skip
# rules, and this script's own fast mode (the cheap steps run, none of the heavy ones). It runs
# stubs, so it needs no toolchain, and it is a cheap step: fast mode runs it too. Hosted CI runs it
# in the checks job through run-gate-controls.sh.
bash tooling/tests/run-check-fast-cases.sh

# The preflight of every lifecycle proof module (a section and a negatives script for each, the
# not-shown lists, the controls' mechanism, the counts in the prose, markers, plan identifiers, planning
# paths and attribution in the modules' own text) against the baseline of findings known when it was
# introduced, for its errors only (a warning is printed and does not fail). Against origin/main's
# baseline: a stale key fails, and a key added since must occur and carry its own reason of a stated
# shape. Without --base and without a term list it does not scan other added lines, commit messages or
# private terms; run it with those before handing a module over. It reads the tree and runs no Lean.
# Hosted CI runs the same command as step checks_42 of the checks job.
echo "== Lifecycle proof modules pass the preflight (errors only) =="
python3 tooling/check-proof-module-preflight.py --all --baseline tooling/proof-module-preflight-baseline.json \
  --baseline-base origin/main

# Every commit this branch adds on top of origin/main is signed off by its
# author (CONTRIBUTING.md, Developer Certificate of Origin). In CI the
# `sign-off` job runs the same script against the pull request's base branch.
echo "== Commits on top of origin/main are signed off =="
bash tooling/check-signoff.sh origin/main

# The property: nothing durable moves on a message before its authenticator
# verifies. This does not detect a violation directly; it detects the shape
# that carries one and requires an argument on file for each instance.
echo "== Every receive path is registered =="
python3 tooling/check_authentication_boundary.py

# Costs nothing, needs no Aeneas, and catches at authoring time a hand-written
# proof naming a generated constant, which becomes `sorry` the day the
# translator renumbers it. See the script.
echo "== Proof hygiene: no generated names in hand-written proofs =="
bash tooling/check-proof-hygiene.sh
echo "== No unresolved merge-conflict markers =="
bash tooling/check-conflict-markers.sh

# Every Cargo.lock in the tree (found with git, so a new workspace is read without editing a list) is the
# lockfile its manifests resolve to: `cargo metadata --locked --offline` in its directory. The Rust steps
# below build two of the workspaces; on 2026-10-23 a manifest change left the vectors runner's and the fuzz
# workspace's lockfiles stale and only the hosted `--locked` clippy run saw it. It reads the local cargo
# cache and fetches nothing, so a lockfile the cache cannot resolve is skipped with a line saying so (and
# recorded in FAST_SKIP_LOG for tooling/fast.sh); with GITHUB_ACTIONS set that is a failure. Its cases run
# real cargo against throwaway workspaces with an empty cache. A full run of this script prints no aggregate of
# skips: a skipped lockfile is only the lines the step prints, and the final green line does not by itself
# mean the lockfiles were read; tooling/fast.sh lists such a skip under SKIPPED.
echo "== Every Cargo.lock is current with its manifests (offline) =="
bash tooling/check-lockfiles.sh
deep_only bash tooling/tests/run-lockfile-check-cases.sh

# A producer piped into `grep -q` races under pipefail: grep exits at its first match, the producer takes
# SIGPIPE, and the pipeline reports the producer's 141. It failed a Mac run of the case runners above for
# no reason in the code under test. This refuses the shape in every tracked shell script and workflow, and
# the cases hold it to each form it must catch and each safe form it must not.
echo "== No shell script pipes a producer into a quiet grep =="
bash tooling/check-shell-portability.sh
bash tooling/tests/run-check-shell-portability-cases.sh

# On macOS /bin/bash 3.2 and /bin/sh, a `set -e` script stopped by a shell-fatal error (an unset variable under
# -u, ${x:?}, a missing sourced file) while an EXIT trap is set exits 0, so a step above or below could pass
# here after stopping part way; bash 5 and dash keep the status. Every tracked shell script with an EXIT trap
# carries the exit-status guard, and this textual check refuses one that does not, or a trap it cannot read;
# its cases show the guard turning each such abort into a failure under each trap shape, and keeping 0, exit
# codes and cleanups as they were.
echo "== Every script with an EXIT trap keeps the status of an abort =="
bash tooling/tests/run-exit-trap-status-cases.sh

# The Session refinement gives every opaque primitive operation a named,
# reviewed contract.  Pin the operations actually reachable in the generated
# lifecycle translation so a new call cannot inherit a contract by accident.
echo "== The Session primitive boundary surface is classified =="
python3 tooling/check-lifecycle-boundary-surface.py
bash tooling/tests/run-check-lifecycle-boundary-surface-cases.sh

# A numeric precondition of the shape `x + A.max ≤ B.max`, with `A` at least as
# wide as `B` on some target, forces `x` to zero there and describes no state
# that has held anything. One such bound made `receive_no_panic` vacuous on
# 32-bit targets for months while reading as a strong hypothesis. This is a
# tripwire for the forms its docstring lists, not a proof that no bound forces
# its subject to zero, and the docstring also lists what review found it misses.
# PreconditionShapes.lean is excluded, since it states the shape on purpose. The
# cases hold the lint to exact sites, lines and columns.
echo "== The precondition-shape tripwire finds none of the forms it lists =="
python3 tooling/check-precondition-shapes.py
bash tooling/tests/run-check-precondition-shapes-cases.sh

# The three-leaf translation unit is generated from the three leaf crates, and
# a generated crate that has stopped agreeing with its sources is a crate whose
# translation is about code that is no longer there. This regenerates it into a
# temporary directory and diffs; it needs no Charon, no Aeneas and no Lean, so
# it runs here with the other cheap checks rather than beside the translation
# build. `attest.py --check` below is the other half: this says the unit crate
# is what the leaves assemble to, that says the committed translation is the
# one produced from it.
echo "== The three-leaf translation unit is what its leaves assemble to =="
sh tacenta-proofs/scripts/assemble-triple-unit.sh --check
echo "== The Braid-and-erasure translation unit is what its leaves assemble to =="
sh tacenta-proofs/scripts/assemble-braid-unit.sh --check
echo "== The eight-leaf Session translation unit is what its leaves assemble to =="
sh tacenta-proofs/scripts/assemble-session-unit.sh --check

# The unit's copies of the two leaf panic-freedom proofs are generated from
# those proofs, not maintained beside them: the constants differ, so the
# theorems have to exist twice, and this is what stops the second copy drifting
# from the first. Needs no toolchain, so it runs here rather than beside the
# proof build; the build itself is what checks that the copies still prove
# anything.
echo "== The unit's copies of the leaf panic-freedom proofs are the ported originals =="
bash tacenta-proofs/scripts/port-unit-proofs.sh --check
echo "== The Session unit's ratchet proofs are the deterministic second port =="
bash tacenta-proofs/scripts/port-session-unit-proofs.sh --check
echo "== The Session unit's PQXDH proof is the deterministic leaf port =="
bash tacenta-proofs/scripts/port-session-pqxdh-proof.sh --check
bash tacenta-proofs/scripts/port-kdf-proofs.sh --check
echo "== The Session unit's erasure proof is the deterministic leaf port =="
bash tacenta-proofs/scripts/port-session-erasure-proof.sh --check
echo "== The Session unit's Braid proof is the deterministic aggregate port =="
bash tacenta-proofs/scripts/port-session-braid-proof.sh --check
echo "== The Session unit's Braid refinement is the deterministic aggregate port =="
bash tacenta-proofs/scripts/port-session-braid-refinement.sh --check
echo "== The Session unit's ratchet import proofs are the deterministic partial port =="
bash tacenta-proofs/scripts/port-session-ratchet-import-proof.sh --check
echo "== The Session unit's Braid import proof is the deterministic aggregate port =="
bash tacenta-proofs/scripts/port-session-braid-import-proof.sh --check
echo "== The Session unit's Braid preservation proof is the deterministic aggregate port =="
bash tacenta-proofs/scripts/port-session-braid-preserve.sh --check

# Derivation labels are protocol constants, and a codebase that cannot enumerate
# its own is one nobody can review. `tacenta-core/LABELS.md` is the freeze;
# this makes it binding rather than aspirational, and enforces prefix-freedom
# for anything new -- the property distinctness does not give you.
echo "== Derivation labels are registered =="
bash tooling/check-labels.sh
bash tooling/tests/run-check-labels-cases.sh

# The lifecycle negatives scripts check their labels at start-up, but not how
# many controls they have: a control deleted with its label leaves a script
# that starts and passes. The record beside them holds the counts, and the
# gate holds their shared helpers to one text.
echo "== Lifecycle negatives scripts keep their recorded controls =="
python3 tacenta-proofs/scripts/check-negatives-control-counts.py
bash tooling/tests/run-check-negatives-control-counts-cases.sh

# The requirements, assumptions and limitations are an assurance ledger, not
# loose prose. This keeps their IDs and direct dependency lists aligned while
# the deeper claim/vector/test index is built.
echo "== Security-property traceability is consistent =="
python3 tooling/check-traceability.py
bash tooling/tests/run-check-traceability-cases.sh

# The runners parse vectors with serde, which ignores what it does not know;
# the schemas are stricter, and this is what makes them binding.
echo "== Vector files validate against their schemas =="
python3 tooling/check-vectors.py
bash tooling/tests/run-check-vectors-cases.sh
python3 tooling/check-session-operation-traces.py
bash tooling/tests/run-check-session-operation-traces-cases.sh
deep_only bash tooling/tests/run-build-assurance-manifest-cases.sh
deep_only bash tooling/tests/run-collect-assurance-receipts-cases.sh
bash tooling/tests/run-check-signoff-cases.sh
deep_only bash tooling/tests/run-build-evidence-pack-cases.sh
deep_only bash tooling/tests/run-check-ledger-review-receipt-cases.sh

# A second reader of the same vectors. At run time it reads the vectors and
# imports nothing from tacenta-core or tacenta-model (ADR-0006). Passes 2 to 7
# wrote it, and passes 12 to 14 extended it, from tacenta-spec and the vectors,
# on their own self-reported isolation records, which from pass 3 on also name
# context in view (its README, Isolation, says what they show); other
# maintenance, including the real-primitive session handler, was done in this
# repository with the implementation in view (its README, Provenance, says
# which). What it cannot reproduce, or a refusal the specification states that
# it cannot confirm, is a question about the specification, not about this
# runner. The sweep corrupts every byte it says it checks and requires it to
# notice.
echo "== Specification-only, project-controlled reader: the vectors, and the specification's rules =="
python3 tacenta-test-vectors/runners/independent/reader/run.py | tail -n 22
python3 tacenta-test-vectors/runners/independent/reader/test_skip_allowlist.py
python3 tacenta-test-vectors/runners/independent/reader/test_session_e2e_sweep.py
python3 tacenta-test-vectors/runners/independent/session-operation-reader.py

if [ "$fast" -eq 1 ]; then
  echo "== fast mode: the cheap section passed =="
  echo "fast mode: not run (the steps below this point in tooling/ci.sh):"
  fast_not_run
  echo "fast mode: this is not the gate. Only a run without --fast ends on the gate's own green line."
  done_ok
fi
# ---- fast mode stops here: everything below is the part that is not cheap ----

echo "== Lean: build the model =="

( cd tacenta-model && lake build )

echo "== Lean: proofs build and use no sorry =="
( cd tacenta-proofs && ./scripts/verify.sh )

# The attestation gate. The claim ledger and the attestation manifests are
# checked against the proofs rather than maintained beside them, because a
# document maintained by hand can describe a state the repository has left.
echo "== Claims and attestations cover what ships =="
python3 tacenta-proofs/scripts/attest.py --check
bash tacenta-proofs/scripts/check-attest-negatives.sh

echo "== Vectors are current with the model =="
bash tooling/check-vectors-current.sh

# "Property tests", not "fuzz". `tests/fuzz.rs` drives the decoders with
# proptest, which is property-based and not coverage-guided; the
# coverage-guided fuzzing is the smoke run below and the nightly workflow, and
# the label here should not imply otherwise.
echo "== Rust: every crate (fmt, clippy, test, property tests) =="
export PROPTEST_CASES="${PROPTEST_CASES:-2048}"
# The differential harness (ADR-0008, practice 9) runs generated operation
# sequences through `tacenta-model` and `tacenta-core` and compares the
# outcomes, the refusals and the persisted bytes. It lives in the vector
# runner's test suite below and drives the model through `lake exe difftest`,
# which the model build above has just produced. This makes a missing binary a
# failure there rather than a skip: a gate that cannot run must not report
# green. A developer running `cargo test` in that crate without a Lean
# toolchain still gets the skip, and the test says how to build it.
export TACENTA_DIFFTEST_REQUIRED=1
# `--locked` everywhere. Without it a manifest edit that lands without its
# lockfile, or a runner toolchain that resolves differently, lets Cargo
# rewrite `Cargo.lock` in place and run against a dependency graph nobody
# reviewed.
for crate in \
  tacenta-core \
  tacenta-test-vectors/runners/rust \
  tacenta-test-vectors/compatibility/adapters/tacenta
do
  if [ ! -d "$crate" ]; then
    echo "-- $crate -- not present in this tree, skipping"
    continue
  fi
  echo "-- $crate --"
  (
    cd "$crate"
    cargo fmt --check
    cargo clippy --locked --workspace --all-targets --quiet -- -D warnings
    cargo test --locked --workspace --quiet
  )
done

# The minimum supported Rust version still compiles the workspace: the
# `rust-version` every manifest names, and the version the workflow's `msrv`
# job installs. A check, not a test run (the tests ran on stable above); it
# exists so a use of newer syntax or a newer standard-library feature is
# caught before it reaches a consumer holding the version the manifests
# promise. Skips locally when the toolchain is absent and fails in CI, the
# rule the advisory audit below follows.
msrv=1.87
echo "== Rust: the workspace compiles on the minimum supported version ($msrv) =="
# The installed list is captured before the test: `rustup ... | grep -q` races under pipefail (grep
# exits at its first match and rustup takes SIGPIPE), which `tooling/check-shell-portability.sh` refuses.
toolchains="$(rustup toolchain list 2>/dev/null || true)"
if grep -q "^${msrv//./\\.}" <<<"$toolchains"; then
  (cd tacenta-core && cargo "+$msrv" check --locked --workspace --all-targets)
elif [ "${GITHUB_ACTIONS:-}" = "true" ]; then
  echo "ci: no $msrv toolchain on the runner; install it with 'rustup toolchain install $msrv'" >&2
  exit 1
else
  echo "ci: no $msrv toolchain, skipping the MSRV check (rustup toolchain install $msrv)"
fi

# The two hand-written constant-time functions -- the Braid's `mac_eq` and
# XEdDSA's `calculate_key_pair` -- compile to straight-line code: the release
# assembly is read and any conditional branch beyond `mac_eq`'s public length
# compare fails, as does a symbol that was inlined away. The timing harness
# cannot see either function (`tests/timing.rs` says why at its floors); this
# is the instrument for them. The host target is always read; each Linux
# target the machine has installed is read too, a missing one is skipped with
# a line saying so, and in CI, where the workflow installs the aarch64 target
# beside its x86_64 host, a run missing either Linux target fails. The script
# builds with `--emit=asm`, which needs no linker, so a target needs only its
# `rust-std` (`rustup target add <target>`). The key derivation's half builds
# `tacenta-kdf` alone with the toolchain `tooling/ct-baselines/rust-toolchain.txt`
# names and compares its inventory with the reviewed baselines; without that
# toolchain it is skipped here with a line saying so, and fails in CI.
echo "== Rust: the two constant-time functions compile to straight-line code, and the key derivation's compiled code matches its reviewed inventory =="
bash tooling/check-constant-time-asm.sh

# Known advisories against the dependency graph. Fails on a vulnerability;
# warnings (unmaintained, yanked) are printed and do not fail, because those
# present today sit in transitive build-time dependencies and are not fixable
# here. Skips locally when the tool is absent and fails in CI, the rule the
# MSRV and 32-bit checks follow.
#
# One advisory is ignored, in `.cargo/audit.toml` at the root: RUSTSEC-2026-0620 against curve25519-dalek,
# whose affected backend the 4.0.0 to 4.1.3 line compiles only with a nightly compiler. The step before the
# audit checks the conditions that exception was written under (the ignore list is exactly that id, the locked
# version is in that range, `rust-toolchain.toml` at the root names stable, nothing forces the backend or names
# nightly outside the listed files, nothing here builds a release) and fails closed; it needs git and python3 only, so it runs whether or not `cargo-audit`
# is installed. What it cannot see is in `tacenta-core/DEPENDENCY-ADVISORIES.md`.
echo "== Rust: the conditions of the accepted advisory exception hold =="
python3 tooling/check-advisory-exceptions.py
echo "== Rust: dependency advisories (cargo audit) =="
if command -v cargo-audit >/dev/null 2>&1; then
  # From the root, where `cargo audit` finds `.cargo/audit.toml`; it does not look in a parent directory. The
  # configuration is not under `tacenta-core/.cargo/` because that directory is a hashed input of the translation.
  cargo audit --file tacenta-core/Cargo.lock
elif [ "${GITHUB_ACTIONS:-}" = "true" ]; then
  echo "ci: cargo-audit is not installed on the runner; install it with 'cargo install cargo-audit --locked'" >&2
  exit 1
else
  echo "ci: cargo-audit not installed, skipping the advisory check (cargo install cargo-audit --locked)"
fi

# The decoders read attacker-controlled lengths and cast them to `usize`, which
# is a different width here than on a phone. That arithmetic is guarded
# against overflow at 32 bits, so keep the target compiling: a guard that
# stops being built is a guard that stops being checked.
#
# This is a compile check, not a run. Nothing here executes 32-bit code, and the
# overflow guard is covered at every width by
# `a_length_that_cannot_be_added_is_refused_rather_than_wrapping`, which is why
# that test goes at the helper rather than through a decoder.
# The harness runs against the Tacenta adapter on both sides, which proves the
# harness works and nothing about interoperability. The report it writes says so
# in those words. It is here so the scenarios stay exercised.
# The harness and its adapters are not part of this public tree; the step
# skips, and says so, when they are absent.
echo "== Interoperability harness (self-run: exercises the harness only) =="
if [ -d tacenta-test-vectors/compatibility/harness ] \
  && [ -d tacenta-test-vectors/compatibility/adapters/tacenta ]; then
  (
    cd tacenta-test-vectors/compatibility/adapters/tacenta
    cargo build --locked --quiet --bin tacenta-adapter-rpc
  )
  adapter="$PWD/tacenta-test-vectors/compatibility/adapters/tacenta/target/debug/tacenta-adapter-rpc"
  (
    cd tacenta-test-vectors/compatibility/harness
    cargo run --locked --quiet --bin interop-harness -- \
      --a "$adapter" --b "$adapter" \
      --a-label "tacenta 0.0.0" --b-label "tacenta 0.0.0" \
      --out ../reports --transcripts ../transcripts
  )
else
  echo "ci: interoperability harness not present in this tree, skipping"
fi

# The fuzzing gate. A regression gate rather than a search: each target
# replays its committed corpus and fuzzes briefly. The search is the private
# nightly fuzz workflow, which is where a growing corpus lives.
#
# Skipped rather than failed when the tooling is absent, because this gate has
# to stay runnable on a plain stable toolchain. A runner that skips says so.
echo "== Coverage-guided fuzzing (smoke) =="
# **Both halves, not one.** The script this calls needs `cargo-fuzz` and a
# nightly toolchain, and says so in its own header. `cargo-fuzz` can be
# installed on a runner without nightly becoming the default, and then
# `cargo fuzz` fails on `error: the option 'Z' is only accepted on the nightly
# compiler`. A guard that tests one of two preconditions is not a guard.
if ! command -v cargo-fuzz >/dev/null 2>&1; then
  echo "ci: cargo-fuzz not installed, skipping the fuzz smoke run"
  echo "ci: install with 'cargo install cargo-fuzz' (needs a nightly toolchain)"
elif ! grep -q '^nightly' <<<"$(rustup toolchain list 2>/dev/null || true)"; then
  echo "ci: no nightly toolchain, skipping the fuzz smoke run"
  echo "ci: install one with 'rustup toolchain install nightly'"
else
  bash tooling/fuzz-smoke.sh
fi

echo "== Rust: the 32-bit target still compiles =="
if grep -q '^armv7-linux-androideabi$' <<<"$(rustup target list --installed 2>/dev/null || true)"; then
  (cd tacenta-core && cargo check --locked --workspace --target armv7-linux-androideabi)
elif [ "${GITHUB_ACTIONS:-}" = "true" ]; then
  echo "ci: armv7-linux-androideabi is not installed on the runner; install it with 'rustup target add armv7-linux-androideabi'" >&2
  exit 1
else
  echo "ci: armv7-linux-androideabi not installed, skipping the 32-bit check (rustup target add armv7-linux-androideabi)"
fi

# The heavy build, last so that everything cheaper has already reported: the
# committed Rust-to-Lean translation with its T1/T3 proofs, and the model and
# its property theorems again, each built and scanned for incomplete
# declarations by `no-sorry.sh`. Aeneas's Lean library brings Mathlib, which
# `lake exe cache get` fetches prebuilt; without it `lake build` would
# compile Mathlib from source, which is hours, so the step skips when the
# translation's Mathlib cache has not been fetched and says how to fetch it.
# The test is for a built artefact (`Mathlib.olean`), not the package
# directory: `lake` creates the directory on its first attempt, so it exists
# after an aborted build too, and a run that then tried `no-sorry.sh` would
# start the hours-long compile the skip is there to avoid. The workflow's
# `translation` job fetches the cache and always runs this.
echo "== Lean: the translation and its proofs use no sorry (needs the Mathlib cache) =="
if [ -f tacenta-proofs/translation/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  bash tacenta-proofs/scripts/no-sorry.sh
else
  echo "ci: the translation's Mathlib cache is not fetched, skipping no-sorry.sh"
  echo "ci: fetch it with '(cd tacenta-proofs/translation && lake exe cache get)'"
fi

echo "ci: all checks green"
finished=yes

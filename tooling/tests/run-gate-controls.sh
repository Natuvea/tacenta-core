#!/usr/bin/env bash
# Run the negative controls for gates that had none, in one CI step:
#
#   run-source-gate-cases.sh     conflict markers, proof hygiene, the authentication-boundary registry
#   run-proof-script-cases.sh    no-sorry.sh, verify.sh, check-translation-coverage.sh (stubbed Lean)
#   run-lean-code-differential-cases.sh  attest.py's Lean stripper against the character loop it replaced
#   run-build-evidence-pack-build-cases.sh  the build direction of the evidence-pack builder
#   run-install-script-cases.sh  the digest and revision checks of the elan, actionlint and Lake installers
#   check-generation-negatives.sh  the --check mode of the eleven assemble and port scripts
#   run-check-shell-portability-cases.sh  the shell-portability gate: each form of a producer piped into a quiet grep, and the safe forms beside them
#   run-exit-trap-status-cases.sh  the exit-status guard of the scripts with an EXIT trap, under each trap shape and
#                                  shell-fatal error, and the textual tree check that every such script has it
#   run-lockfile-check-cases.sh  the offline lockfile check (check-lockfiles.sh), a step of tooling/ci.sh only: stale,
#                                  missing and broken manifests refused by directory, a new directory found, a
#                                  missing cache or cargo a skip locally and a failure in CI; it runs the real cargo
#                                  (the hosted image has it) with an empty cargo home, and fails without cargo
#   run-advisory-exceptions-cases.sh  the conditions of the one ignored advisory (check-advisory-exceptions.py, a step
#                                  of tooling/ci.sh and of the workflow's audit job): this tree accepted, and a copy of its build files with a
#                                  changed ignore list, a curve25519-dalek outside its range, a forced backend, a
#                                  nightly toolchain in an unlisted file or a release build refused, each for its
#                                  own reason; a tree that cannot be read fails closed
#   run-regenerate-in-container-cases.sh  the comparison and the --check verdict of regenerate-in-container.sh, with a stub docker
#   run-attest-negatives-shard-cases.sh  the sharding of check-attest-negatives.sh: a slice that is skipped, run
#                                  twice or lost, a shard that fails or is killed, and the seam that cannot reach CI
#   run-attest-negatives-slice-cases.sh  the slices of that run in CI and their combiner: a slice missing, repeated,
#                                  relabelled, of another commit or script, cut short, or with shards that do not add up
#   run-no-sorry-parts-cases.sh  the parts of no-sorry.sh in CI and their combiner: a part missing, repeated,
#                                  relabelled, of another commit, tree, script or cache, failed, or with a phase in
#                                  no part or two; the dispatcher's slices; the committed parts file against the script
#   run-check-no-sorry-parts-coverage-cases.sh  the check that the parts cover the phases of no-sorry.sh once and that the
#                                  workflow's matrix runs exactly the parts: a phase in no part or two, a slice missing or
#                                  twice, a part named in the workflow with none in the script and the reverse, an
#                                  expression of another shape, an unreadable file
#   run-check-fast-cases.sh      the fast local check (tooling/fast.sh, its selection in fast-plan.py, ci.sh --fast and the
#                                  opt-in FAST_PRE_PUSH mode of the pre-push hook), on stub tools
#   run-gate-inventory-cases.sh and run-mutate-gates-cases.sh  the inventory generator and the mutation harness
#   run-reflow-shared-lists-cases.sh, reflow-shared-lists.py --check  the lists every new proof module edits are
#                                  one entry per line (a packed list refused, the rewrite keeps every entry)
#   run-new-lifecycle-module-cases.sh  the module scaffold and pin generator: refused anchors, the files and lines
#                                  a scaffold writes, the pins step's lists and count, with no Lean
#   run-regenerate-statement-pins-cases.sh  the statement-pin regenerator, on a stub Lean: options and rewrite,
#                                  refusals with the module left as it was
#   run-check-proof-module-preflight-cases.sh  the preflight of a lifecycle module (not-shown lists, the controls'
#                                  mechanism, counts in the prose, terms kept out of the text) against planted
#                                  faults; the preflight of every module against its baseline is step checks_42
#   run-check-merge-exactness-cases.sh, run-regenerate-generated-cases.sh  the merge-exactness check and the
#                                  regeneration of generated files after a merge
#   run-check-landing-cases.sh, check-landing.sh  the additions of the tooling change survive a merge or a rebase
#   gate-inventory.py --check    the inventory of gates and controls is current and every CI step has a row
#
# Before any of them, check-gate-prerequisites.sh requires git, python3 and a runnable cargo, and fails naming
# what is missing. To run them locally in a clean environment, keep cargo on PATH, for example:
#
#   env -i HOME="$HOME" PATH="$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin" bash tooling/tests/run-gate-controls.sh
#
# (with an empty HOME the rustup proxies find no toolchain; put the toolchain's own bin directory on PATH instead).
#
# All of them run through with-no-git-identity.sh: no global or system git configuration, no identity in the
# environment and none guessed from the account, as on the hosted runner, so a fixture that commits must give
# its own identity (one that did not passed here and failed there).
#
# Each runner plants its changes in a disposable worktree of the commit under test (the lean-code one
# only reads the tree, and the lockfile one builds throwaway workspaces) and needs no Lean toolchain. They are run one after another; the first failure stops the run. The shard runner runs
# check-attest-negatives.sh itself on a few of its cases, with the real attest.py, so it and the slice runner
# are the ones that take a minute or more.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"

# The hosted runner has no git identity and no global git configuration; this machine may have both. Run every
# control as the runner would, so a fixture that commits without its own identity fails here too.
if [ "${GATE_NO_GIT_IDENTITY:-}" != 1 ]; then
  exec bash "$here/with-no-git-identity.sh" bash "$0" "$@"
fi

# The tools the controls need, before anything else runs (once, in the re-executed process): the lockfile
# check's cases run the real cargo, so a machine without a runnable cargo fails here, naming it, and not at the
# last runner. There is no reduced form of this script; `tooling/fast.sh` is the reduced local check and says it
# is not the gate.
bash "$root/tooling/check-gate-prerequisites.sh" "the gate controls (run-gate-controls.sh)" git python3 cargo

if ident="$(git -C "$root" var GIT_COMMITTER_IDENT 2>/dev/null)"; then
  echo "run-gate-controls: git resolves an identity here ($ident); the hosted runner has none" >&2
  exit 1
fi
# The hosted runner's Python writes bytecode next to the source; a control that imports a script of the checkout
# would leave a __pycache__ there. The checkout must be as it was when the controls end (checked at the end).
unset PYTHONDONTWRITEBYTECODE
tree_before="$(git -C "$root" status --porcelain --untracked-files=all)"
# A seam for the mutation harness: stop after the check above, which is all a change to these lines can break.
if [ "${GATE_CONTROLS_PROBE_ONLY:-}" = 1 ]; then
  echo "run-gate-controls: no git identity here, as on the hosted runner"
  exit 0
fi

bash "$here/run-source-gate-cases.sh"
bash "$here/run-proof-script-cases.sh"
bash "$here/run-lean-constructs-cases.sh"
bash "$here/run-lean-code-differential-cases.sh"
bash "$here/run-check-refuted-records-cases.sh"
bash "$here/run-install-script-cases.sh"
bash "$here/run-build-evidence-pack-build-cases.sh"
bash "$root/tacenta-proofs/scripts/check-generation-negatives.sh"
bash "$here/run-attest-negatives-shard-cases.sh"
bash "$here/run-attest-negatives-slice-cases.sh"
bash "$here/run-no-sorry-parts-cases.sh"
bash "$here/run-check-no-sorry-parts-coverage-cases.sh"
bash "$here/run-check-fast-cases.sh"
bash "$here/run-gate-inventory-cases.sh"
bash "$here/run-mutate-gates-cases.sh"
bash "$here/run-regenerate-in-container-cases.sh"
bash "$here/run-reflow-shared-lists-cases.sh"
python3 "$root/tooling/reflow-shared-lists.py" --check
bash "$here/run-new-lifecycle-module-cases.sh"
bash "$here/run-regenerate-statement-pins-cases.sh"
bash "$here/run-check-proof-module-preflight-cases.sh"
bash "$here/run-check-merge-exactness-cases.sh"
bash "$here/run-regenerate-generated-cases.sh"
bash "$here/run-check-landing-cases.sh"
bash "$root/tooling/check-landing.sh"
bash "$here/run-check-shell-portability-cases.sh"
bash "$here/run-exit-trap-status-cases.sh"
bash "$here/run-lockfile-check-cases.sh"
bash "$here/run-advisory-exceptions-cases.sh"
python3 "$root/tooling/gate-inventory.py" --check
tree_after="$(git -C "$root" status --porcelain --untracked-files=all)"
if [ "$tree_after" != "$tree_before" ]; then
  echo "WRONG  run-gate-controls: the controls changed the checkout (a file written or left behind):" >&2
  diff <(printf '%s\n' "$tree_before") <(printf '%s\n' "$tree_after") >&2 || true
  exit 1
fi
echo "run-gate-controls: the checkout is as it was before the controls ran"

#!/usr/bin/env bash
# Negative control for `tooling/check-advisory-exceptions.py`: the conditions under which RUSTSEC-2026-0620 is
# ignored by `cargo audit` are re-established on every run, and a tree where one no longer holds is refused for
# that reason, never accepted and never refused for another.
#
# The cases run the gate as it stands in this tree, twice over: once on the tree itself, and then on a copy of
# the tree's build files, lockfiles and audit configuration in a throwaway git repository, with one thing planted
# per case. The copy is made from what git lists here (tracked, or new and not ignored), so the cases read the
# real workflow, the real scripts and the real lockfiles, not fixtures written to pass. Nothing is built and
# nothing is fetched; the cases need git and python3, and fail without them.
#
# Accepted:
#   tree                  this tree
#   unmodified            the copy, reading as many build files as the tree
#   comment-only          a new script that names a nightly toolchain only in a comment (comments are not read)
#   numbered-toolchain-file  beside the root `rust-toolchain.toml`, a `tacenta-core/rust-toolchain` naming a numbered release
#   dalek-4.0.0           curve25519-dalek at the low end of the range
#
# Refused, exit 1, each for its own reason:
#   added-ignore          a second id in the ignore list
#   replaced-ignore       another id in place of the reviewed one
#   empty-ignore          an empty ignore list (the exception is gone and the script still lists it)
#   second-audit-config   an `audit.toml` in `tacenta-core/.cargo`, where `cargo audit` run from there would read it
#   audit-ignore-flag     `cargo audit --ignore ...` in a script
#   dalek-4.2.0           curve25519-dalek 4.2.0 in the audited lockfile
#   dalek-5.1.0           the fixed version there (the exception must go)
#   dalek-prerelease      4.1.3 with a pre-release suffix (not a version of the range)
#   dalek-two-versions    two versions in the audited lockfile
#   dalek-absent          none in the audited lockfile
#   fuzz-lockfile-dalek   5.1.0 in the fuzz workspace's lockfile only
#   dalek-git-source      the audited lockfile's curve25519-dalek from a git repository, version unchanged
#   dalek-path-source     the same with no source line, as a path patch writes it
#   patch-manifest        `[patch.crates-io]` naming curve25519-dalek in `tacenta-core/Cargo.toml`
#   patch-table-header    `[patch.crates-io.curve25519-dalek]` in `tacenta-core/Cargo.toml`
#   patch-cargo-config    the same patch in `tacenta-core/.cargo/config.toml`
#   replace-manifest      `[replace]` naming curve25519-dalek in `tacenta-core/Cargo.toml`
#   patch-quoted-header   `["patch".crates-io]` naming it in a workspace member's manifest
#   forced-backend        `--cfg curve25519_dalek_backend="simd"` in `tacenta-core/.cargo/config.toml`
#   forced-backend-old-name  the same in `tacenta-core/.cargo/config`, the name cargo also reads
#   nightly-cfg           `--cfg nightly` in `tacenta-core/.cargo/config.toml`
#   bootstrap-workflow    `RUSTC_BOOTSTRAP: 1` in the workflow
#   bootstrap-new-script  `export RUSTC_BOOTSTRAP=1` in a new, untracked script
#   nightly-new-script    `cargo +nightly test` in a script NIGHTLY_USES does not list
#   nightly-workflow      `toolchain: nightly` in the workflow
#   nightly-stale-entry   a listed script that no longer names nightly
#   missing-toolchain-file  no `rust-toolchain.toml` at the root; and one only in `tacenta-core`, which does not
#                         cover the vectors runner
#   toolchain-file-nightly  the root `rust-toolchain.toml` naming a nightly
#   toolchain-file-beta   the root `rust-toolchain.toml` naming `beta`
#   nested-toolchain-file-nightly  a `tacenta-core/rust-toolchain.toml` naming a nightly under a stable root file
#   old-name-toolchain-file-beta  a `rust-toolchain` at the root naming `beta`, which rustup reads before the .toml
#   publish-crate         `cargo publish` in the workflow
#   publish-release       `gh release create` in the workflow
#   release-build         `cargo build --release` in a script
#
# Not inspected, exit 2 (fail closed):
#   missing-audit-toml    no audit configuration
#   malformed-audit-toml  an ignore list that is not closed
#   audit-toml-extra-key  a second table in the audit configuration
#   missing-lockfile      no `tacenta-core/Cargo.lock`: removed from git's list, and only from the working tree
#   malformed-lockfile    a lockfile with no packages, and one whose package has no version
#   malformed-toolchain-file  the root `rust-toolchain.toml` with no channel
#   not-text              a build file that is not UTF-8
#   no-git                no git on PATH
#   not-a-checkout        the copy without its `.git`
#
# A case that goes wrong prints a line that starts `WRONG  `; the runner runs every case and exits 1 at the end if
# any did.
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

here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
gate=tooling/check-advisory-exceptions.py
work="$(mktemp -d)"
trap 'exit_guard_rc=$?; set +e; rm -rf "$work"; exit_guard "$exit_guard_rc"' EXIT

fail=0
cases=0
wrong() { fail=$((fail + 1)); echo "WRONG  $1: $2" >&2; }

for tool in git python3; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "run-advisory-exceptions-cases: $tool is not on PATH; these cases need it, and a control that cannot run fails" >&2
    exit 1
  fi
done
real_python="$(command -v python3)"

# The copy: every build file, lockfile and audit configuration git lists in this tree.
while IFS= read -r -d '' path; do
  [ -f "$root/$path" ] || continue
  case "$path" in
    *.sh|*.bash|*.yml|*.yaml|*.toml|*.py|*.mk|*Makefile|*Dockerfile|*Cargo.lock|*rust-toolchain*|*.githooks/*|*.cargo/*)
      printf '%s\0' "$path" ;;
  esac
done < <(git -C "$root" -c core.quotePath=false ls-files -z --cached --others --exclude-standard) > "$work/list"
(cd "$root" && tar --null -T "$work/list" -cf "$work/base.tar")

repo="$work/repo"
new_repo() {
  rm -rf "$repo"
  mkdir -p "$repo"
  tar -xf "$work/base.tar" -C "$repo"
  git init -q "$repo"
  # Staged, so that a file a case adds afterwards is new and untracked, which the gate must read too.
  git -C "$repo" add -A
}

audit=".cargo/audit.toml"
lockfile="tacenta-core/Cargo.lock"
workflow=".github/workflows/ci.yml"

# Replace the first line that equals <old> (a whole line) with <new> in a file of the copy; a case whose plant
# does not land is a wrong case, not a pass.
swap_line() {  # case file old new
  local file="$repo/$2"
  if ! grep -qxF -- "$3" "$file"; then
    wrong "$1" "the plant did not land: $2 has no line '$3'"
    return 0
  fi
  # Through the environment: awk -v refuses a value with a newline in it, and two plants have one.
  old="$3" new="$4" awk 'done == 0 && $0 == ENVIRON["old"] { print ENVIRON["new"]; done = 1; next } { print }' \
    "$file" > "$file.planted"
  mv "$file.planted" "$file"
}
# The curve25519-dalek version line of a lockfile of the copy becomes <version>.
dalek_version() {  # case lockfile version
  local file="$repo/$2"
  awk -v v="$3" 'prev == "name = \"curve25519-dalek\"" && /^version = / { print "version = \"" v "\""; prev = $0; hit = 1; next }
                 { print; prev = $0 } END { exit hit ? 0 : 1 }' "$file" > "$file.planted" \
    || wrong "$1" "the plant did not land: $2 has no curve25519-dalek version line"
  mv "$file.planted" "$file"
}

OUT=""
RC=0
run_gate() {  # [directory]
  set +e
  OUT="$(cd "${1:-$repo}" && "$real_python" "$gate" 2>&1)"
  RC=$?
  set -e
}
# The wording of the two reports is the one tooling/mutate-gates.py reads to tell a wrong verdict from wrong words.
has() { cases=$((cases + 1)); grep -qF -- "$2" <<<"$OUT" || { wrong "$1" "missing diagnostic '$2'"; printf '%s\n' "$OUT" >&2; }; }
rc_is() { cases=$((cases + 1)); [ "$RC" -eq "$2" ] || { wrong "$1" "expected exit $2, got $RC"; printf '%s\n' "$OUT" >&2; }; }
accepted() { rc_is "$1" 0; has "$1" "advisory exceptions: every condition holds"; }
refused() {  # case reason
  rc_is "$1" 1
  has "$1" "ERROR: a condition of the advisory exception does not hold: $2"
}
not_inspected() {  # case reason
  rc_is "$1" 2
  has "$1" "ERROR: FAILED CLOSED: the tree could not be inspected: $2"
}

# --- accepted ---------------------------------------------------------------------------------------------------
run_gate "$root"
accepted tree
tree_files="$(grep -F -- 'forced build:' <<<"$OUT" || true)"

new_repo
run_gate
accepted unmodified
# The copy holds every build file the gate reads in the tree: the same count, so the planted cases read the tree.
cases=$((cases + 1))
[ -n "$tree_files" ] && grep -qxF -- "$tree_files" <<<"$OUT" \
  || wrong unmodified "the copy does not read the build files the tree does (tree: '$tree_files')"
has unmodified "lockfiles: $lockfile holds one curve25519-dalek, within 4.0.0 to 4.1.3; 2 other lockfile(s)"
has unmodified "toolchain: rust-toolchain.toml name(s) a stable toolchain"

new_repo
printf '#!/usr/bin/env bash\n# A nightly toolchain is not used here; cargo +nightly would be.\ncargo test --locked\n' > "$repo/tooling/new-step.sh"
run_gate
accepted comment-only

new_repo
printf '1.87\n' > "$repo/tacenta-core/rust-toolchain"
run_gate
accepted numbered-toolchain-file
has numbered-toolchain-file "toolchain: rust-toolchain.toml, tacenta-core/rust-toolchain name(s) a stable toolchain"

new_repo
dalek_version dalek-4.0.0 "$lockfile" 4.0.0
run_gate
accepted dalek-4.0.0

# --- refused: the ignore list -----------------------------------------------------------------------------------
new_repo
swap_line added-ignore "$audit" '    "RUSTSEC-2026-0620",' '    "RUSTSEC-2026-0620",
    "RUSTSEC-2026-0650",'
run_gate
refused added-ignore "$audit ignores RUSTSEC-2026-0620, RUSTSEC-2026-0650; the reviewed exceptions are exactly RUSTSEC-2026-0620"

new_repo
swap_line replaced-ignore "$audit" '    "RUSTSEC-2026-0620",' '    "RUSTSEC-2026-0650",'
run_gate
refused replaced-ignore "$audit ignores RUSTSEC-2026-0650; the reviewed exceptions are exactly"

new_repo
grep -vxF -- '    "RUSTSEC-2026-0620",' "$repo/$audit" > "$repo/$audit.planted"
mv "$repo/$audit.planted" "$repo/$audit"
run_gate
refused empty-ignore "$audit ignores nothing; the reviewed exceptions are exactly"

new_repo
mkdir -p "$repo/tacenta-core/.cargo"
printf '[advisories]\nignore = [\n    "RUSTSEC-2026-0650",\n]\n' > "$repo/tacenta-core/.cargo/audit.toml"
run_gate
refused second-audit-config "a second audit configuration: tacenta-core/.cargo/audit.toml"

new_repo
printf '#!/usr/bin/env bash\ncargo audit --file tacenta-core/Cargo.lock --ignore RUSTSEC-2026-0650\n' > "$repo/tooling/audit-step.sh"
run_gate
refused audit-ignore-flag "tooling/audit-step.sh passes cargo audit an --ignore"

# --- refused: the lockfiles -------------------------------------------------------------------------------------
for version in 4.2.0 5.1.0; do
  new_repo
  dalek_version "dalek-$version" "$lockfile" "$version"
  run_gate
  refused "dalek-$version" "$lockfile holds curve25519-dalek $version, outside 4.0.0 to 4.1.3"
done

new_repo
dalek_version dalek-prerelease "$lockfile" 4.1.3-pre.1
run_gate
refused dalek-prerelease "$lockfile holds curve25519-dalek 4.1.3-pre.1, outside 4.0.0 to 4.1.3"

new_repo
printf '\n[[package]]\nname = "curve25519-dalek"\nversion = "4.1.2"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\n' >> "$repo/$lockfile"
run_gate
refused dalek-two-versions "$lockfile holds 2 versions of curve25519-dalek (4.1.3, 4.1.2); the exception is written for exactly one"

new_repo
swap_line dalek-absent "$lockfile" 'name = "curve25519-dalek"' 'name = "curve25519-other"'
run_gate
refused dalek-absent "$lockfile holds 0 versions of curve25519-dalek (none)"

new_repo
dalek_version fuzz-lockfile-dalek tacenta-core/fuzz/Cargo.lock 5.1.0
run_gate
refused fuzz-lockfile-dalek "tacenta-core/fuzz/Cargo.lock holds curve25519-dalek 5.1.0, outside 4.0.0 to 4.1.3"

for kind in git path; do
  new_repo
  if [ "$kind" = git ]; then
    new_source='source = "git+https://example.invalid/curve25519-dalek?rev=0#0"'
    shown="git+https://example.invalid/curve25519-dalek?rev=0#0"
  else
    new_source='name = "curve25519-dalek"'
    shown="a path (no source line)"
  fi
  # The source line follows the version line of the curve25519-dalek block.
  awk -v s="$new_source" 'inblk && /^source = / { if (s != "name = \"curve25519-dalek\"") print s; inblk = 0; hit = 1; next }
       /^name = "curve25519-dalek"$/ { inblk = 1 } /^\[\[package\]\]/ && !/dalek/ { if (inblk) inblk = 0 } { print }
       END { exit hit ? 0 : 1 }' "$repo/$lockfile" > "$repo/$lockfile.planted" \
    || wrong "dalek-$kind-source" "the plant did not land: no source line after the curve25519-dalek name"
  mv "$repo/$lockfile.planted" "$repo/$lockfile"
  run_gate
  refused "dalek-$kind-source" "$lockfile lists curve25519-dalek 4.1.3 from $shown, not from crates.io"
done

new_repo
printf '\n[patch.crates-io]\ncurve25519-dalek = { git = "https://example.invalid/dalek" }\n' >> "$repo/tacenta-core/Cargo.toml"
run_gate
refused patch-manifest "tacenta-core/Cargo.toml: curve25519-dalek is patched or replaced"

new_repo
printf '\n[patch.crates-io.curve25519-dalek]\npath = "../dalek"\n' >> "$repo/tacenta-core/Cargo.toml"
run_gate
refused patch-table-header "tacenta-core/Cargo.toml: curve25519-dalek is patched or replaced"

new_repo
mkdir -p "$repo/tacenta-core/.cargo"
printf '[patch.crates-io]\ncurve25519-dalek = { path = "../dalek" }\n' > "$repo/tacenta-core/.cargo/config.toml"
run_gate
refused patch-cargo-config "tacenta-core/.cargo/config.toml: curve25519-dalek is patched or replaced"

new_repo
printf '\n["patch".crates-io]\ncurve25519-dalek = { path = "../dalek" }\n' >> "$repo/tacenta-core/boundary/Cargo.toml"
run_gate
refused patch-quoted-header "tacenta-core/boundary/Cargo.toml: curve25519-dalek is patched or replaced"

new_repo
printf '\n[replace]\n"curve25519-dalek:4.1.3" = { path = "../dalek" }\n' >> "$repo/tacenta-core/Cargo.toml"
run_gate
refused replace-manifest "tacenta-core/Cargo.toml: curve25519-dalek is patched or replaced"

# --- refused: a forced build ------------------------------------------------------------------------------------
new_repo
mkdir -p "$repo/tacenta-core/.cargo"
printf '[build]\nrustflags = ["--cfg", "curve25519_dalek_backend=\\"simd\\""]\n' > "$repo/tacenta-core/.cargo/config.toml"
run_gate
refused forced-backend "tacenta-core/.cargo/config.toml: a curve25519-dalek backend is set"

new_repo
mkdir -p "$repo/tacenta-core/.cargo"
printf '[build]\nrustflags = ["--cfg", "curve25519_dalek_backend=\\"simd\\""]\n' > "$repo/tacenta-core/.cargo/config"
run_gate
refused forced-backend-old-name "tacenta-core/.cargo/config: a curve25519-dalek backend is set"

new_repo
mkdir -p "$repo/tacenta-core/.cargo"
printf '[build]\nrustflags = ["--cfg", "nightly"]\n' > "$repo/tacenta-core/.cargo/config.toml"
run_gate
refused nightly-cfg "tacenta-core/.cargo/config.toml: the nightly cfg is passed"

new_repo
swap_line bootstrap-workflow "$workflow" 'env:' 'env:
  RUSTC_BOOTSTRAP: 1'
run_gate
refused bootstrap-workflow "$workflow: RUSTC_BOOTSTRAP is set"

new_repo
printf '#!/usr/bin/env bash\nexport RUSTC_BOOTSTRAP=1\ncargo test --locked\n' > "$repo/tooling/new-step.sh"
run_gate
refused bootstrap-new-script "tooling/new-step.sh: RUSTC_BOOTSTRAP is set"

# --- refused: the toolchain -------------------------------------------------------------------------------------
new_repo
printf '#!/usr/bin/env bash\ncargo +nightly test --locked\n' > "$repo/tooling/new-step.sh"
run_gate
refused nightly-new-script "a nightly toolchain is named in tooling/new-step.sh, which NIGHTLY_USES in this script does not list"

new_repo
swap_line nightly-workflow "$workflow" '          toolchain: stable' '          toolchain: nightly'
run_gate
refused nightly-workflow "a nightly toolchain is named in $workflow, which NIGHTLY_USES in this script does not list"

new_repo
printf '#!/usr/bin/env bash\necho "the interpreter run was retired"\n' > "$repo/tooling/miri.sh"
run_gate
refused nightly-stale-entry "NIGHTLY_USES lists tooling/miri.sh, which is missing or names no nightly toolchain now"

new_repo
rm "$repo/rust-toolchain.toml"
run_gate
refused missing-toolchain-file "rust-toolchain.toml is missing at the root of the checkout"
printf '[toolchain]\nchannel = "stable"\n' > "$repo/tacenta-core/rust-toolchain.toml"
run_gate
refused missing-toolchain-file "rust-toolchain.toml is missing at the root of the checkout"

new_repo
printf '[toolchain]\nchannel = "nightly-2026-07-15"\n' > "$repo/rust-toolchain.toml"
run_gate
refused toolchain-file-nightly "rust-toolchain.toml names the toolchain 'nightly-2026-07-15'"

new_repo
printf '[toolchain]\nchannel = "beta"\n' > "$repo/rust-toolchain.toml"
run_gate
refused toolchain-file-beta "rust-toolchain.toml names the toolchain 'beta'"

new_repo
printf '[toolchain]\nchannel = "nightly-2026-07-15"\n' > "$repo/tacenta-core/rust-toolchain.toml"
run_gate
refused nested-toolchain-file-nightly "tacenta-core/rust-toolchain.toml names the toolchain 'nightly-2026-07-15'"

new_repo
printf 'beta\n' > "$repo/rust-toolchain"
run_gate
refused old-name-toolchain-file-beta "rust-toolchain names the toolchain 'beta'"

# --- refused: a release -----------------------------------------------------------------------------------------
new_repo
swap_line publish-crate "$workflow" '        run: cargo fmt --check' '        run: cargo publish -p tacenta-core'
run_gate
refused publish-crate "$workflow publishes a crate"

new_repo
swap_line publish-release "$workflow" '        run: cargo fmt --check' '        run: gh release create v0.0.1 --generate-notes'
run_gate
refused publish-release "$workflow publishes a release"

new_repo
printf '#!/usr/bin/env bash\ncargo build --locked --release -p tacenta-core\n' > "$repo/tooling/new-step.sh"
run_gate
refused release-build "tooling/new-step.sh makes a release build"

# --- not inspected ----------------------------------------------------------------------------------------------
new_repo
rm "$repo/$audit"
run_gate
not_inspected missing-audit-toml "cannot read $audit"

new_repo
printf '[advisories]\nignore = [\n    "RUSTSEC-2026-0620",\n' > "$repo/$audit"
run_gate
not_inspected malformed-audit-toml "$audit is not one [advisories] table"

new_repo
printf '\n[yanked]\nenabled = false\n' >> "$repo/$audit"
run_gate
not_inspected audit-toml-extra-key "$audit is not one [advisories] table"

new_repo
git -C "$repo" rm -q --cached "$lockfile"
rm "$repo/$lockfile"
run_gate
not_inspected missing-lockfile "git lists no $lockfile: it is the lockfile cargo audit reads"
new_repo
rm "$repo/$lockfile"
run_gate
not_inspected missing-lockfile "cannot read $lockfile"

new_repo
printf 'not a lockfile\n' > "$repo/$lockfile"
run_gate
not_inspected malformed-lockfile "$lockfile lists no packages"
new_repo
printf '\n[[package]]\nname = "curve25519-dalek"\n' >> "$repo/$lockfile"
run_gate
not_inspected malformed-lockfile "$lockfile: a [[package]] block has no name or no version"

new_repo
printf '[toolchain]\ncomponents = ["rustfmt"]\n' > "$repo/rust-toolchain.toml"
run_gate
not_inspected malformed-toolchain-file "rust-toolchain.toml: expected one toolchain name"

new_repo
printf '#!/usr/bin/env bash\necho \377\376\n' > "$repo/tooling/new-step.sh"
run_gate
not_inspected not-text "cannot read tooling/new-step.sh"

new_repo
mkdir "$work/empty-path"
set +e
OUT="$(cd "$repo" && PATH="$work/empty-path" "$real_python" "$gate" 2>&1)"
RC=$?
set -e
not_inspected no-git "cannot run git"

new_repo
rm -rf "$repo/.git"
run_gate
not_inspected not-a-checkout "git could not list the files of"

if [ "$fail" -ne 0 ]; then
  echo "run-advisory-exceptions-cases: $fail check(s) went wrong" >&2
  exit 1
fi
echo "run-advisory-exceptions-cases: $cases checks (this tree and a copy of its build files accepted; a changed ignore list, a second configuration or an --ignore, a curve25519-dalek outside 4.0.0 to 4.1.3 or not exactly one, one from another source or patched, a forced backend, a nightly cfg, RUSTC_BOOTSTRAP, a missing, nightly or beta toolchain file, a nightly toolchain in an unlisted file, a stale listed use, and a published crate or release build each refused for its own reason; a missing or malformed configuration, lockfile or toolchain file, a file that is not text, no git and no checkout each fail closed)"
finished=yes

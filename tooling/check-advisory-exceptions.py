#!/usr/bin/env python3
"""Fail-closed check of the one accepted dependency advisory, RUSTSEC-2026-0620.

    python3 tooling/check-advisory-exceptions.py

`.cargo/audit.toml` tells `cargo audit` to ignore RUSTSEC-2026-0620
(curve25519-dalek: the AVX-512 backend can compute a wrong scalar multiplication
on an attacker-chosen Edwards or Ristretto point; patched in 5.1.0). An ignore
that nothing checks is a suppression, so this script re-establishes, on every
run, the conditions the exception was written under, and refuses the tree when
one of them no longer holds. `tacenta-core/DEPENDENCY-ADVISORIES.md` gives the
reasoning and the source lines it was read from.

The condition. In curve25519-dalek 4.0.0 to 4.1.3 the AVX-512 backend is
compiled only under `cfg(all(curve25519_dalek_backend = "simd", nightly))`. The
crate's build script sets `nightly` when the compiler's own version string says
it is a nightly, and sets the backend to `simd` on x86_64 unless a backend is
forced; at run time the backend is then chosen on a CPU with avx512ifma and
avx512vl. A stable compiler never compiles it, unless the build passes the
`nightly` cfg by hand and lifts the stable compiler's refusal of feature
attributes with RUSTC_BOOTSTRAP.

What is checked, each in a function of its own below:

  ignores       the audit configuration is the one file, holds one table with
                one key, and ignores exactly the ids in EXPECTED; no other
                `audit.toml` is in the tree and no script or workflow passes
                `cargo audit` an `--ignore`
  lockfiles     `tacenta-core/Cargo.lock`, the lockfile `cargo audit` reads,
                holds exactly one curve25519-dalek and its version is in 4.0.0
                to 4.1.3; every other Cargo.lock in the tree holds none outside
                that range. Another version is enabled differently (5.0.0 needs
                no nightly), so the exception does not carry over to it. Every
                curve25519-dalek a lockfile lists comes from crates.io, and no
                `[patch]` or `[replace]` table in a TOML build file names it: a
                patched copy keeps the version number and not the source read
  forced build  no build file sets a curve25519-dalek backend, passes the
                `nightly` cfg, or sets RUSTC_BOOTSTRAP
  toolchain     `rust-toolchain.toml` at the root of the checkout exists, and
                it and every other `rust-toolchain` or `rust-toolchain.toml`
                file in the tree names `stable` or a numbered release. rustup
                reads the nearest such file above the directory a build runs
                in, so the root file is the default of every build in the tree
  nightly uses  the build files that name a nightly toolchain are exactly the
                ones NIGHTLY_USES lists, each with what it builds; a use in any
                other file is refused, and so is a listed file that no longer
                has one
  no release    no build file publishes a crate or a release, or makes a
                release build with `cargo build`: this repository ships source,
                and builds no artifact a consumer runs

"Build files" are the files git lists (tracked, or new and not ignored) that can
configure or run a build: shell and Python scripts, workflow and action files,
TOML files, Makefiles, Dockerfiles, `rust-toolchain*` files, and anything under
a `.cargo` or `.githooks` directory. Lines whose first character is `#` are
comments and are not read. This script and its case runner are not read either
(they name every refused string).

What it does not check.
  * The toolchain a consumer of this library builds with. A consumer building
    with a nightly compiler for x86_64 and running on a CPU with avx512ifma and
    avx512vl gets the affected backend. Nothing in this tree can see that.
  * A toolchain chosen over the root file: `cargo +nightly` typed by hand or
    reached through a variable (`cargo +"$toolchain"`), RUSTUP_TOOLCHAIN, a
    `rustup override` for the directory. Nor a compiler that is not run
    through rustup, which does not read the file.
  * Flags in the environment of the build (RUSTFLAGS, a cargo configuration
    outside the checkout or ignored by git).
  * A further nightly build inside a file NIGHTLY_USES already lists: the list
    is of files, not of commands.
  * Rust source, JSON, Markdown and Lean files.
  * That the advisory's text or the dalek source says what the note records.

Fail-closed. Exit 0: every condition holds. Exit 1: one does not (the line says
which). Exit 2: the tree could not be inspected: git is missing or failed, the
directory is not in a checkout, a file is missing, unreadable or not text, the
audit configuration or a lockfile does not parse as expected, or anything
unexpected happened. The cases are `tooling/tests/run-advisory-exceptions-cases.sh`.

Python 3.9 compatible; standard library only.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# At the root of the checkout, and read with `cargo audit --file tacenta-core/Cargo.lock` from there.
# Not `tacenta-core/.cargo/`: that directory is an input of the translation
# (`WORKSPACE_INPUTS` in tacenta-proofs/scripts/attest.py), and a file in it
# makes every recorded translation stale.
AUDIT_TOML = ".cargo/audit.toml"
AUDITED_LOCKFILE = "tacenta-core/Cargo.lock"
PACKAGE = "curve25519-dalek"
# The only source the exception was read against: the crates.io release.
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
# The advisory ids the audit configuration ignores: exactly these.
EXPECTED = ("RUSTSEC-2026-0620",)
# The versions whose AVX-512 backend needs a nightly compiler (see the header).
RANGE_LOW, RANGE_HIGH = (4, 0, 0), (4, 1, 3)
RANGE_TEXT = "4.0.0 to 4.1.3"

# This script and its cases name every refused string.
SELF = ("tooling/check-advisory-exceptions.py", "tooling/tests/run-advisory-exceptions-cases.sh")

# The build files that name a nightly toolchain, and what each builds with it.
# None of them builds anything a consumer runs. Adding a file here is a claim
# that its nightly build does not ship; say what it builds.
NIGHTLY_USES = {
    "tooling/ct-baselines/rust-toolchain.txt":
        "the toolchain tooling/check-constant-time-asm.sh reads from this file (the workflow installs it): "
        "it compiles tacenta-kdf alone, which has no curve25519-dalek, to assembly",
    "tooling/ci.sh":
        "skips the fuzz smoke run when no nightly toolchain is installed",
    "tooling/fuzz-smoke.sh":
        "cargo fuzz: fuzz targets, test binaries that link curve25519-dalek and are not shipped",
    "tooling/miri.sh":
        "cargo miri test of five crates, none of which depends on curve25519-dalek",
    "tacenta-proofs/scripts/run-aeneas.sh":
        "Charon reads the crates with its own nightly compiler and writes LLBC, not a binary",
    "tacenta-proofs/scripts/regenerate-in-container.sh":
        "the same translation in a container: LLBC and Lean text, not a binary",
    "tacenta-proofs/translation/lakefile.toml":
        "the tag of the Aeneas Lean library, named nightly; no Rust is built",
    "tooling/tests/run-regenerate-in-container-cases.sh":
        "the cases of that script: they compare its pinned names as text and build nothing",
}

FORCED = (
    ("a curve25519-dalek backend is set", re.compile(r"curve25519_dalek_backend")),
    ("the nightly cfg is passed", re.compile(r"--cfg\W+nightly\b|cfg\(nightly\)|rustc-cfg=nightly\b")),
    ("RUSTC_BOOTSTRAP is set", re.compile(r"RUSTC_BOOTSTRAP")),
)
NIGHTLY = re.compile(r"nightly", re.I)
RELEASE = (
    ("publishes a crate", re.compile(r"\bcargo\s+(\+\S+\s+)?publish\b")),
    ("publishes a release", re.compile(r"\bgh\s+release\b|action-gh-release")),
    ("makes a release build",
     re.compile(r"\bcargo\s+(\+\S+\s+)?build\b.*(--release\b|\s-r\b|--profile[=\s]+release\b)")),
)
AUDIT_IGNORE = re.compile(r"\bcargo[ -]audit\b.*--ignore\b")
STABLE_CHANNEL = re.compile(r"stable|[0-9]+\.[0-9]+(\.[0-9]+)?")
BUILD_SUFFIXES = (".sh", ".bash", ".yml", ".yaml", ".toml", ".py", ".mk")
BUILD_NAMES = ("Makefile", "Dockerfile")
TOOLCHAIN_FILES = ("rust-toolchain", "rust-toolchain.toml")
# The file that makes stable the default of every build run inside the checkout.
ROOT_TOOLCHAIN = "rust-toolchain.toml"


class Violation(Exception):
    """A condition of the exception does not hold."""


class InspectionFailed(Exception):
    """The tree could not be inspected."""


def read_text(rel):
    try:
        with open(os.path.join(ROOT, rel), encoding="utf-8") as handle:
            return handle.read()
    except (OSError, UnicodeDecodeError) as error:
        raise InspectionFailed("cannot read %s: %s" % (rel, error))


def listed_files():
    """Every path git lists under ROOT: tracked, or new and not ignored."""
    command = ["git", "-C", ROOT, "-c", "core.quotePath=false", "ls-files", "-z",
               "--cached", "--others", "--exclude-standard"]
    try:
        run = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    except OSError as error:
        raise InspectionFailed("cannot run git: %s" % error)
    if run.returncode != 0:
        raise InspectionFailed("git could not list the files of %s: %s"
                               % (ROOT, run.stderr.decode("utf-8", "replace").strip()[:200]))
    try:
        return sorted(set(p for p in run.stdout.decode("utf-8").split("\0") if p))
    except UnicodeDecodeError as error:
        raise InspectionFailed("git listed a path that is not UTF-8: %s" % error)


def is_build_file(rel):
    name = rel.rsplit("/", 1)[-1]
    parts = rel.split("/")[:-1]
    return (rel.endswith(BUILD_SUFFIXES) or name in BUILD_NAMES or name.startswith("rust-toolchain")
            or ".cargo" in parts or ".githooks" in parts)


def build_lines(paths):
    """rel -> its lines that are not comments, for every build file git lists that is in the working tree."""
    found = {}
    for rel in paths:
        if rel in SELF or not is_build_file(rel):
            continue
        if not os.path.isfile(os.path.join(ROOT, rel)):
            continue  # deleted in the working tree: it builds nothing
        found[rel] = [line for line in read_text(rel).splitlines() if not line.lstrip().startswith("#")]
    return found


def check_ignores(paths, lines):
    kept = [line.strip() for line in read_text(AUDIT_TOML).splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    match = re.fullmatch(r'\[advisories\]\nignore = \[((?:\n"[^"\n]*",)*)\n\]', "\n".join(kept))
    if not match:
        raise InspectionFailed(
            "%s is not one [advisories] table holding one `ignore = [` list of quoted ids, one to a line, "
            "each followed by a comma: it cannot be read as the reviewed configuration" % AUDIT_TOML)
    ids = re.findall(r'"([^"\n]*)"', match.group(1))
    if sorted(ids) != sorted(EXPECTED):
        raise Violation("%s ignores %s; the reviewed exceptions are exactly %s. An exception is added here "
                        "and in the audit configuration together, with its condition, or not at all; one "
                        "that is no longer needed is removed from both."
                        % (AUDIT_TOML, ", ".join(ids) or "nothing", ", ".join(EXPECTED)))
    others = [p for p in paths if p.rsplit("/", 1)[-1] == "audit.toml" and p != AUDIT_TOML]
    if others:
        raise Violation("a second audit configuration: %s. Only %s is reviewed." % (", ".join(others), AUDIT_TOML))
    for rel in sorted(lines):
        for line in lines[rel]:
            if AUDIT_IGNORE.search(line):
                raise Violation("%s passes cargo audit an --ignore (%r): an exception outside %s"
                                % (rel, line.strip()[:120], AUDIT_TOML))
    return "ignores: %s ignores exactly %s; no other audit configuration, no --ignore" % (
        AUDIT_TOML, ", ".join(EXPECTED))


def lock_versions(rel):
    """The versions of PACKAGE a lockfile lists."""
    text = read_text(rel)
    blocks = text.split("[[package]]")[1:]
    if not blocks:
        raise InspectionFailed("%s lists no packages" % rel)
    versions = []
    for block in blocks:
        name = re.search(r'^name = "([^"]+)"$', block, re.M)
        version = re.search(r'^version = "([^"]+)"$', block, re.M)
        if not name or not version:
            raise InspectionFailed("%s: a [[package]] block has no name or no version" % rel)
        if name.group(1) == PACKAGE:
            source = re.search(r'^source = "([^"]+)"$', block, re.M)
            if not source or source.group(1) != REGISTRY:
                raise Violation("%s lists %s %s from %s, not from crates.io. The exception was read against "
                                "the crates.io release; a patched or vendored copy is other code."
                                % (rel, PACKAGE, version.group(1),
                                   source.group(1) if source else "a path (no source line)"))
            versions.append(version.group(1))
    return versions


def in_range(version):
    match = re.fullmatch(r"([0-9]+)\.([0-9]+)\.([0-9]+)", version)
    return bool(match) and RANGE_LOW <= tuple(int(x) for x in match.groups()) <= RANGE_HIGH


def check_lockfiles(paths):
    locks = [p for p in paths if p.rsplit("/", 1)[-1] == "Cargo.lock"]
    if AUDITED_LOCKFILE not in locks:
        raise InspectionFailed("git lists no %s: it is the lockfile cargo audit reads" % AUDITED_LOCKFILE)
    for rel in locks:
        versions = lock_versions(rel)
        if rel == AUDITED_LOCKFILE and len(versions) != 1:
            raise Violation("%s holds %d versions of %s (%s); the exception is written for exactly one"
                            % (rel, len(versions), PACKAGE, ", ".join(versions) or "none"))
        outside = [v for v in versions if not in_range(v)]
        if outside:
            raise Violation("%s holds %s %s, outside %s. The exception is written for how that range enables "
                            "the AVX-512 backend; assess the advisory again for this version (from 5.1.0 it is "
                            "fixed and the exception must go)." % (rel, PACKAGE, ", ".join(outside), RANGE_TEXT))
    return "lockfiles: %s holds one %s, within %s; %d other lockfile(s) hold none outside it" % (
        AUDITED_LOCKFILE, PACKAGE, RANGE_TEXT, len(locks) - 1)


def check_patches(lines):
    for rel in sorted(lines):
        if not rel.endswith(".toml") and "/.cargo/" not in "/" + rel:
            continue
        table = ""
        for line in lines[rel]:
            header = re.match(r"\s*\[+\s*([^\]]*?)\s*\]+", line)
            if header:
                table = header.group(1)
                # Cargo accepts quoted keys in a header (`["patch".crates-io]`).
                table = re.sub(r"[\"'\s]", "", table)
            if (table.startswith(("patch", "replace")) or re.match(r"\s*(patch|replace)\b", line)) \
                    and PACKAGE in line.replace("_", "-"):
                raise Violation("%s: %s is patched or replaced (%r). The exception was read against the "
                                "crates.io release." % (rel, PACKAGE, line.strip()[:120]))
    return "patches: no [patch] or [replace] of %s" % PACKAGE


def check_forced(lines):
    for rel in sorted(lines):
        for line in lines[rel]:
            for what, pattern in FORCED:
                if pattern.search(line):
                    raise Violation("%s: %s (%r). The exception rests on the default backend selection of a "
                                    "stable compiler." % (rel, what, line.strip()[:120]))
    return "forced build: no backend, nightly cfg or RUSTC_BOOTSTRAP in %d build files" % len(lines)


def check_toolchain_files(paths):
    found = [p for p in paths if p.rsplit("/", 1)[-1] in TOOLCHAIN_FILES and os.path.isfile(os.path.join(ROOT, p))]
    if ROOT_TOOLCHAIN not in found:
        raise Violation("%s is missing at the root of the checkout. Without it the default toolchain is the "
                        "machine's own, and a machine whose default is nightly builds the workspace with it."
                        % ROOT_TOOLCHAIN)
    for rel in found:
        kept = [line.strip() for line in read_text(rel).splitlines()
                if line.strip() and not line.lstrip().startswith("#")]
        channels = [m.group(1) for m in (re.fullmatch(r'channel\s*=\s*"([^"]*)"', line) for line in kept) if m]
        if len(channels) != 1 and len(kept) == 1 and "=" not in kept[0] and "[" not in kept[0]:
            channels = kept  # the one-line form: the file is the toolchain's name
        if len(channels) != 1:
            raise InspectionFailed("%s: expected one toolchain name or one `channel = \"...\"` line" % rel)
        if not STABLE_CHANNEL.fullmatch(channels[0]):
            raise Violation("%s names the toolchain %r; a pinned default must be `stable` or a numbered release"
                            % (rel, channels[0]))
    return "toolchain: %s name(s) a stable toolchain" % ", ".join(found)


def check_nightly_uses(lines):
    users = sorted(rel for rel in lines if any(NIGHTLY.search(line) for line in lines[rel]))
    unlisted = [rel for rel in users if rel not in NIGHTLY_USES]
    if unlisted:
        raise Violation("a nightly toolchain is named in %s, which NIGHTLY_USES in this script does not list. "
                        "If what it builds with nightly is not shipped, list it there with what it builds; if it "
                        "is shipped, the exception no longer holds." % ", ".join(unlisted))
    stale = sorted(rel for rel in NIGHTLY_USES if rel not in users)
    if stale:
        raise Violation("NIGHTLY_USES lists %s, which is missing or names no nightly toolchain now: remove the "
                        "entry, so the list stays the list of uses" % ", ".join(stale))
    return "nightly uses: %d build files name a nightly toolchain, each listed with what it builds" % len(users)


def check_no_release(lines):
    for rel in sorted(lines):
        for line in lines[rel]:
            for what, pattern in RELEASE:
                if pattern.search(line):
                    raise Violation("%s %s (%r). The exception is written for a repository that ships source "
                                    "and builds no artifact a consumer runs; a release build needs its own "
                                    "check that the compiler is stable." % (rel, what, line.strip()[:120]))
    return "no release: no build file publishes a crate or a release, or makes a release build with cargo build"


def check():
    paths = listed_files()
    lines = build_lines(paths)
    return [
        check_ignores(paths, lines),
        check_lockfiles(paths),
        check_patches(lines),
        check_forced(lines),
        check_toolchain_files(paths),
        check_nightly_uses(lines),
        check_no_release(lines),
    ]


def main():
    print("advisory exceptions: %s, for %s %s" % (", ".join(EXPECTED), PACKAGE, RANGE_TEXT))
    try:
        for line in check():
            print("  " + line)
    except Violation as error:
        print("ERROR: a condition of the advisory exception does not hold: %s" % error, file=sys.stderr)
        return 1
    except InspectionFailed as error:
        print("ERROR: FAILED CLOSED: the tree could not be inspected: %s" % error, file=sys.stderr)
        return 2
    except Exception as error:  # anything unexpected must also fail the check
        print("ERROR: FAILED CLOSED: unexpected %s: %s" % (type(error).__name__, error), file=sys.stderr)
        return 2
    print("advisory exceptions: every condition holds")
    return 0


if __name__ == "__main__":
    sys.exit(main())

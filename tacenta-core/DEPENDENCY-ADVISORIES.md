# Accepted dependency advisories

`cargo audit` reads `tacenta-core/Cargo.lock` and fails on a known
vulnerability. One advisory is ignored, in `.cargo/audit.toml` at the root of
the repository, which `cargo audit --file tacenta-core/Cargo.lock` reads when
run from there. (The file is not in `tacenta-core/.cargo/`: that directory is
an input of the translation to Lean, and a file there makes the recorded
translations stale.) This note says
what is accepted, why, under which condition, and what checks the condition.
An exception is not a fix: the affected version is still the one the workspace
builds.

## RUSTSEC-2026-0620: curve25519-dalek, AVX-512 backend

**The advisory.** The AVX-512 backend of `curve25519-dalek` 1.1.0 to 5.0.0 can
return a wrong result for a scalar multiplication on an attacker-chosen Edwards
or Ristretto point. No other backend is affected. X-only multiplication, which
`x25519-dalek` uses, is not affected. Fixed in 5.1.0.

**What the workspace holds.** `curve25519-dalek` 4.1.3, a normal dependency of
`tacenta-boundary` and `tacenta-core`, directly and through `ed25519-dalek`
2.2.0 and `x25519-dalek` 2.0.1.

**Where this library would be exposed.** XEdDSA verification.
`tacenta-boundary`'s `xeddsa::verify` converts the signer's public key to an
Edwards point and calls `ed25519-dalek`'s `verify_strict`, which computes a
double-base scalar multiplication on that point
(`EdwardsPoint::vartime_double_scalar_mul_basepoint`), and that function is
dispatched to the AVX-512 backend when it is compiled in and the CPU has it.
The public key and the signature come from the peer: the signed prekey and the
post-quantum prekeys of a bundle, an identity's signature over a message, and
a group inventory statement are all checked this way. Signing and key
derivation multiply the fixed base point by a secret scalar, not a point an
attacker chose. Key agreement is X25519, which the advisory excludes.

**The condition under which the backend exists**, read from the 4.1.3 source:

- `build.rs` emits `cfg(nightly)` only when `rustc_version` reports the
  channel `Nightly` (lines 38 to 44). `rustc_version` 0.4.1 takes the channel
  from the pre-release part of the `release:` line that `rustc -vV` prints
  (`src/lib.rs`, lines 237 to 246), so a stable, beta or locally built
  compiler does not set it, and neither does `RUSTC_BOOTSTRAP`.
- `build.rs` sets the backend to `simd` on x86_64 with 64-bit words, unless
  `--cfg curve25519_dalek_backend` forces another (lines 54 to 73). On every
  other architecture the backend is `serial`.
- `src/backend/mod.rs` has the AVX-512 variant, and every dispatch to it,
  under `cfg(all(curve25519_dalek_backend = "simd", nightly))` (lines 49, 56
  and the eight that follow), and `src/backend/vector/mod.rs` compiles the
  `ifma` module under `cfg(nightly)` (line 19). At run time the variant is
  chosen when the CPU reports `avx512ifma` and `avx512vl` (lines 56 to 63).
- A stable compiler could be made to compile it only by passing `--cfg
  nightly` by hand and setting `RUSTC_BOOTSTRAP`, because `src/lib.rs` then
  enables two feature attributes (lines 13 to 24) that a stable compiler
  refuses.

So the affected code is in a build only when all three hold: a nightly
compiler, an x86_64 target, and, to be reached, a CPU with `avx512ifma` and
`avx512vl`.

**Why it is accepted here.** This repository ships source. Every crate is
`publish = false`, no workflow publishes a crate or a release, and nothing here
produces a binary a consumer runs. Its own nightly builds are these, and none
of them ships:

| Nightly build | Compiles curve25519-dalek | What it produces |
|---|---|---|
| `tooling/fuzz-smoke.sh` (`cargo fuzz`, the fuzz workspace) | yes | fuzz targets: test binaries, run on the machine that built them |
| `tacenta-proofs/scripts/run-aeneas.sh` and `regenerate-in-container.sh` (Charon, with its own nightly) | yes, for the session unit | LLBC and Lean text; no binary is run |
| `tooling/miri.sh` (`cargo miri test` of five crates) | no | an interpreter run |
| `tooling/check-constant-time-asm.sh`, key-derivation half (`tacenta-kdf` alone) | no | assembly text |

On an x86_64 machine with those CPU features, the fuzz targets built by a
nightly compiler do run the affected backend. They are tests, and a wrong
verification there is a wrong test result, not a shipped defect.

The hosted workflow builds and tests with `stable`, and with 1.87 for the
minimum-version check.

**What a consumer must know.** The compiler is the consumer's choice, and this
repository cannot see it. **A consumer who builds this library with a nightly
compiler for x86_64, and runs it on a CPU with `avx512ifma` and `avx512vl`,
gets the affected backend, and signature verification on that build can be
wrong.** Build with a stable compiler. A consumer who must use nightly should
check that `curve25519-dalek`'s build script did not emit `cfg(nightly)` for
the artifact they ship, or move to `curve25519-dalek` 5.1.0 or later first.

**Building in this tree.** `rust-toolchain.toml` at the root of the repository
names `stable`. rustup reads it for every `cargo` and `rustc` run from inside
the checkout, whatever the machine's default is, so a developer or a runner
whose default is a nightly builds and tests the workspace with stable. That
holds for a build made through rustup with nothing chosen over the file. It
does not hold for `cargo +nightly`, for `RUSTUP_TOOLCHAIN`, for a `rustup
override` set on the directory, or for a compiler that is not run through
rustup and so never reads the file. The scripts in the table above name their
nightly in one of those ways, on purpose.

**What checks the condition.** `tooling/check-advisory-exceptions.py`, a step
of `tooling/ci.sh` and of the workflow's `audit` job, before `cargo audit` in
both. It fails unless all of these hold, and
fails closed (exit 2) when it cannot read the tree:

- `.cargo/audit.toml` is one table with one list, and ignores exactly
  RUSTSEC-2026-0620; there is no second audit configuration and no
  `cargo audit --ignore` in a script or workflow.
- `tacenta-core/Cargo.lock` holds exactly one `curve25519-dalek`, and its
  version is in 4.0.0 to 4.1.3. No other lockfile in the tree holds a version
  outside that range. A different version is enabled differently (5.0.0 needs
  no nightly compiler), so the exception does not carry over.
- Every `curve25519-dalek` a lockfile lists comes from crates.io, and no
  `[patch]` or `[replace]` table in a TOML build file names it. A patched copy
  can keep the version number while being other code.
- No build file sets a `curve25519-dalek` backend, passes the `nightly` cfg or
  sets `RUSTC_BOOTSTRAP`.
- `rust-toolchain.toml` exists at the root, and it and any other
  `rust-toolchain` or `rust-toolchain.toml` file in the tree names `stable` or
  a numbered release.
- The build files that name a nightly toolchain are exactly the ones the
  script lists, each with what it builds.
- No build file publishes a crate or a release, or makes a release build with
  `cargo build`.

Its cases (`tooling/tests/run-advisory-exceptions-cases.sh`) plant each
violation in a copy of the tree's build files and require the refusal that
names it.

**What it does not check.**

- A consumer's compiler, as above. The toolchain file is not part of what a
  consumer builds: cargo does not read a dependency's `rust-toolchain.toml`.
- A toolchain chosen over the root file: `cargo +nightly` typed by hand or
  reached through a variable (`cargo +"$toolchain"`), `RUSTUP_TOOLCHAIN`, a
  `rustup override` for the directory; or a compiler that is not run through
  rustup.
- Flags in the build's environment (`RUSTFLAGS`, a cargo configuration outside
  the checkout or ignored by git).
- A further nightly build added to a file the script already lists: its list
  is of files, not of commands.
- A release-profile build other than `cargo build --release` or `-r`: `cargo
  rustc --release`, `cargo install`, a profile set through `CARGO_PROFILE_*`.
  `tooling/check-constant-time-asm.sh` runs `cargo rustc --release` to emit
  assembly: of `tacenta-braid` and `tacenta-boundary` (which depends on
  `curve25519-dalek`) with the stable compiler, and of `tacenta-kdf`, which does
  not, with its pinned nightly. It produces no binary a consumer runs.
- Build commands in files the script does not count as build files (`.env`,
  `justfile`, PowerShell, JSON), or a word split by quoting (`night"ly"`).
- Rust source, JSON, Markdown and Lean files, and comment lines.
- The build that was actually run. It reads the tree's text; it does not
  inspect a compiled artifact.
- Whether the advisory or the dalek source still says what this note records.

**Status.** Read against the `curve25519-dalek` 4.1.3 source on 2026-12-14.
Moving the workspace to `curve25519-dalek` 5.1.0 or later is scheduled work.
The exception is reviewed when that move is made and is removed then: the
ignore, the script's entry and this section go together.

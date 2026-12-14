# tacenta-core

A verification-first implementation of selected published Signal Protocol
specifications: a small, standalone cryptographic core with machine-checked
proofs over its verified zone.

## What this is

**The specification is the product.** [tacenta-spec](tacenta-spec/) defines
the protocol, its wire and storage formats, and the rules a reader enforces.
[tacenta-model](tacenta-model/) states the same definition formally, and the
protocol vectors it generates are normative examples of it.
[tacenta-core](tacenta-core/) is one implementation of that specification,
the project's own. Where the implementation and the specification disagree,
the implementation is wrong until the specification is amended, and a change
to anything the specification defines is made to the specification first
([ADR-0006](tacenta-spec/decisions/ADR-0006-specification-is-normative.md)).

The cryptographic foundation behind [Tacenta](https://tacenta.com), built to
stand on its own. It is
protocol, cryptography, and their verification, nothing else: no product
coupling, no application policy, no services. Tacenta is its first consumer, but
it is meant to serve other projects too, the way libsignal does. Each of the
five components is built to lift into its own public repository; they live
together here while the work matures.

This implementation is designed to be inspected and its stated proof claims
reproduced. Its supported protocol surface and interoperability limits are
stated below. It is not yet packaged for installation from a registry; today the
way to engage with it is to read the specification and verify the proofs (see
"Verify it yourself" below).

## Development assistance

Tacenta is developed by human engineers using automated and AI-assisted tools.
Those tools assist implementation, specification text, test harnesses and review
preparation; the project maintainer remains accountable for accepting changes.
Tool-assisted checks and reviews are evidence of what they ran, not independent
review, and assurance records identify their scope and limits.

## The mission

> Build a small, stable, verification-first engine for selected published Signal
> Protocol specifications, with narrowly stated and reproducible compatibility
> results.

Every phrase is a constraint, and each is meant to be falsifiable:

- **Small.** Only security-critical protocol functionality is in the core.
- **Stable.** Tacenta owns and versions its public API.
- **Verification-first.** Specifications, models, and evidence are meant to precede claims;
  `ASSURANCE.md`, practice 1, says where that has not yet been true.
- **Interoperable on the wire.** Match another implementation's protocol
  *behaviour*, not its API architecture. What that covers today is stated below.
- **Explicitly supported versions.** Compatibility is bounded, never
  universal, and no compatibility test against another implementation is recorded yet.
- **No product coupling.** Storage and device abstractions belong; application
  policy and unrelated services do not.

## What is and is not claimed

Two of the constraints above carry limits worth stating plainly.

- **Interoperability reaches the bundle layer, not the message layer.** The
  target is exchanging prekey bundles and establishing a session with a pinned
  libsignal release, with any result claimed by version and covered surface
  (ADR-0004). Ongoing messages are not exchanged across implementations: the
  key-derivation constants sit upstream of
  every message byte, no published specification carries test vectors for them,
  and black-box observation cannot recover them. The target is scoped to the
  bundle layer accordingly, and no cross-implementation run is recorded in this
  tree.
- **Stable is a goal, not a state.** There is no versioning policy, deprecation
  policy, or supported-target matrix yet.

`ASSURANCE.md` says where the project stands on two of the other four
constraints, Small and Verification-first (practices 3 and 1). The other two,
explicitly supported versions and no product coupling, have no assurance row yet.
`tacenta-proofs/CLAIMS.md` is the precise
record of what is proven. Where this README and that document ever disagree,
that document is right.

## Components

- **[tacenta-spec](tacenta-spec/)**, the protocol and security specification,
  written as prose: the normative definition.
- **[tacenta-model](tacenta-model/)**, the executable, formal statement of the
  same specification, and the source of the protocol vectors.
- **[tacenta-proofs](tacenta-proofs/)**, the Lean proofs and a reproducible
  verification environment.
- **[tacenta-test-vectors](tacenta-test-vectors/)**, interoperability vectors
  and conformance tests.
- **[tacenta-core](tacenta-core/)**, one implementation of the specification,
  in Rust.

## How it fits together

The specification is the product, so the picture starts there. Arrows point
from a piece to what consumes it or is built from it.

```mermaid
flowchart TD
    subgraph DEFINE["Defined (normative)"]
        SPEC["tacenta-spec<br/>protocol pages, constants,<br/>security requirements, threat model,<br/>decisions (ADR-0006, ADR-0008)"]
        MODEL["tacenta-model (Lean)<br/>executable statement of the same<br/>definition, plus property theorems<br/>against a symbolic attacker"]
        VEC["tacenta-test-vectors<br/>protocol vectors, most of them<br/>generated by the model"]
    end

    subgraph BUILD["Built"]
        BOUND["boundary (Rust)<br/>X25519, AEAD, ML-KEM-1024, XEdDSA<br/>trusted, not translated"]
        CRATES["tacenta-core crates (Rust)<br/>leaf crates: wire, protobuf, ratchet, spqr,<br/>braid, triple, session (PQXDH), erasure, kdf, kem<br/>lifecycle: sessions, prekey store, persistence"]
        UNITS["Generated units<br/>triple-unit, braid-unit, session-unit<br/>(leaves assembled into one crate)"]
    end

    subgraph CHECK["Checked"]
        TESTS["Rust tests, property tests, fuzzing,<br/>vector runners and the specification-only,<br/>project-controlled reader"]
        TRANS["Charon and Aeneas<br/>(pinned, run outside the repository)<br/>generated Lean, committed with checksums"]
        PROOFS["Lean proofs<br/>T1: the translated code cannot panic<br/>T3: the translated code refines the model<br/>model-layer proofs about the model itself"]
    end

    subgraph RECORD["Recorded and held"]
        CLAIMS["CLAIMS.md and LIMITATIONS.md<br/>each theorem claimed with the hypotheses<br/>it takes; what the proofs trust"]
        MANIFEST["manifests (attest.py)<br/>axiom pins, claim ledger, checksums"]
        CI["CI<br/>Lean build, sorry, axiom and refuted-record audit, kernel replay,<br/>vectors current, Rust, 32-bit and constant-time checks"]
        ASSURE["ASSURANCE.md and GAP-REGISTER.md<br/>level per component, open gaps, readiness gates"]
    end

    VEC --> BOUND
    UNITS --> TESTS
    TESTS --> TRANS

    SPEC -->|"stated formally"| MODEL
    MODEL -->|"generates"| VEC
    BOUND -->|"called by"| CRATES
    CRATES -->|"assembled into"| UNITS
    TRANS --> PROOFS
    PROOFS --> CLAIMS
    CLAIMS --> MANIFEST
    MANIFEST --> CI
    CI --> ASSURE

    SPEC -->|"implemented from"| CRATES
    VEC -->|"checked by"| TESTS
    CRATES --> TESTS
    CRATES -->|"translated"| TRANS
    UNITS -->|"translated"| TRANS
    BOUND -. "opaque in the translation,<br/>assumed through contracts" .-> TRANS
    MODEL -->|"what T3 refines"| PROOFS
    TESTS --> ASSURE

    linkStyle 0,1,2 stroke-width:0px,stroke:transparent
```

- **Defined, built, checked, recorded.** The specification and the model say
  what the behaviour is. The Rust crates are one implementation of it. The
  checks ask whether the implementation does what the definition says. The
  record says which of those checks are claimed, what each one assumes, and
  what is still open.
- **Two kinds of evidence about the Rust.** Tests, fuzzing, the vectors the
  model generates and the specification-only, project-controlled reader show that the code agrees with
  the model on the cases they cover. The Lean proofs are about the translated
  code: T1 says a function cannot panic, T3 says it refines the model. The
  README's Status section says which crates carry which theorems.
- **Units.** The Triple Ratchet, the Braid and the session lifecycle are
  translated as generated units that assemble the leaf crates into one crate,
  so that Charon sees a composition with its leaves instead of over opaque
  axioms. Nothing links against a unit and none is published.
- **Where trust sits.** The boundary crate and the Charon and Aeneas toolchain
  are trusted and not verified here. A proof reaches the boundary through
  contracts that appear as hypotheses of the theorems that take them. The key
  derivation crate is translated rather than opaque: its HMAC-SHA256 and
  HKDF-SHA256 are code copied here, pinned in `tacenta-core/kdf/src/lib.rs` by
  commit and file digests, and distributed under this repository's licence:
  written with tool assistance under the maintainer's account in a separate,
  unpublished repository; the rule-7 review comments on #272, the pull request
  that copied them here, say under "Not checked" that every review and
  read of that change was tool-assisted; no review or read of the three Rust files or their proofs by
  anyone independent of the maintainer is recorded in this repository. Eight
  translations include it, and the six whose theorems take hypotheses about it
  prove that it computes tacenta-model's: the Session unit's (`UnitLifecycleKdf`),
  the classical ratchet's, the PQXDH session's, the sparse ratchet's and the
  Braid's (`KdfLeafAgreements`), and the three-leaf unit's
  (`KdfTripleUnitAgreements`); the lifecycle and Braid-and-erasure translations
  include it with no theorem about it. That the model is the RFCs', the code's
  timing and its erasure are not proved. Its cost was measured on one x86_64
  CPU with SHA extensions: there it is 5.1 to 18.5 times slower per call than
  RustCrypto, and one 16-byte encrypt and decrypt round is 1.12 times slower.
  Against RustCrypto's portable code, on the same machine, it is 1.37 to 2.16
  times slower per call. RustCrypto's locked `sha2` runs that portable code on
  aarch64 in this build, which does not enable its `asm` feature; that the
  second figure therefore applies on aarch64 is an inference, not a
  measurement (ADR-0010, Costs). Writing it here is a second exception to the
  rule that primitives are not implemented in this repository, after XEdDSA,
  accepted in ADR-0010.
  `tacenta-proofs/LIMITATIONS.md` lists what a reader must still trust, and
  `tacenta-proofs/CLAIMS.md` lists every claimed theorem with its hypotheses.
- **What holds the record in place.** `attest.py` compares the ledger with the
  proofs and pins the axioms each claimed theorem uses, and the CI jobs
  replay the proofs through the kernel and scan for `sorry`. A passing build
  shows the claims hold as stated. It does not show that a hypothesis can be
  met, which is why `GAP-REGISTER.md` keeps the open questions and
  `ASSURANCE.md` keeps the readiness gates.
- **Not in the picture.** The release tags (`tacenta-spec-v*` and
  `tacenta-assurance-v*`), the hostile reviews, and the Tacenta product that
  consumes this repository.

## Status

Eight crates carry T1 panic-freedom and T3 refinement theorems over their
translated Rust: `tacenta-wire` (the decoders), `tacenta-ratchet`,
`tacenta-session` (the PQXDH derivation only), `tacenta-spqr`, `tacenta-braid`,
`tacenta-triple`, `tacenta-protobuf` and `tacenta-erasure` (T1 for the coder, T3
for the field arithmetic only). A ninth, `tacenta-lifecycle`, has conditional
panic-freedom theorems on the eight-leaf session unit, three of which took a record with a false
field until it was restated (`GAP-REGISTER.md`, row `SESSION-CONTRACT-VACUITY`; the records are shown inhabited only in the sense
and under the laws recorded in `tacenta-proofs/LIMITATIONS.md`; their headroom records are shown satisfiable in the same sense, with further assumptions recorded there), and, for
its private `decrypt_ratchet`, a conditional refinement of the model's step on every path
(`decrypt_ratchet_refines_complete`: every Triple receive refusal that the run's bounds admit is shown to be the
model's refusal, with no case left open). A restated form, `decrypt_ratchet_refines_of_invariant`, takes
`Session::invariant` in place of `DecryptRatchetHeadroom` and of the run's bounds: of their eleven fields the invariant gives
five alone and two more with an assumed sparse epoch ceiling, and the model one; four counter ceilings, assumed, give the
remaining three and a Braid epoch bound. Each ceiling excludes a state the invariant accepts (the clock case shown in Lean, the
other three by reading of the Rust, not checked in Lean). At a session that `establish_initiator_for` returned, for every input,
`Session::invariant` (under two assumed laws about X25519 public keys and the KEM ciphertext length) and the four ceilings
follow from the establishment, so the restated form applies there, to success and refusal alike; the relation to the model
session read off it holds by definition at its `KeysUnsampled` Braid. A restored copy of that session decrypts the
responder's honest reply (a test, `tacenta-core/tests/restored_initiator_receives_reply.rs`, not a proof); that `import` of
the exported bytes returns that session unchanged, so the restated form applies to the restored copy (given the caller's
boundary records, chunk relation and draw), is proved under nine assumed laws (six of its own, the establishment's two and
the `Option::eq` law), and every session `import` accepts passes `Session::invariant`, while the ceilings stay a check on what it accepted.
On the responder's side, the session `establish_responder` returns on the initiator's first frame (its agreement waiting
for the header with a decoder holding at most one chunk) is likewise returned unchanged by `import` of the bytes `export`
writes, under the receipt's hypotheses (including `DecryptOracleOf` and `AeadRoundTrip`, false of the shipping AEAD by
reading) and the laws of the round trip,
and the restored copy's `encrypt` refines the model's step and keeps the
invariant, under the encrypt boundary records whose AEAD contracts are false of the shipping AEAD by reading; later
responder states and `Session::clone` are not covered.
`UnitLifecycleRestoredResponderWitness` exhibits the complete encrypt hypothesis bundle and a successful next
encrypt of the empty plaintext, on the last-resort path, at that restored first-receipt responder, carrying the receipt's actual RNG state unchanged. Its proof-level
restore/encrypt composition is held by three typed body controls. This remains conditional on the existing laws;
it does not establish them for shipping primitives or close the lifecycle claim.
Every statement that names `export` or `import` is compiler-trusted for one fact, that a panic message in the generated
`export` fits a `u32` length (`toStr`, `by decide +native`); the kernel proves that same proposition
(`export_message_fits`), but the generated code refers to the compiler's axiom, so the dependency stays until a
re-translation removes it.
At that established session the first `encrypt` is related to the model's step: the initial message wrapping the first
ratchet frame, consuming two draws (and, for a model KEM whose key generation refuses, that refusal; the shipping key
generation does not refuse, by reading, so of the refusals the shipping `encrypt` can reach only the size refusal of an
oversized plaintext is covered, by its own result), and the session a
successful send leaves passes `Session::invariant` and meets the ceilings. That is under the encrypt boundary records, the
oracle record, three assumed laws (one new, that key generation reads the two draws the model counts; the establishment's
ciphertext-length law; the ciphertext bound) and, for that session, six more assumptions; neither it nor the decrypt results
list a compiler-trust axiom, and the responder's receipt of the frame is covered only as the next sentences say.
For every input, `establish_responder` returns a refusal before its inner receive (the prekey store and the random source as
given), an inner refusal (the store as given) or the inner success with the store changed only in the two one-time pools and,
on the last-resort path, by one replay-record append (under the assumed wrapper model `DerivedKeysModel`; that the named
entry is the one removed is not stated). At the session it builds the invariant (under assumed and recorded laws) and the
four ceilings follow from the construction, so the restated form applies to its inner `decrypt_ratchet`, at a model session
read off the code's session and not shown to be the model's own, for a frame whose agreement chunk, if any, meets the
caller's chunk premises, with a draw left; that result exhibits no input at which the whole call succeeds.
On the bytes the initiator's first `encrypt` returns, at a responder store whose `publish` returned the bundle the initiator
used, only the three refusals the store decides remain (on the last-resort path, store and random source as given), or the
call reaches its inner receive with the initiator's shared secret; that is under an assumed X25519 symmetry law, a premise
about the run that ML-KEM decapsulation returns the initiator's secret, a named hypothesis that the store's identifiers are
distinct, and the laws above. Past those refusals the call returns exactly one of two named refusals (a non-contributory
agreement of the responder's fresh key, or the AEAD refusing to open the initiator's seal; store as given, one draw) or
what that open returns; under two more assumed boundary laws (the AEAD opens what it sealed, which by reading is false of the shipping AEAD on a 64-bit target built with overflow checks for associated data of 2^61 bytes, a size no real 64-bit address space supplies, so as stated the results that take it say nothing about the shipping code built that way; an agreement with a key
`public_key` returned is not refused), the model KEM's size law, a store bound and per-run premises on the responder's
source, it succeeds with the plaintext the initiator encrypted, one draw and the committed store, its session related to
the model's step at a view that attributes the received chunk to the initiator's header source; with no compiler-trust
axiom, as for the decrypt results. At the session that success returns, `Session::invariant` and the four counter ceilings hold, for that
first receive only and with no assumption beyond the receipt's own premises (without its store bound), with no compiler-trust axiom. The
responder's `encrypt` at that same session, on the same run, has one outcome: the bare reply frame, no draw taken, the
agreement kept, related to the model's step, under the successor's premises, with the responder's full oracle record, the
Braid send contracts at its source and a plaintext-length bound, with no new law and no compiler-trust axiom. The initiator's `decrypt` of that
reply, at the session its first `encrypt` left, on the same run, refuses `NoReceivingChain` exactly when the reply's ratchet
key is the peer key the initiator holds and otherwise returns the responder's plaintext with one draw (the general analysis
has four arms; the handshake and `Aead` arms, the latter the responder's own seal failing to open, are excluded by the
contributory and round-trip premises), under the receipt's laws with the two oracles' roles swapped and two decrypt boundary records at the initiator's source
(no compiler-trust axiom): exactly one reply received by the initiator. At the session that receipt returns, the model's step for
the initiator's next `encrypt` has one outcome (the bare second frame carrying the header's chunk at index 1, no draw), and
if that session passes `Session::invariant` and meets the four counter ceilings, which that result does not show (the receive step below shows it at that session), the public `encrypt`
returns those bytes with no draw and refines the step, with no new law (no compiler-trust axiom): exactly one further send by the
initiator, under that condition. Under one more assumed AEAD law (the open accepts only bytes that carry the HMAC-SHA256 tag
over the associated data and the ciphertext) and a per-run premise that the replaced bytes carry no such tag under the reply's
MAC key and associated data, the
initiator's `decrypt` at the session its first `encrypt` left, from the source that `encrypt` left, refuses with `Aead`, leaves the session as it was and takes
one draw for every frame that keeps the reply's 102-byte header and replaces its ciphertext (no compiler-trust axiom; conditional,
like every result that takes the encrypt contract records or the oracle record, on the seal's totality contract, which is false of the shipping seal, by reading and not run, from a plaintext of about 1 GiB on a 32-bit target (a size reachable in principle; reaching it needs about 3 GiB of allocations, an estimate), and on the oracle record's open clause, which asks the open to return on every input and is used at the tampered ciphertext's length; open totality is false, by reading, from about 2^61 bytes on a 64-bit target built with overflow checks (formally only, at a size no real address space supplies); both are stated for every length, so as stated the result says nothing about the shipping code at any length); neither
the law nor the premise is shown of the real AEAD, a frame whose header bytes were changed is not covered, and tamper
refusal on any other route (the first frame, the second message, a restored session) is not shown. The
responder's receipt of that send is not shown here (it is taken below), nor any later message in either direction. A general step states that a successful `encrypt` at an agreement state whose send takes no
draw keeps `Session::invariant` and spends one unit of a counter budget whose zero is the four ceilings, given the relation
after the call and one boundary record (kernel and opaque constants only); the relation after the call carries the Triple
half and the budget and comes from the encrypt refinement. Its premises are exhibited together at the
state where the responder's reply is sent (`NoHeaderReceived`), on the same run, where it gives the invariant and the four ceilings at the
session that reply leaves (no compiler-trust axiom), and at `KeysSampled`, on the initiator's second message and on the encoder-state witness; no run exhibits them at the other seven no-draw states. A second general step
states that a successful `decrypt_ratchet` or `decrypt` keeps `Session::invariant` and spends one unit of that budget on an
in-order receive (no stored key used, no message skipped, no agreement output) whose agreement stays at `NoHeaderReceived`,
holding at most one chunk before the call, or at `KeysSampled`, given the relation after the call, the model step, two
boundary records and one law (kernel and opaque constants only); its premises are exhibited at the initiator's receipt of
the reply, where it gives the invariant and the four ceilings at the session that receipt returns, and at the responder's
receipt of the first frame (no compiler-trust axiom). The two are joined on the reply's run: under the receipt's
hypotheses and a bound on the second plaintext, with no new law or per-run premise, the session the receipt returns passes
`Session::invariant` and meets the four ceilings, the initiator's second `encrypt` there returns the bare second frame with
no draw and refines the model's step with no condition, and the session it leaves passes `Session::invariant` and meets
the ceilings (no compiler-trust axiom); a reach exhibits such a run at the real constants under the reply's reach laws,
which are assumed. The responder's `decrypt` of that second message, at its session after the reply, takes two per-run
premises beyond the second message's: the responder's source after its reply holds a draw (for both outcomes), and, for
the success outcome only, the initiator's new ratchet key is not its first. Under the draw premise alone it either refuses
`OutOfOrder` with the session unchanged, exactly when the initiator's new key is its first, or returns the initiator's
plaintext; under both it returns the plaintext and leaves a session that passes `Session::invariant` and meets the four
ceilings. It takes the one draw in either case (and, by reading the code, no KEM operation), adds no law and lists no compiler-trust axiom, and reaches at
the real constants exhibit both outcomes under the same assumed laws. Under the same two per-run premises and a bound
on the plaintext, the responder's next `encrypt`, at the session that receipt returns, returns the bare second reply
frame with no draw, writes only the Triple Ratchet, refines the model's step and leaves a session that passes
`Session::invariant` and meets the four ceilings (no new law or per-run premise, no compiler-trust axiom; a reach at the
real constants under the same assumed laws). The initiator's receipt of that second reply and every later step are not
covered. A successful `encrypt` at every agreement state, the two whose send draws included, keeps `Session::invariant`
and spends one unit of that budget, given the relation after the call, under existing KEM records and one new assumed
size law of encapsulation (used at the sampling state only; its premises there are shown on no run); the only derivation
of that relation composes with the general encrypt refinement, whose AEAD contracts are false of the shipping AEAD by
reading, so for the shipping code it says nothing at any length until those contracts are repaired; its two per-call
records and its headroom are derived, and the composition stated, at every session that passes the invariant, has room
for one operation and refines a model session whose encoder has codewords left, at every agreement state but the
sampling one (where no record is supplied), with no new law and the premises exhibited together at three sessions only,
the established initiator's before and after its first send and the restored responder's after its first receipt
(only the initiator's after its first send holds an encoder). Every refused `encrypt`, `decrypt` and `decrypt_ratchet` keeps the invariant and the whole
budget with no law. A successful `decrypt` and `decrypt_ratchet` at every agreement state and transition, with or
without the agreement's output, keeps `Session::invariant` and spends one unit of that budget, given the relation after
the call and a model step in the in-order scope, under existing records and two new assumed length laws of the KEM
wrapper, and every session `establish_responder` returns passes the invariant with budget for later steps, given the
same of its inner receive. The premises are shown jointly satisfiable only in a toy model on the established initiator's
first send, and on the receive side are derived on one run each with no such theorem; each of those is a single run in
strict alternation, an intermediate scope, not evidence for arbitrary delivery, mixed implementations or arbitrary
accepted stored state, and no run reaches a receive with an agreement transition or output. These preservation results
are conditional and not complete: a successful receive outside the in-order scope (a stored key, a skip, an eviction)
keeps the invariant and the budget under the same hypotheses as the in-order composition, with no witness or run
reaching one; the budget at a session imported from arbitrary bytes is stated, and it is none that acceptance
guarantees (acceptance adds three counter ceilings, each one step above the budget; copies of an established
initiator with a parked clock or an exhausted chain are accepted with no budget in the sense of the uniform premise the
step theorems take, under the round trip's assumed laws); the relation after
each call is a hypothesis of the step theorems, derived on receive only where receive preservation is composed with the
decrypt refinement, for ratchet-type frames in the in-order scope and at every frame, under a decrypt oracle record whose AEAD open clause
is false of the shipping AEAD by reading at long lengths, so it says nothing about the shipping code until that
contract is repaired; and the three new laws are assumed, not accepted as trust. The initiator's first frame delivered to the responder a second time, right after the first
receipt, is refused in the two places it can arrive at that point of the run, with no effect on the session or the store: the responder's `decrypt` at the session its
first receipt returned recognises the repeat, refuses it as out of order, returns that session unchanged and takes one draw,
refining the model's step; `establish_responder` at the store the first success committed refuses it as
`ReplayedLastResort` with the store and the source unchanged, when the bundle names the store's last-resort KEM key and no
one-time curve prekey (no new law, no compiler-trust axiom). The model's side of the second (no relation to the model's
store exists), the one-time path, and a repeat at a later session or of other bytes are not shown. The responder's
reply delivered to the initiator a second time, right after a first receipt that succeeded, is refused by the initiator's
`decrypt` at the session that receipt returned: out of order, that session returned unchanged (so it still passes
`Session::invariant` and meets the four ceilings), one draw taken, refining the model's step, under the receipt's
hypotheses and a per-run premise that the second source holds a draw (no new law, no compiler-trust axiom). A delivery at
a later point, after a first receipt that refused, or of other bytes is not shown.
`decrypt_ratchet_refines_complete` is kernel-checked over the unit's opaque constants (its nine `native_decide` constants
became kernel proofs on 2026-10-21; kernel-checked over opaque constants is not kernel-only); it takes
two laws about `Vec::pop` and `Option::as_mut`, assumed and not proved of the real functions, from which, with three
contract fields, its proof derives the sparse ratchet's two agreements about translated functions (`GAP-REGISTER.md`,
row `SESSION-SPARSE-AGREEMENTS`); the three fields of the contract record it takes that were stronger than the crate
are now stated at the instances the unit passes, and that the real `zeroize` functions return there is assumed; not
checked against the real functions. Its record's two KDF agreements are theorems about the unit's translated KDF, and
`UnitLifecycleKdf.decrypt_ratchet_refines_complete_of_kdf` states the result without them.
The same result is carried through the public `Session::decrypt` on frames that are not initial messages
(`decrypt_refines_ratchet_frame`, on the same axioms), under the same hypotheses and one premise on the input, also in a
form that takes `Session::invariant` and the four counter ceilings; no refinement covers an initial message other than
its size refusal (below).
The message size bound (`message-format.md`, Message size) is enforced first at `encrypt`, `decrypt` and
`establish_responder`, and the translated checks are proved to compute the model's size rule on every input; an input the
bound refuses is refused with the session, the prekey store and the random source returned as given and no draw, refining
the model's refusal, before the terminal, decode, not-a-repeat and prekey-lookup refusals, and an initial frame cannot
carry a ratchet message over the bound, whatever KEM ciphertext length it declares (no law about an opaque operation, no
compiler-trust axiom). That every plaintext a receive returns is at most `MAX_PLAINTEXT_LEN` bytes is shown only for a
result that refines the model's step (which only the refinement results supply, under all their premises, and for a
repeated initial frame none does), and under one assumed law about the AEAD's open, not shown of the real AEAD; a padded toy
AEAD shows that law consistent with the other hypotheses for one result at the reply's receipt (consistency only); the AEAD's totality contracts are not restated for the lengths
the bound allows, so the results that take them stay conditional on them. The earlier lifecycle results take a size
hypothesis where they state an outcome past the checks; on the reply routes it is narrower than the bound, and for reply
plaintexts of 1,048,561 to 1,048,575 bytes no route result covers the outcome.
The Braid's T3 theorems take a live-encoder and an unspliced-stream precondition and, for the receive, the bound `ct1_bounded` on the stored KEM ciphertext; on the eight-leaf session unit they also take the bound `decoders_bounded` on the erasure decoders. `tacenta-proofs/CLAIMS.md` has theorems that every successful send and receive of the Braid keeps both bounds, from a state that also meets a clause about the decoder that makes the stored ciphertext, under an assumed law about the erasure decoder (on the session unit, two laws about `Vec::truncate` and `usize::div_ceil`). The Braid's four KEM refusals (key generation, both halves of encapsulation, decapsulation) are refined against the model's `Failed` transitions under agreements about the KEM wrapper that are assumed, not proved, and the state witnesses for those theorems additionally assume `KemDrawsSucceed` (the real key generation and first encapsulation each succeed for some random draw), which is tested only, by every Braid test that completes an agreement. The KEM wrapper refuses a restored encapsulation state whose coefficients lie outside the bound libcrux states, so the Braid fails closed; that is tested only (`GAP-REGISTER.md`, row `KEM-STORED-STATE-TOTALITY`, open), and no theorem relates a restored Braid state to the model.
`Session::encrypt` and `Session::decrypt` are not proved end to end. The post-quantum ratchet is in the
session path, and sessions and prekey stores serialize.
Identity records (ADR-0009: the identity pair digest, the verification number, the classification and lookup of a key
against a party's records, and initiator establishment under an expectation) are in `tacenta-core/src/sessions/identity.rs`,
outside the translated crates, and are tested only for `tacenta-core`: tests, a fuzz target (`identity_records`, which the
hosted workflow does not run), and 128 vectors that the model generates or checks and the specification-only, project-controlled reader reads. The
model's theorems about them are about the model alone. The application, FFI and SDK layers above the crate have not adopted
them yet, so the product does not use them. The initiator is now
established through that module's `establish_initiator`, which checks the expectation and then calls the leaf's
`establish_initiator_for`; the results above about `establish_initiator_for` are about the leaf function, and that they hold
for the session the wrapper returns is a tested reading of the wrapper, not a proof (`tacenta-proofs/CLAIMS.md`, "Read this
first").
`tacenta-proofs/CLAIMS.md` records exactly what is and is not proven.
`ASSURANCE.md` records where the project stands against the expectations in
ADR-0008, component by component, and what comes next.

## Verify it yourself

The aim of a verification-first library is that you do not have to take its
word for it. This one does not yet meet that aim in full:
`tacenta-proofs/LIMITATIONS.md` lists what a reader must still trust, and
`ASSURANCE.md` lists what no one outside the project has checked. `tacenta-proofs/CLAIMS.md` states each claim;
`tacenta-proofs/REPRODUCING.md` is how to rebuild the proofs, and
`tacenta-test-vectors/README.md` ("Regenerating the protocol vectors") is how
to check the committed vectors against the model. The model and the
model-layer proofs reproduce on any machine, and the committed Rust-to-Lean
translation with its T1/T3 proofs builds in the public `translation` CI job.
Only regenerating that translation from the Rust needs the pinned
Charon/Aeneas toolchain, which runs outside this repository (see below); the
release and archive digest are stated in `tacenta-proofs/CLAIMS.md` so that
step can be reproduced elsewhere.

## Building and checking

One command runs the gate: `bash tooling/ci.sh`. The public CI
(`.github/workflows/ci.yml`) runs the same steps on every push and pull
request, split into jobs so a failure names its cause. The gate is: the
workflow, proof-hygiene, label, vector-schema and authentication-boundary
checks under `tooling/` (with the workflow checker held to its own case files
under `tooling/tests/`); the sign-off check, which reads the commits a branch
or pull request adds on top of main (CONTRIBUTING.md); the Lean
model build and the model-layer proofs with
their `sorry` scan; the attestation check; the committed vectors regenerated
from the model and compared; the Rust crates (format, lint, tests,
property-based decoder tests, and the KEM, Braid and lifecycle tests again on
libcrux's portable ML-KEM backend) with a dependency advisory audit, a compile
check on the minimum supported Rust version, a 32-bit compile check and one 32-bit test run, and the
constant-time disassembly gate (the release assembly of the two hand-written
constant-time functions, read for conditional branches, and the key derivation's,
compared with a reviewed inventory); and the committed
Rust-to-Lean translation with its T1/T3 proofs, built, scanned for
`sorry`, and checked for any theorem that takes one of the five evidence records
of the lifecycle dispatch layer that are recorded as false or empty (this does not
show the remaining records satisfiable: `GAP-REGISTER.md`, row
`DISPATCH-EVIDENCE-VACUITY`, stays open). In the workflow a pull request reuses the Lean build outputs of the
newest successful push to main with the same toolchain and dependency pins, and
rebuilds only what its changes invalidate (each part of the translation's check restores the same outputs and
rebuilds for itself). A module that did not change is not
re-elaborated on the pull request: the messages main's build logged for it, which
the `sorry` scan and the axiom comparison read, are replayed. Every push to main
builds from nothing, and every run replays the modules under `Translation/`,
`Proofs/`, `Model/` and `Properties/` through the kernel. Pull requests run on
GitHub-hosted machines; a push to main runs the two Lean jobs on a self-hosted
runner that GitHub lets only this workflow, as it is on main, use.

Before each commit, `bash tooling/fast.sh` is the quick check, a few minutes where the gate takes much
longer. It runs `bash tooling/ci.sh --fast`, which is every step of `ci.sh` above the line that file marks
(the workflow, proof-hygiene, label, vector-schema, traceability and authentication-boundary checks, the
generated-unit checks, the preflight of the lifecycle proof modules, the offline lockfile check, the specification-only,
project-controlled reader, the sign-off check, and the case files that hold each of them; seven slow case files among them, the
workflow checker's, the container regeneration's, the lockfile check's and those of the assurance manifest,
receipts, evidence pack and ledger receipt,
run only with `--deep`, which a change under `tooling/` or `.github/` or to `regenerate-in-container.sh`
turns on, and are otherwise listed as not run), and then, for the diff against `origin/main` (committed, staged, unstaged and new files; `--base REF`
names another base), `cargo fmt --check`, `cargo clippy` and `cargo test` for the Rust packages whose files
changed (the whole workspace when a `Cargo.toml` or `Cargo.lock` did) and `lake env lean` for each changed
Lean module under `tacenta-model`, `tacenta-proofs` or the translation, and, when a file under `tooling/` or
`.github/` changed, the gate-inventory check. It continues past a failing step,
exits non-zero if any failed, and ends with what ran, what failed, what it skipped, a list of what it did not
run and its wall time. A step the diff asks for and the machine cannot run (no `cargo`, no `lake`, no build of
the Lean project) is printed as a SKIP and ends the run as "ok WITH SKIPS"; with `GITHUB_ACTIONS` set it is a
failure. Changed Rust that no fast check reads (a fuzz workspace, the vendored patches, a toolchain, clippy,
rustfmt, deny, `.cargo` or nextest configuration in a workspace or at the repository root) is listed under NOT CHECKED and ends the run as "ok WITH
UNCHECKED". On the laptop it was measured on, with no change the run took about a minute and a half (94 s; 203 s
with `--deep`), nearly all of it the cheap section; the diff-scoped steps added from a few seconds (three Lean
modules) to under a minute (a small Rust crate, the core crate) in the earlier measurements, and a Rust package
with long tests takes what its tests take. It does not run the Lean model,
proofs and translation builds with their `sorry` scans, the attestation check and its negative cases, the
vector currency check, the packages that depend on one it touched, the minimum-version, 32-bit,
advisory-audit and fuzz steps, the steps only the workflow runs, or any hosted job, and `lake env lean` checks
one module against the build it finds, not the modules that import it. A pass from it is not a pass of the
gate: run `bash tooling/ci.sh` and read the hosted CI before a merge. `bash tooling/fast.sh --plan` prints what
it would run, and `FAST_PRE_PUSH=1` makes the pre-push hook run it before each push (CONTRIBUTING.md).

The full gate and the gate controls check their tools before anything else. `bash tooling/ci.sh` (without
`--fast`) needs git, python3, cargo with its rustfmt and clippy components, and lake; `bash
tooling/tests/run-gate-controls.sh`, the controls the hosted `checks` job runs as `checks_41`, needs git, python3
and cargo, because the lockfile check's cases run the real cargo. Each calls `tooling/check-gate-prerequisites.sh`
first and, when a tool is missing or does not answer `--version`, fails at its first line, naming the tool and how
to provide it, before any step runs; nothing is skipped in its place. `lake` is asked in `tacenta-model`, whose
`lean-toolchain` file chooses Lean, because elan as `tooling/install-elan.sh` installs it has no default toolchain;
if that pinned toolchain is not installed yet, elan fetches it during the check (under the download retry below),
as the first `lake build` would. To run the controls in a clean environment, keep cargo on PATH:

    env -i HOME="$HOME" PATH="$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin" bash tooling/tests/run-gate-controls.sh

With an empty `HOME` the rustup proxies find no toolchain, so put the toolchain's own `bin` directory
(`$(rustc --print sysroot)/bin`) on PATH instead. On a machine without cargo, `bash tooling/fast.sh` (and `bash
tooling/ci.sh --fast`) is the reduced check: it skips the lockfile check with a line saying so, ends "ok WITH
SKIPS", says it is not the gate, and a pass from it is not a pass of the gate or of the controls.

Downloads in the workflow are retried only when they fail for a transient network reason. The elan archive and
the Lean toolchain the packages' `lean-toolchain` files pin (both fetched by `tooling/install-elan.sh`, so the
build steps after it no longer download Lean), the actionlint archive and Mathlib's cache (`lake exe cache get`)
are fetched under `tooling/retry-download.sh`: at most four attempts, with waits of 15, 30 and 60 seconds, each
attempt's output printed and numbered, and only after a transient failure. For curl that is its exit code alone:
5, 6, 7, 18, 28, 35, 52, 55 or 56 (a name that did not resolve, no connection, a transfer cut off, a time-out, a
TLS connect error, an empty reply, a send or receive failure); any other code, such as 22 for an HTTP error
status or 60 for a certificate that did not verify, is not retried whatever the output says. For elan and Lake it
is a message naming an error during download, a connection reset, an SSL connect error, a time-out, a transfer
closed early or a partial file, matched byte by byte. The command runs with `LC_ALL=C` and `LANG=C`, so the C
library's error text in elan's and Lake's output (for example "Connection reset by peer") is the untranslated
English these words are matched against. A digest or integrity failure, or any other failure, is not retried and
keeps its exit status; the pinned elan release and
digest, the pinned Lean release and the download sources are unchanged, and the digest checks still run once on
what was fetched. A `lean-toolchain` file that names anything other than a release (`leanprover/lean4:vX.Y.Z`) is
refused rather than fetched.

The two do not run exactly the same set, and the difference is stated
rather than papered over. Six of those steps need tooling the workflow
installs and a developer's machine may not have; the workflow always runs
them, and the script skips each one it cannot run and prints a line saying
so: the advisory audit (`cargo-audit`), the MSRV check (a 1.87 toolchain),
the 32-bit check (the armv7 target), the Linux halves of the constant-time
disassembly gate (the x86_64 and aarch64 Linux targets; the host is always
read), its key-derivation half (the pinned nightly toolchain
`tooling/ct-baselines/rust-toolchain.txt` names), and the translation build (the translation's Mathlib cache, which is
the heavy one). In the other direction
the script runs three steps the workflow does not: the interoperability
harness, which is not in this public tree and skips here, the fuzz smoke
run, which needs `cargo-fuzz` and a nightly toolchain, and the offline lockfile check
(`tooling/check-lockfiles.sh`). The advisory audit ignores one advisory, RUSTSEC-2026-0620 against
`curve25519-dalek`, whose affected backend the locked version compiles only with a nightly compiler;
[`tacenta-core/DEPENDENCY-ADVISORIES.md`](tacenta-core/DEPENDENCY-ADVISORIES.md) says why, what a consumer who
builds with nightly must know, and what the check of that exception (`tooling/check-advisory-exceptions.py`) does
and does not see. The check runs before the audit in the script and in the workflow's audit job. It fails when a
condition of the exception no longer holds (the ignore list, the locked version, a forced backend, a missing
`rust-toolchain.toml` at the root or one that names a toolchain other than stable, a patched `curve25519-dalek`, a nightly toolchain named outside the listed files, a release build) and
fails closed when it cannot read the tree; its cases (`tooling/tests/run-advisory-exceptions-cases.sh`) run in the
workflow through `run-gate-controls.sh`. The lockfile check finds every `Cargo.lock` in the checkout with git (tracked, or new and
not ignored) and runs `cargo metadata --locked --offline` in its directory, so a manifest change whose lockfile
was not updated fails here and not only in a hosted `--locked` build, including the fuzz workspace's, which no
hosted job builds. It needs `cargo` and a cargo registry cache that already holds the locked packages (any
earlier build or `cargo fetch --locked` fills it) and fetches nothing. A lockfile the cache cannot resolve, or
every lockfile when there is no `cargo`, is skipped with a line naming its directory, and `tooling/fast.sh` then
ends "ok WITH SKIPS"; with `GITHUB_ACTIONS` set the skip is a failure. A manifest edit that needs a package or a
version the cache does not hold (a new dependency, or a raised version requirement of one the lockfile pins) is
such a skip, not a failure, although the lockfile is stale: the check is only as strong as the cache is warm. A lockfile whose only stale entries are
path packages is accepted, as cargo's `--locked` accepts it. Its cases (`tooling/tests/run-lockfile-check-cases.sh`)
run in the workflow through `run-gate-controls.sh`; the workflow's own `--locked` builds give the same verdict
for the workspaces they build. The workflow also runs steps the
script does not: the SPQR erasure regression (`rust_spqr_erasure`), the KEM, Braid and
lifecycle tests on libcrux's portable backend (`rust_portable_kem`), the 32-bit run of
`tacenta-core/tests/decrypt_premises.rs` on `i686-unknown-linux-gnu` (`i686_premises`, in the
`armv7` job), the receipt writers and the aggregation job, which downloads the evidence pack it uploaded and
verifies that copy against the commit. Both run the negative cases of the attestation check
(`tacenta-proofs/scripts/check-attest-negatives.sh`), but in different shapes: the script runs them on one
machine's cores, and the workflow splits them over sixteen machines (the `attest-negatives-slice` matrix), with
a further job (`attest-negatives`) that prints the script's final line only when the sixteen slices are the
slices of one run of the commit under test, their shards together pass the check the script makes on one
machine, and the walk has exactly the number of cases pinned in
`tacenta-proofs/scripts/attest-negatives-case-count.txt` (the pinned count catches a walk cut short or padded,
not a case replaced by another; a change that adds or removes negative cases updates that file to what
`ATTEST_NEGATIVES_COUNT=1 bash tacenta-proofs/scripts/check-attest-negatives.sh` prints). That job runs whatever
the matrix gave and is designed to fail at its first step when a slice failed, rather than be skipped; the
controls of the workflow checker confirm the shape, and a hosted run has shown it: on the push run for commit
8491b6bf (2026-10-23) all sixteen slices failed, and the job reported failure under its own name, its first step
failing and the steps after it skipped. It is not one of the contexts branch
protection requires on main, and making it one is a repository setting; until then a failed slice blocks a merge
through the required `assurance-receipts` job, whose collector refuses the missing receipt. The translation's
`tacenta-proofs/scripts/no-sorry.sh` likewise runs whole in the script and in parts in the workflow. The script
is a list of named phases; each job of the `translation-part` matrix runs one part of
`tacenta-proofs/scripts/no-sorry-parts.txt`, that is the three package builds with their `sorry` scans (which
every part runs, since every other phase reads what they built) and the part's own phases, and the `translation`
job prints the line a whole run ends with (`no-sorry: all N phases passed`) only when the part directories are
exactly the parts of the partition, each made on the commit under test by the same script and parts file from a
clean checkout, on one toolchain and one restored build cache, with every phase passed, and together run every
phase once and every control of the initial dispatcher's check once (that check is split eight ways). A pull
request runs sixteen parts on GitHub-hosted machines; a push to main runs one part with every phase as one job
on the self-hosted runner group, as the job did before the split, and only that part saves the build outputs
pull requests restore. If the parts of one run restored different build outputs (main saved newer ones while
they were starting), the combiner refuses them; "Re-run failed jobs" combines the same parts again, so the run
needs "Re-run all jobs" or a new push. A step of the `checks` job
(`tooling/check-no-sorry-parts-coverage.py`) fails, in the `checks` job, which runs beside the hosted
parts and does not hold them back, when a phase of the script is in no part of a partition or in two,
when a slice of the sliced check is missing or repeated, or when the workflow's matrix names a part
the parts file does not have or leaves one out, or the part job could skip a leg or a step (a matrix
`exclude`, a job `if`, a step `if` other than the one that step has today, `continue-on-error` on
the job or a step), and then the `checks` job fails, and with it the run; its cases are
`tooling/tests/run-check-no-sorry-parts-coverage-cases.sh`. The `preserve` part groups the phases
that prove the session invariant is kept across a send or a receive (`send-preservation`,
`encrypt-preservation`, `receive-preservation`, `decrypt-preservation` and `out-of-order-receive`)
by kind and not by length: in one pull-request run they took 145, 1,102, 556, 587 and 140 s on
GitHub-hosted machines, 2,530 s in all, run one after another in one job. A part can be declared
with no phase yet (`-` in the parts file, as `conversation` is): it has no job and no directory,
the matrix does not name it, and the combiner expects none; the check refuses a matrix that names
it, and refuses the workflow once the part is given a phase until the matrix names it. The entry
for `conversation` returns when its first phase exists, by adding the name to the matrix (and to the
pinned form); reverting the deferral commit would also bring back its older check and combiner rules.
The `translation` job keeps its name and its receipt, runs whatever the matrix gave, and is designed to
fail at its first step when a part failed, rather than be skipped; the controls of the workflow checker confirm
the shape, and none of this matrix has yet run on GitHub. The `translation` receipt records that guard and the
combiner; the steps of each part (the elan install, the Mathlib fetch and, on the self-hosted runner, the
clone from local mirrors) are in no receipt and no manifest: a failed one fails its part, which the guard
refuses, and which of them ran is in that job's log. Each part writes its own manifest and its own log, and
the combiner checks the log for consistency with the manifest (one closing line per phase, each with status
0, and no `::error::` or `WRONG` line), not that it is the log of that run: like a manifest, a part directory
made to look right by something other than the script is not detected; the hosted run of the matrix
and the combiner is not checked by any local control (`tooling/tests/run-no-sorry-parts-cases.sh` holds the
combiner's refusals on stubbed phases). One pull-request run starts about 40 jobs at once (sixteen attestation
slices, sixteen translation parts and eight other jobs), and GitHub's Team plan, the organisation's plan when
this was written, runs 60 hosted jobs at once, so two runs at the same time queue. So a green local run is the gate above less the
steps it printed a skip line for, and it has not run the steps only the
workflow runs.

| Prerequisite | Version | Used by |
| --- | --- | --- |
| Rust toolchain (`cargo`, `clippy`, `rustfmt`) | stable; `rust-toolchain.toml` at the root makes it the default of every cargo run in the checkout through rustup, so its components and targets are the ones that count | the Rust crates and the vector runner |
| `rustup toolchain install 1.87` | 1.87, the `rust-version` every crate names | the MSRV compile check; skipped locally when absent, failed in CI |
| `cargo-audit` (`cargo install --locked cargo-audit`) | any current release | the advisory audit; skipped locally when absent, failed in CI |
| `rustup target add armv7-linux-androideabi` | matching the toolchain | the 32-bit compile check; skipped locally when absent, failed in CI |
| `rustup target add x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu` | matching the toolchain | the constant-time disassembly gate (`tooling/check-constant-time-asm.sh`), which reads the release assembly of `mac_eq` and `calculate_key_pair`; the host is always read, a missing Linux target is skipped locally, and CI fails unless both are present |
| `rustup toolchain install nightly-2026-07-15 --profile minimal` (and `--target` each Linux target to read) | the toolchain `tooling/ct-baselines/rust-toolchain.txt` names | the same gate's key-derivation half, which builds `tacenta-kdf` alone with that toolchain and compares its inventory with baselines read from it; skipped locally when absent, failed in CI |
| Lean, through elan | the version `tacenta-model/lean-toolchain` and `tacenta-proofs/lean-toolchain` name (v4.31.0) | the model, the proofs, vector regeneration, and the differential harness the vector runner drives (`tacenta-model/Difftest.lean`) |
| the translation's Mathlib cache (`cd tacenta-proofs/translation && lake exe cache get`) | the commit `tacenta-proofs/translation/lake-manifest.json` pins | the translation build and its `sorry` scan; skipped when the cache has not been fetched (the test is for a built `Mathlib.olean`, not the package directory) |
| `python3` with PyYAML (`pip install pyyaml`) | 3.8 or later | the `tooling/` checks; PyYAML is for the workflow check, which skips locally without it and fails in CI |
| `git` | any | the vector-currency diff |

Individual pieces can be run on their own: `cargo test --locked --workspace`
in `tacenta-core`; `cargo test --locked` in
`tacenta-test-vectors/runners/rust`, whose differential harness also needs
`lake build` in `tacenta-model` and says so when it skips for want of it;
`lake build` in `tacenta-model`; `scripts/verify.sh` in `tacenta-proofs`. CONTRIBUTING.md has the pre-push
hook that runs the cheapest of the checks before a push leaves the machine.

A new lifecycle proof module is wired into the gates by
`tacenta-proofs/scripts/new-lifecycle-module.py`: `scaffold` creates the module (with the two pretty-printer
options that make its statement pins print whole) and its negatives script from
`tacenta-proofs/scripts/templates/` (the negatives template carries the helpers the other lifecycle negatives
scripts share, and `check-negatives-control-counts.py` holds it to them) and makes every edit to the shared files
that does not depend on theorem names (the audit import, the `no-sorry.sh` phase and its part, the proof-script
cases, the parts runner's stub, the script's entry in `negatives-control-counts.json` and its name in the count
gate's case runner, the gate
inventory and mutations, the obligations list), and `pins`, once the proof is written, writes its pins section with
`tacenta-proofs/scripts/genpins.py` and puts its names on the four lists of `attest.py` and in the attestation
negatives, moving the pinned case count by the cases it adds. Each new entry goes after the entry its name sorts
after, and the shared lists are kept one entry per line (`python3 tooling/reflow-shared-lists.py --check`, run in
CI), so two branches that each add a module change different lines. The prose is not written for you: the tool
marks what it adds with `SCAFFOLD-TODO`, and `python3 tooling/check-proof-module-preflight.py <Module>` (run on
every lifecycle module by `tooling/ci.sh` and in CI, step `checks_42`, against
`tooling/proof-module-preflight-baseline.json`, the findings that were in the tree when it was introduced, and
failing there on errors only; a key that no longer occurs fails there, and a key added later must occur and needs its own reason of at least 40 characters and six words, whose meaning only review judges; a private-term key cannot be checked in CI and is not added) refuses the marker, a module with no `CLAIMS.md` section or no negatives
script, a negatives script missing the names and call sites of the hardened mechanism (a structural check: the script is not run, and
a stub that calls them only in dead code passes it), a
count in the prose that does not match the pins or the controls (only counts written in the forms it reads:
"each of the N results (or theorems) carries (or has) an axiom pin", "each of the N definitions" and "of the other
N results, A rest on `propext`, `Classical.choice` and `Quot.sound` alone ... and [the other] B on", which on main
reach 13, 12 and 8 of the 19 lifecycle sections that have pins; any other "[of] the other N
results/theorems/definitions/lemmas", "[of] the other N,", "of the N results/theorems" or "each of the N
results/theorems/definitions/lemmas" in such a section is a warning, seven of them on main), and a plan identifier, planning path or
attribution line in the module's text, and warns when the module's not-shown list misses an item of its
`CLAIMS.md` section. A local list of further terms to keep out can be named with the environment variable
`TACENTA_PRIVATE_TERMS_FILE` (a file outside the tree, one term per line); without it that part is skipped, and CI
does not set it. After a merge, `bash tooling/regenerate-generated.sh` resolves the conflicts in the shared lists
that are only two insertions at one place (`tooling/resolve-insertion-conflicts.py`, which refuses anything else
and any entry that would appear twice), writes the generated files (the manifests, `GATE-INVENTORY.md`,
`tooling/required-steps.json`) again from the merged tree, runs their checks, the structural checks of the
shared lists and `tooling/check-landing.sh` (the inventory rows and the obligations section this tooling added,
listed in `tooling/landing-rows.txt`, are still there), and refuses while anything else is unresolved. A conflict
in a shared list that is anything other than two insertions (an edit on one side, prose on both) is left to be
resolved by hand. `bash tooling/check-merge-exactness.sh <merge>`
compares a merge with git's own merge of its two parents: a file where it differs and git merges cleanly fails,
and a file resolved by hand is listed to be read, so an edit that adapts the merged tree goes in a commit of its
own after the merge. None of these runs Lean in CI: their controls stub it.

Three things run outside this repository, and the gate says so rather than
pretending to run them. **Regenerating the Rust-to-Lean translation** needs
the pinned Charon and Aeneas release, which is a linux-x86_64 binary that
runs on a dedicated runner; the committed translation is what the public
`translation` job checks, and `tacenta-proofs/CLAIMS.md` records the release
and its digest so the regeneration can be reproduced elsewhere;
`tacenta-proofs/scripts/regenerate-in-container.sh` repeats it by hand in a
container and compares the result with the committed files.
**Coverage-guided fuzzing** needs `cargo-fuzz` and a nightly toolchain and
runs for hours, so the search is a nightly job on private infrastructure;
`tooling/fuzz-smoke.sh` replays the committed corpus when the tooling is
present, and `tacenta-core/fuzz/README.md` describes the targets. **Timing
measurements** need a dedicated machine, since a job co-scheduled with other
load on a shared hosted runner cannot tell a leak from noise;
`tacenta-core/tests/timing.rs` carries the tests, run by hand or by a nightly
job outside this repository, and `tacenta-proofs/LIMITATIONS.md` states what
is and is not established about constant-time behaviour. None of the three
changes what the public gate proves; each is named here so that a reader
knows what a green badge does not include.

## Provenance

tacenta-core is a clean-room implementation. Its inputs are the published
Signal Protocol specifications, pinned by SHA-256 in
`tacenta-test-vectors/conformance-manifest.md`; the standards those
specifications cite; this project's own specification, model, and vectors; and,
where a published specification leaves a wire-level convention to the
implementer, black-box observation of a pinned build of a third-party
implementation under the interoperability research boundary (ADR-0003,
ADR-0005), with each such value and its provenance recorded in
`tacenta-spec/CONSTANTS.md`. libsignal's source code, tests, fixtures, schemas,
and internal documentation are not inputs to this project. The public API is
independently designed and does not reproduce libsignal's.

This tree contains no libsignal implementation source, compiled libsignal
objects, reference-adapter implementation, research transcripts, or
libsignal-derived fixtures.

Test data only: NIST's ACVP sample vectors for ML-KEM, vendored unchanged under `tacenta-core/tests/data/acvp-ml-kem/`, with their notices and provenance in that directory's `PROVENANCE.md`.

## License

Apache-2.0. See `LICENSE`.

The NIST test data and the fixture derived from it, identified in `NOTICE`, retain their accompanying notices and terms; see `tacenta-core/tests/data/acvp-ml-kem/PROVENANCE.md`.

## Trademarks and non-affiliation

tacenta-core and Tacenta are not affiliated with, endorsed by, or sponsored by
Signal Messenger LLC or the Signal Foundation. "Signal" and "libsignal" are used
only to name the published protocols and the third-party software they refer to.

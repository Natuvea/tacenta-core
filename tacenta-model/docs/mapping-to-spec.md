# Mapping to spec

How each part of the model corresponds to tacenta-spec. Every model definition is
written from the named spec page, not from any other implementation's source.
One definition also draws on this project's own implementation:
`Model/Triple.lean` says in its header that it is written from
`tacenta-spec/protocol/triple-ratchet.md` *and* from
`tacenta-core/triple/src/lib.rs`, because the clone-candidate-commit shape is
an implementation decision the spec page does not carry. That is our own code,
so no third-party boundary is involved; the consequence is that `UnitTripleT3`
refines the crate against a model transcribed from it, which is less
independence than the other tiers have.

## Double Ratchet

Source page: `tacenta-spec/protocol/ratchet.md`.

| Spec section | Model definition | File |
|---|---|---|
| Derivations, KDF_CK | `kdfCk` | `Model/State.lean` |
| Derivations, KDF_RK | `kdfRk` | `Model/State.lean` |
| Derivations, message-key expansion | `messageKeys` | `Model/State.lean` |
| State | `State`, `Header` | `Model/State.lean` |
| The symmetric-key ratchet | `deriveChain`, the chain step in `send`/`receive` | `Model/State.lean`, `Model/Ratchet.lean` |
| The Diffie-Hellman ratchet | `dhRatchet` | `Model/Ratchet.lean` |
| Message format (header contents) | `Header`, built in `send` | `Model/Ratchet.lean` |
| Sending and receiving | `send`, `sendDetailed`, `SendRefusal`, `receive`, `receiveDetailed`, `ReceiveRefusal`, `trySkipped` | `Model/Ratchet.lean` |
| Skipped keys, MAX_SKIP | `skipMessageKeys`, `skipMessageKeysDetailed`, `maxSkip` | `Model/State.lean`, `Model/Ratchet.lean` |
| Session initialisation | `initSender`, `initReceiver` | `Model/Ratchet.lean` |

The primitives the spec's Derivations section composes are computed concretely in
`Model/Sha256.lean` (SHA-256) and `Model/Kdf.lean` (HMAC, HKDF), each anchored to
the standard vectors the spec's Sources cite. Diffie-Hellman agreement and the
AEAD are held at the trusted boundary; see `abstraction-boundary.md`.

## The erasure code

Source pages: `tacenta-spec/protocol/mlkem-braid.md` and
`tacenta-spec/protocol/session-persistence.md`. `Model/Erasure.lean` is
imported by the vector generator, the axiom audit and
`Model/PersistedState.lean`, which reads integers with it;
`Model/Braid.lean` keeps the code at its contract.

| Spec section | Model definition | File |
|---|---|---|
| The erasure code, Chunks | `chunkCount`, `chunks`, `element` | `Model/Erasure.lean` |
| The erasure code, Codewords | `codeword`, `Encoder.new` (at most the first 65,536 chunks), `Encoder.advance`, `Encoder.nextCodeword`; the cap changes no codeword issued: `Encoder.new_issue_nextCodeword` | `Model/Erasure.lean` |
| The erasure code, Decoding | `Decoder.new`, `Decoder.add`, `Decoder.chunk`, `Decoder.message` | `Model/Erasure.lean` |
| Erasure coder sub-formats | `Encoder.toBytes`/`ofBytes`, `Decoder.toBytes`/`ofBytes`; `Encoder.ofBytes_toBytes` | `Model/Erasure.lean` |
| Semantic rules of the leaf formats, Erasure encoder and decoder | `Encoder.invariant`, `Decoder.invariant`; `Encoder.new_issue_keeps` | `Model/Erasure.lean` |

The field arithmetic and the interpolation beneath it are `Model/Gf65536.lean`
and `Model/Polynomial.lean` (`interp`).

## The persisted states

Source page: `tacenta-spec/protocol/session-persistence.md`.
`Model/PersistedState.lean` is imported by the vector generator, the
differential harness and the axiom audit. Three of its six states are the
ones the operations run on, with no field added: `Model/State.lean`'s,
`Model/SparseRatchet.lean`'s and `Model/Triple.lean`'s. The Braid's is its
own, because the stored format's erasure coders are `Model/Erasure.lean`'s
byte-level ones where `Model/Braid.lean` holds the code at its contract, and
because two of its fields have no model at all (below).

| Spec section | Model definition | File |
|---|---|---|
| Ratchet state | `RatchetState.toBytes`, `RatchetState.ofBytes`, `optKeyBytes`/`readOptKey`, `labelsByte`/`readLabels`, `entryBytes`/`readEntry` | `Model/PersistedState.lean` |
| Sparse ratchet state | `SparseState.toBytes`, `SparseState.ofBytes`, `directionByte`/`readDirection`, `chainBytes`/`readChain`, `chainsEntryBytes`/`readChainsEntry`, `skippedBytes`/`readSkipped` | `Model/PersistedState.lean` |
| Semantic rules of the leaf formats, Ratchet state; Stored curve public keys | `RatchetState.invariant`, `RatchetState.keysCanonical` (with `Model.Messages.canonicalKey`) | `Model/PersistedState.lean` |
| Semantic rules of the leaf formats, Sparse ratchet state | `SparseState.invariant`, `SparseState.satAdd` | `Model/PersistedState.lean` |
| Triple ratchet state | `TripleState.toBytes`, `TripleState.ofBytes`, `lenPrefixed`/`readLenPrefixed` | `Model/PersistedState.lean` |
| Semantic rules of the leaf formats, Triple ratchet state | `TripleState.invariant`, `TripleState.rolesAgree`, `TripleState.startedAsSender` | `Model/PersistedState.lean` |
| Braid (the tag table, the epoch, the authenticator, the length-prefixed fields) | `BraidState.toBytes`, `BraidState.ofBytes`, `FieldKind`, `kindsOfNat`/`fieldKinds`, `fieldOk`, `readFields`, `BraidState.largestEpoch` | `Model/PersistedState.lean` |
| Semantic rules of the leaf formats, Braid | `BraidState.invariant`, `BraidState.fieldsOk` (every rule that applies; the `key_pair` content clause of tags 1 to 4 is scoped to a reader with the KEM layout, and this model is outside that scope, below) | `Model/PersistedState.lean` |
| Prekey store (v1 through v5 read, v5 written; the one-time, one-time-KEM and retired sub-formats; the replay record and fail-closed legacy markers) | `PrekeyStoreState.toBytes`, `PrekeyStoreState.ofBytes`, `readSeen`, `readLegacyBlocked`, `readPrev`, `readKemOneTimes` | `Model/PersistedState.lean` |
| Prekey store, Semantic rules | `PrekeyStoreState.invariant`, `ids`, `recordOk`, `kemPairsSized` (five of the page's six rules, and of `kem_pair`'s four clauses only the length; `identity_public` is held to the identity-key rule, `Model.IdentityKey.valid`, below; the signature rule is not stated -- the model has no signatures; `legacyBlockedOk` states the marker rules of Legacy markers) | `Model/PersistedState.lean` |
| Prekey store, Legacy markers (what migration writes, the ascending list, what a v5 reader refuses, how a marker leaves) | `PrekeyStoreState.migratedLegacyBlocked` with `migratedLegacyBlocked_current` and `migratedLegacyBlocked_retired`, `legacyBlockedOk`, `strictlyAscending`; the operations' effect on the list in `PrekeyOperations.legacyBlockedAfterKemRotation` and the `*Ok` relations; the fail-closed lookup in `Model.Lifecycle.responderKemPair` over the same list | `Model/PersistedState.lean`, `Model/PrekeyOperations.lean`, `Model/Lifecycle.lean` |
| Session (the layout, both halves length-prefixed, the two optional fields) | `SessionState.toBytes`, `SessionState.ofBytes`, `readOptField`, `readPending` | `Model/PersistedState.lean` |
| Session, Semantic rules | `SessionState.invariant`, `epochsFollow`, `adOriented`, `rolesAgree`, `notBothRoles`, `optionalShapes`, `keysCanonical` (which holds the two identity keys to the identity-key rule, `Model.IdentityKey.valid`, and the pending ephemeral key to canonical encoding; seven of the page's eight; the first, that `ratchet_private`'s public half is the classical ratchet's `dhs_pub`, is not stated -- the model does not compute the curve) | `Model/PersistedState.lean` |
| Rejection: "wrong version", "short or malformed", and the session's "inconsistent" | `Refusal` | `Model/PersistedState.lean` |
| Principles, Canonical and length-prefixed; Validated, not only parsed | `RatchetState.ofBytes_toBytes`, `SparseState.ofBytes_toBytes`, `TripleState.ofBytes_toBytes`, `BraidState.ofBytes_toBytes` (a state that keeps the rules and fits its fields reads back from its bytes); `RatchetState.ofBytes_ok`, `SparseState.ofBytes_ok`, `TripleState.ofBytes_ok`, `BraidState.ofBytes_ok` (a state a reader accepts keeps the rules, fits its fields, and is written as the bytes it was read from) | `Model/PersistedState.lean` |

One point the page leaves to the implementation, so no vector depends on it.
A buffer too short for its fixed fields whose version byte is not `0x01` is
refused as a wrong version, because the reader reads the version byte first
(session-persistence.md, Rejection, allows either refusal).

The operations stop at the ceilings ratchet.md and sparse-pq-ratchet.md state,
so no state they produce holds a counter its format cannot write:
`Model.Ratchet.send` refuses at `ns = u32::MAX` and `Model.Ratchet.receive`
past `nr = u32::MAX` (`Model.State.u32Max`); `Model.State.ageStore` stops the
clock at `u32::MAX - 1` (`Model.State.maxEvents`);
`Model.SparseRatchet.advance` refuses the step onto epoch `u64::MAX` and
`Model.SparseRatchet.send` a send past a chain's counter at `u64::MAX`
(`Model.SparseRatchet.u64Max`). The range lemmas are
`Model.Ratchet.send_ns_le`, `Model.Ratchet.receive_events_lt`,
`Model.SparseRatchet.advance_epoch_lt` and `Model.SparseRatchet.send_number_le`,
and the persistence vectors pin each ceiling.

The Braid's model stops at the epoch ceiling mlkem-braid.md (Failure) and
session-persistence.md (Principles) state: `Model.Braid.receive` refuses, in
transitions (5) and (13), the step onto epoch `u64::MAX` and goes to `failed`
(`Model.Braid.u64Max`). In `EkSentCt1Received` it refuses when `ct2`
completes, before decapsulating; in `Ct2Sampled`, before reading the message.
The range lemmas are `Model.Braid.receive_epoch_lt`,
`Model.Braid.receive_advance_lt` and `Model.Braid.receive_output_epoch_lt`,
and the two refusals are `Model.Braid.receive_ct2Sampled_at_ceiling` and
`Model.Braid.receive_ekSentCt1Received_at_ceiling`.

The stored format is what makes that ceiling pinnable, and both halves of it
are now pinned. The reader's half is `BraidState.ofBytes` refusing a stored
epoch of `u64::MAX`. The transitions' half is driven from stored bytes through
the model's own `receive`: `Model.Braid.receive_ct2Sampled_steps` and
`receive_ct2Sampled_at_ceiling` say that the two transitions out of
`Ct2Sampled` read the stored epoch and the message and nothing else -- neither
the KEM nor the encoder the state holds -- so `BraidState.toCt2Sampled` and
`BraidState.ofBraid` can put a stored state back into the machine and take its
answer out again. That is the one place a stored Braid can be run, and it is
enough for the ceiling.

**The model's encoder has no last index.** `Model.Braid.Encoder` numbers its
codewords without end, so the model does not state what a state sends when its
encoder has none left (mlkem-braid.md, Encoder lifetime), and no vector covers
it. `tacenta-core/tests/braid_sends_with_no_codeword.rs` tests the Rust there.

**What the Braid's model does not state, and why it conforms anyway.** For
tags 1 to 4 the page also requires the `header` and `ek_vector` inside the
stored `key_pair` to pass the KEM split's validation, and **scopes that clause
to a reader that knows the key pair's layout.** Where those two sit inside the
11,872 bytes is `libcrux-ml-kem`'s layout, which the page does not define and
ADR-0006, point 5, delegates. `BraidState.fieldOk` therefore checks
`key_pair`'s length and accepts it, which is exactly what the page asks of a
reader outside the scope, so the model conforms here rather than falling
short. For those four tags it still accepts stored states `tacenta-braid`,
which has the layout, refuses. No vector generated here accepts one and the
differential harness offers none: a state whose key pair fails the clause has
no single conforming verdict, since a reader inside the scope refuses it and
one outside accepts it. The conformance manifest and `ASSURANCE.md` record
this. `encaps`, by contrast, is checked for its length and nothing else by the
page itself, for every implementation, so tags 7 to 9 are modelled in full.

## The identity-key rule

Source page: `tacenta-spec/protocol/identities-and-devices.md`, "Accepting a
signed statement", check 6. `Model/IdentityKey.lean` is written from that page
and RFC 8032, section 5.1, and from no implementation. It is imported by
`Model/PersistedState.lean`, the vector generator and the differential harness.

| Spec section | Model definition | File |
|---|---|---|
| Accepting a signed statement, check 6: a canonical curve public key, `u` not `p - 1`, `y = (u - 1) / (u + 1)` the y-coordinate of a point `P`, and `q * P` the identity | `Model.IdentityKey.valid`, with `inPrimeOrderSubgroup`, `pointOfY?`, `sqrt?`, `add`, `mul`, `isIdentity` | `Model/IdentityKey.lean` |
| The same rule as the admission bit the lifecycle takes from the primitive boundary; a bundle's or an initial message's identity key that fails it is refused as an invalid identity key, after the canonical check | `Oracle.identityValid`, `HandshakeRefusal.invalidIdentityKey`, `establishInitiator` and `prepareResponder` (the checks), `establishInitiator_invalid_identity`, `prepareResponder_invalid_identity` | `Model/Lifecycle.lean` |
| The same rule on a stored identity key: the prekey store's `identity_public` (refused as malformed) and the session's two identity keys (refused as inconsistent) | `PrekeyStoreState.invariant`, `SessionState.keysCanonical` | `Model/PersistedState.lean` |
| The rule as a request to the differential harness | `identity-key <key>` | `Difftest.lean` |

What this states and what it does not. `Model.IdentityKey.valid` is a function
to run, and no theorem says it computes the rule: its verdicts are pinned by
`vectors/identity/identity-key.json` (one vector per key of a fixed table whose
classes come from a separate program) and by the differential harness. The
lifecycle does not compute it; it takes the verdict from `Oracle.identityValid`,
which the refinement binds to the translated Rust, and the persisted-state
readers do compute it. Signatures are still not modelled: the rule decides
which keys a signature may be checked under, not whether a signature verifies.

## Identity records, the pair digest and the initiator's expectation

Source pages: `tacenta-spec/protocol/identities-and-devices.md`, "Identity keys",
"The identity pair digest" and "The verification number", and
`tacenta-spec/protocol/session-establishment.md`, "Sending the initial message"
and "Records, expectations and attribution". `Model/IdentityRecords.lean` and
`Model/InitiatorExpectation.lean` are written from those pages and from no
implementation. They are imported by the axiom audit only; the lifecycle model
(`Model/Lifecycle.lean`) is unchanged and does not import them.

| Spec section | Model definition | File |
|---|---|---|
| Identity keys, a refusal: a key that is not canonical is a decode failure, one that is canonical but not an identity key an invalid identity key | `KeyRefusal`, `canonicalEncoding`, `keyRefusalWith` (the rule as an argument), `keyRefusal` (at `Model.IdentityKey.valid`), `keyRefusalWith_eq_none_iff`, `keyRefusal_eq_none_iff` | `Model/IdentityRecords.lean` |
| The identity pair digest: `PAIR_DIGEST_LABEL`, the keys sorted as unsigned bytes, `SHA-256(label \|\| lo \|\| hi)`, both keys held to the identity-key rule | `pairDigestLabel`, `bytesLe`, `sortPair`, `digestOf`, `pairDigest`, `allowedRefusals` | `Model/IdentityRecords.lean` |
| The digest's order, symmetry, and which refusals conform ("either refusal conforms") | `bytesLe_total`, `bytesLe_antisymm`, `sortPair_comm`, `digestOf_comm`, `digestOf_length`, `pairDigest_comm_ok`, `pairDigest_ok_iff`, `pairDigest_error_allowed`, `allowedRefusals_comm`, `pairDigest_error_iff`, `pairDigest_first_refusal`, `pairDigest_self` | `Model/IdentityRecords.lean` |
| The verification number: the digest as an unsigned big-endian integer, `mod 10^60`, 60 ASCII digits, most significant first, left-padded | `beValue`, `decimalDigits`, `asciiDigit`, `verificationNumber`, `verificationNumber_length`, `verificationNumber_digits`, `decimalValue_verificationNumber`; the layout in twelve groups of five: `groupsOfFive`, `groupsOfFive_verificationNumber` | `Model/IdentityRecords.lean` |
| Records: two finite sets of canonical keys, *current* and *retired*; a record is held when either is non-empty; members held to the canonical encoding only | `Record`, `Record.wellFormed`, `Record.holds` | `Model/IdentityRecords.lean` |
| Classification: the presented key's checks first, then every member of both sets (`MalformedRecord`), then *retired*, *same*, *new* | `Class`, `ClassifyRefusal`, `classifyWith`, `classify`, `classify_key_refusal`, `classify_malformed`, `classify_retired`, `classify_same`, `classify_new`, `classify_both_retired`, `classify_empty`, `classify_congr` (duplicates and order are ignored), `classify_member_is_identity_key`, `classify_wellFormed_not_malformed` | `Model/IdentityRecords.lean` |
| Lookup: classify against every record; a refused key refuses the lookup and reports no record; a malformed record is skipped and reported; *same* for one, *same* for several, *retired* only, neither; the contacts the key is *retired* for are reported with any result | `Attribution`, `LookupResult`, `sameFor`, `retiredFor`, `malformedFor`, `attributionOf`, `lookupWith`, `lookup_key_refusal`, `lookup_total`, `lookup_refuses_or_gives`, `lookup_nil`, `attributionOf_cases` (the four outcomes partition), `lookup_result` | `Model/IdentityRecords.lean` |
| The initiator's expectation: *known* (a non-empty record) or *first contact* (all her records); a malformed expectation | `Expectation`, `Expectation.malformed`, `known_empty_malformed`, `known_noncanonical_malformed`, `firstContact_noncanonical_malformed`, `firstContact_nil_not_malformed` | `Model/InitiatorExpectation.lean` |
| The check of the bundle's identity key against the expectation, with the identity-key rule applied first | `Refusal`, `checkWith`, `check_key_refusal`, `check_not_malformed`, `check_known_none_iff`, `check_known_retired`, `check_known_new`, `check_firstContact_none_iff`, `check_firstContact_unexpected`, `check_firstContact_retired`, `check_firstContact_nil`, `check_none_key`, `checkWith_not_bundle` | `Model/InitiatorExpectation.lean` |
| Sending the initial message, the order: a malformed expectation; the presence and canonical-key checks; the check against the expectation; then the rule, both signatures, the KEM prekey's input checks, randomness and the agreements, which are the unchanged `Model.Lifecycle.establishInitiator` called with the bundle's own identity key | `Step`, `establishInitiatorExpecting`, `malformed_first`, `presence_before_expectation`, `canonical_before_expectation`, `expectation_refusal`, `expectation_refusal_independent` (a refusal of the key holds whatever the signatures, the KEM prekey and the agreements say), `refusal_keeps_oracle` (nothing is drawn), `rule_first`, `success_is_leaf` | `Model/InitiatorExpectation.lean` |
| The lifecycle step's own comparison and rule check are redundant after the expectation | `leaf_never_unexpected`, `rule_never_fires_after_expectation`, `step_never_leaf_unexpected`, `leaf_key_checks_redundant` | `Model/InitiatorExpectation.lean` |

What this states and what it does not. The definitions are to run, and the
theorems are properties of the definitions: the digest is symmetric and its sort
is the unsigned byte order; a classification and a lookup are total on an
identity key and read only the members of the sets; the order of the initiator's
checks is the page's. Nothing here says the definitions compute what
`tacenta-core` computes; the vectors do that, by bytes: `Vectors.lean` writes
`pair-digest.json`, `verification-number.json`, `identity-classification.json`
and `identity-lookup.json` under `tacenta-test-vectors/vectors/identity/` from
these definitions, `initiator-expectation.json` beside them takes every case's
outcome from `establishInitiatorExpecting` (`lake exe genvectors
initiator-expectation-verdicts`), and the Rust runner checks `tacenta-core`
against all five. The digest's SHA-256 is
`Model.Sha256.hash`, checked against FIPS examples and a length theorem. Three
choices are the model's, not the pages': a list that is not 32 bytes is not the
canonical encoding of a curve public key (a decode failure; the keys the
decoders return are always 32 bytes); when both keys of a digest are refused the
model returns the first key's refusal, where the page lets either conform; and
the classification and the lookup take the identity-key rule as an argument so that
the initiator can use the lifecycle's oracle bit for it. The model has no
attribution step, which is `lookupWith` on the session's peer key, and no
responder entry beyond the unchanged `prepareResponder`.

The lifecycle model's `establishInitiator` stays the internal step it was: it
compares the bundle's identity key with an expected one before the presence and
canonical checks. It is not the specification's initiator, which is
`establishInitiatorExpecting` above.

## Scope held to the spec

The spec's Scope section excludes the header-encryption variant of the Double
Ratchet; the model excludes it too. Headers are carried in the clear and bound by
the AEAD's associated data at the implementation layer, so the model represents
`Header` as plain fields and does not model header encryption.

## Not yet modelled

**Sender keys and multi-device**, neither yet scheduled. There is no sender-keys
model file; `Model/MultiDevice.lean` is a five-line scaffold. Their spec pages
state their in-scope surface.

Session establishment is modelled: PQXDH is in
`Model/SessionEstablishment.lean` and its derivation is T3-refined against the
shipped Rust (`Translation/SessionT3.lean`). The mapping rows above cover the
Double Ratchet slice; the session-establishment and post-quantum rows are not
written yet, which is a gap in *this page* rather than in the model.

## Session lifecycle (in progress)

Source pages: `tacenta-spec/protocol/session-establishment.md`,
`triple-ratchet.md`, `message-format.md`, `key-deletion.md`,
`error-handling.md` and `mlkem-braid.md`.

| Spec section | Model definition | File |
|---|---|---|
| Primitive calls delegated by the session algorithms; ordered caller randomness, including the Braid's draws (`mlkem-braid.md`, The KEM split and Sending) | `Oracle`, `takeDraw`, `random32`, `kemEncapsulate`, `sign`, `braidSendNeedsDraw`, `braidSendDrawCount`, `takeDraws`, `sendAgreement` | `Model/Lifecycle.lean` |
| Receiving the initial message; repeated-initial recognition by the successful agreement class of the two `DecodeEC`-decoded ephemerals, and ignored wrapper fields | `decodeEc`, `sameEphemeralAgreement`, `repeatedInitial`, `repeatedInitial_iff`, `repeatedInitial_ignores_other_fields` | `Model/Lifecycle.lean` |
| Initial message; detailed decoder result | `DecodeRefusal`, `initialDecodeRefusal`, `decodeInitialDetailed` | `Model/Messages.lean` |
| Ratchet message composite header; detailed decoder result | `decodeRefusal`, `decodeDetailed` | `Model/CompositeHeader.lean` |
| Ratchet send and receive refusal kinds retained through composition | `Ratchet.sendDetailed`, `SparseRatchet.sendDetailed`, `Triple.sendDetailed`, `Ratchet.receiveDetailed`, `SparseRatchet.receiveDetailed`, `Triple.receiveDetailed` and their refusal types | `Model/Ratchet.lean`, `Model/SparseRatchet.lean`, `Model/Triple.lean` |
| Sparse-ratchet receive refusal kinds and counter ceiling | `SparseRatchet.receiveDetailed`, `SparseRatchet.ReceiveRefusal`, `SparseRatchet.receiveDetailed_toOption`, `SparseRatchet.receiveDetailed_ok_iff` | `Model/SparseRatchet.lean` |
| Sparse skipped keys: the total bound counts the store a skip leaves (sparse-pq-ratchet.md, The store also has a total bound) | `SparseRatchet.skipSurvivors`, `SparseRatchet.skipMessageKeys`; theorems in `Proofs.SparseReplacementBound` | `Model/SparseRatchet.lean`, `tacenta-proofs/Proofs/SparseReplacementBound.lean` |
| Sparse skipped keys: no stored key past its chain's counter on a state the operations reach from initialisation (one operation at a time, only under `KeysBelowCounter` and `ChainsNotAhead`), so a skip deletes nothing there, and the total bound across operations (sparse-pq-ratchet.md, Receiving; The store also has a total bound) | `SparseRatchet.init`, `SparseRatchet.send`, `SparseRatchet.receive`, `SparseRatchet.evictOldest`; theorems in `Proofs.SparseReachableStore` | `Model/SparseRatchet.lean`, `tacenta-proofs/Proofs/SparseReachableStore.lean` |
| Error handling; required refusals, with implementation-owned error names | `RatchetRefusal`, `SparseRefusal`, `TripleRefusal`, `HandshakeRefusal`, `Refusal`, the send/receive refusal mappings and their injectivity theorems | `Model/Lifecycle.lean` |
| Message type; dispatch from framing | `MessageType`, `messageType`, `messageType_initial_iff` | `Model/Lifecycle.lean` |
| Triple/Braid composite header correspondence; erasure codeword view | `CodewordView`, `braidTypeOf`, `compositeTypeOf`, `braidMessageOf`, `tripleHeaderOf`, `compositeOf` | `Model/Lifecycle.lean` |
| Message size (message-format.md, Message size): the one chosen constant, the two derived bounds, the sender's rule, the size rule with the nested ratchet-message bound located through the frame's own `kem_ciphertext_len` and its precedence over unknown version and type bytes, malformed wrappers, unknown prekeys and terminal sessions, the size refusals as no-ops on session, store and oracle, and the received-plaintext maximum under the AEAD's successful-open length property (`AeadOpenLength`, a premise) | `maxPlaintextLen`, `initialWrapperLen`, `maxRatchetFrameLen`, `maxInitialFrameLen`, `maxPlaintextLen_value`, `initialWrapperLen_value`, `maxRatchetFrameLen_value`, `maxInitialFrameLen_value`, `ratchetFrameLenOf`, `ratchetFrameLenOf_le`, `ratchetFrameLenOf_max`, `initialKemLen?`, `ratchetSpan`, `frameTooLong`, `frameTooLong_of_long`, `length_le_of_not_frameTooLong`, `length_le_of_not_frameTooLong_not_initial`, `readBe32_some_shape`, `readBe64_some_shape`, `readBe16_some_shape`, `decodeInitial_span`, `composite_decode_rest_length`, `ratchetMessage_le_of_not_frameTooLong`, `frameTooLong_of_nested`, the precedence cases (`frameTooLong_of_not_initial`, `messageType_ne_initial_of_version`, `messageType_ne_initial_of_type`, `frameTooLong_of_unknown_version`, `frameTooLong_of_non_initial_type`, `decrypt_not_initial_too_long`, `establishResponder_not_initial_too_long`, and within the bounds `prepareResponder_admitted_decode_refusal`, `prepareResponder_admitted_unknown_signed_prekey`), the order of a failed session's receive refusals within the bounds (mlkem-braid.md, Failure: `decrypt_failed_not_initial`, `decrypt_initial_decode_refusal_any`, `decrypt_initial_not_repeat_any`, `decrypt_failed_repeat`), `encrypt_plaintext_too_long`, `encrypt_plaintextTooLong_iff`, `dispatchDecrypt_too_long`, `decrypt_frame_too_long`, `establishResponder_frame_too_long`, `AeadOpenLength`, `decryptRatchet_ok_length`, `decrypt_plaintext_le_max`, `prepareResponder_ok_ratchetMessage`, `establishResponder_plaintext_le_max` | `Model/Lifecycle.lean` |
| Established-session decrypt; repeated wrapper removal and refusal | `dispatchDecrypt`, `dispatchDecrypt_passthrough`, `dispatchDecrypt_decode_refusal`, `dispatchDecrypt_repeat`, `dispatchDecrypt_not_repeat`, `dispatchDecrypt_initial_ok_iff` | `Model/Lifecycle.lean` |
| Established-session decrypt; non-mutating terminal guard and ratchet decode prefix | `prepareDecrypt`, `prepareDecrypt_dispatch_refusal`, `prepareDecrypt_failed`, `prepareDecrypt_decode_refusal`, `prepareDecrypt_ok` | `Model/Lifecycle.lean` |
| Session encrypt; Braid-first execution, terminal-failure commit and Triple-refusal rollback | `Step`, `encrypt`, `encrypt_terminal_guard`, `encrypt_braid_failure_commits`, `encrypt_triple_refusal_keeps_state` | `Model/Lifecycle.lean` |
| Session decrypt; working-copy eviction, AEAD commit boundary and pending-initial clearing | `receiveShortfall`, `receiveWithEviction`, `decryptRatchet`, `decrypt`, `decryptRatchet_refusal_keeps_session`, `decrypt_refusal_keeps_session`, `decrypt_success_clears_pending` | `Model/Lifecycle.lean`; leaf eviction transitions in `Model/Ratchet.lean`, `Model/SparseRatchet.lean` and `Model/Triple.lean` |
| Session decrypt; which oracle fields it reads (`draws`, `braidKem`, `dhPublic`, `dhAgree`, `aeadOpen`), stated as a frame: oracles that agree on those five give the same session, result and remaining draws | `dispatchDecrypt_oracle_frame`, `decryptRatchet_oracle_frame`, `decrypt_oracle_frame` | `Model/LifecycleFrame.lean` |
| Initiator establishment, the internal step the specification's initiator (`Model.InitiatorExpectation.establishInitiatorExpecting`) ends in; identity pinning, bundle validation, exact canonical/identity-key/signature/non-contributory refusals in that order, ordered primitive calls and pending Session construction | `Identity`, `EstablishStep`, `establishInitiator`, `establishInitiator_identity_mismatch`, `establishInitiator_presence_mismatch`, `establishInitiator_noncanonical`, `establishInitiator_invalid_identity`, `establishInitiator_bad_signed_prekey_signature`, `establishInitiator_ephemeral_signed_noncontributory` | `Model/Lifecycle.lean` |
| Responder establishment; live and retired prekey lookup, SK-bound last-resort replay check, authenticated-decrypt commit boundary and success-only prekey consumption | `PrekeyStore`, `PreparedResponder`, `prepareResponder`, `lastResortReplayCheck`, `consumeResponderPrekeys`, `finishResponderReceive`, `establishResponder`, `prepareResponder_invalid_identity`, `finishResponderReceive_refusal_keeps_store`, `establishResponder_refusal_keeps_store` | `Model/Lifecycle.lean` |
| Prekey store, consuming a one-time entry (the last entry of the list moves into the slot) | `swapRemove`, `swapRemove_of_no_match`, `swapRemove_length_of_match`, `consumeOneTimeOk` | `Model/SwapRemove.lean`, `Model/PrekeyOperations.lean` |
| Executable lifecycle properties; exact current/retired/one-time/unknown responder-key lookups, legacy-block precedence, identity/role frame conditions, success-only pending clearing, exact repeat recognition, consumed-message replay refusal, terminal-failure stickiness, exact last-resort replay/budget ordering, session/store refusal no-ops, initiator identity/pending shape, and the responder's exact success-side store effect and decoded-initial identity/role shape | `signed_lookup_*`, `kem_lookup_*`, `curve_lookup_*`, `identityFrame`, `encrypt_frame`, `decryptRatchet_frame`, `decrypt_identity_frame`, `pending_cleared_iff_ok`, `repeated_initial_accepted_iff`, `replay_refused`, `agreement_failed_encrypt_sticky`, `agreement_failed_encrypt_too_long`, `agreement_failed_encrypt_keeps_session`, `size_refusals_are_no_ops`, `responder_size_refusal_is_no_op`, `admitted_plaintext_fits`, `agreement_failed_decrypt_sticky`, `replayed_last_resort_refused`, `full_last_resort_record_refused`, `one_time_path_has_no_replay_record`, `refusal_is_no_op`, `initiator_success_shape`, `responder_refusal_is_no_op`, `responder_success_store_effect`, `prepareResponder_success_shape`, `responder_success_shape` | `Properties/Lifecycle.lean` |
| Two-party schedule mechanics and P6 projection; send, delivery, loss, replay insertion, reordering, byte forgery, forced terminal agreement state, and projection to `SessionTrace` phase/message labels | `LifecycleTrace.State`, `LifecycleTrace.Action`, `LifecycleTrace.step`, `LifecycleTrace.run`, `LifecycleTrace.phaseOf`, `LifecycleTrace.observe` | `Model/LifecycleTrace.lean` |
| Schedule frame conditions; refused delivery preserves the recipient Session, network-only actions preserve both Sessions, and terminal agreement failure remains terminal through every later scheduled action and its P6 observation | `refused_receive_keeps_alice`, `refused_receive_keeps_bob`, `network_action_keeps_sessions`, `failed_step_stays_failed_alice`, `failed_step_stays_failed_bob`, `failed_run_stays_failed_alice`, `failed_run_stays_failed_bob`, `observed_failed_run_alice`, `observed_failed_run_bob` | `Properties/LifecycleTrace.lean` |
| Differential session schedule encoding and model-side transcript | `decodeSessionSteps`, `sessionOutcomeLine`, `runSession` | `Difftest.lean` (the CLI start-state relation waits for the translated Session unit) |
| Executable Session integration checks across initiator and responder establishment, last-resort and one-time prekey openings, Braid, Triple, initial and ratchet wire codecs, a key-and-AD-sensitive AEAD boundary, success-only one-time consumption, responder replay recording, first plaintext delivery, and one-delivery replay refusal | `Lifecycle.Examples`, its lifecycle `native_decide` examples, and the executable replay schedule in `Model.LifecycleTrace` | `Model/Lifecycle.lean`, `Model/LifecycleTrace.lean` |
| ML-KEM Braid, Failure; terminal state query | `agreementFailed`, `agreementFailed_iff` | `Model/Lifecycle.lean` |

The oracle is modelling machinery rather than a cryptographic primitive claim.
Each function records the complete argument list of the corresponding boundary
call. A random operation consumes entries from the front of `draws`: one for a
32-byte value (an ephemeral or ratchet key, the encapsulation message `m`, the
first half of a Braid encapsulation) and two for a 64-byte value (the
signature's `Z`, a Braid key-generation seed `d || z`). Lifecycle
transition rows will be added here with the operations; until then this section
does not claim that session orchestration is modelled.

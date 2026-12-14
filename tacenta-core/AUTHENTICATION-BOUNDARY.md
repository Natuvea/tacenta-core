# The authentication boundary

Every function here consumes a message **before anything has authenticated it**.
That is the most sensitive place in this codebase, so each one is registered
with the argument for why it is safe, and
`tooling/check_authentication_boundary.py` fails the build if the code and this
list disagree in either direction.

Identity is the file path and the function name, joined by a double colon, as
in the tables below. Bare names are not enough: a second function called
`receive` anywhere in the tree would otherwise count as registered because the
first one was.

## What this enforces, and where that is stated

The property is "nothing durable moves until the authenticator verifies". What
that property is *for* is stated in the consuming product's
identity-change and replay policy: which replays are refused, which are
expected, what happens when an identity changes, and where the guarantees
stop. This registry is the enforcement; that record is the claim being
enforced. The two are kept separate so that the enforcement always has a
statement to be checked against; a guarantee that stops after thirty-two peers,
for example, is stated there rather than left implicit here.

## What the gate checks, and what it does not

`tooling/check_authentication_boundary.py` checks three things: that every
function in the zones whose name contains a consuming verb is a row in one of
the tables below; that every row still names a function; and that the
function's signature has the shape its table promises -- `&self` under
"Transactional" (`&mut self` for the adopting `commit`), `&mut self` under
"Mutating". It does not read a body. That a receive clones before it assigns,
or verifies before it deletes, is an argument, and the arguments are in the
rows and in `tests/failed_decrypt_changes_nothing.rs`, which is the test that
holds the property.

The gate is deliberately strict about what counts as registered: only a table
row whose first cell is `` `path::name` `` registers a function, never a
backticked name in prose; `#[cfg(test)]` exempts a function only as the
attribute directly on the item, never as nearby text; and verbs are matched
anywhere in a name, so a function such as the braid's `step_receive` is
discovered along with the `receive` that wraps it. Discovery reads each file
through a view with its strings, character literals, and comments blanked, so
a brace inside a test's string cannot hide the code below a test module, and
it refuses rather than guesses when a file's braces do not balance in that
view or a block never closes. A `const fn`, `unsafe fn`, `async fn`, or
`extern "C" fn` is discovered like any other, and a declaration is discovered
wherever a statement can begin -- at the start of a line, or after a `{`,
`;`, or `}` earlier on the same line -- rather than at the start of a line
only. The exemptions for names that carry a verb without consuming anything
(`receive_count`, the `read_*` byte helpers, `init_receiver`) are exact names,
not prefixes, so a new `init_from_bytes` would be discovered.

## Why a registry rather than a rule

The rule would be "do not commit state before the authenticator verifies". A
rule stated in a specification, a `LIMITATIONS` entry, or a source comment is
not checked by anything, and a rule nothing checks is not a rule. A registry
that the build compares against the code is.

## Why the check runs in both directions

The check verifies that everything the code has is written down, **and that
everything written down still exists**. The second direction is what catches a
registry that has drifted from the code: a row for a function that no longer
exists, or that has moved, would otherwise make the gate read as though it
covered something it no longer looked at.

Discovery covers private functions as well as `pub fn`, because the function
that matters most here, `Session::decrypt_ratchet`, is private; and it matches
verbs anywhere in the name, because `establish_responder` starts with none of
the obvious ones.

Discovery is **by name**, which the checker's own header states rather than
leaves implied. A function is looked at when its name contains one of the verbs
`receive`, `decrypt`, `accept`, `process`, `commit`, `establish`, `handle`,
`ingest`, `verify`, `import`, `from_bytes`, `open`, `read`, or `parse`. Two of
the pure PQXDH helpers -- `initiator_shared_secret` and
`responder_shared_secret` -- carry none of those verbs yet consume
attacker-supplied bundle material, so the checker names them explicitly rather
than by pattern. This is a heuristic on names, not an analysis of bodies: what
the gate can enforce is that a name that looks like a consuming path is written
down with the shape its signature has, and the argument for each is in its row.

## The distinction that matters

**Deriving is not committing.** A receive path must derive a key to check an
authenticator at all, so "touch no state" is impossible. What is possible is
that nothing durable moves until the caller says so, which is why the safe shape
is a candidate and a `commit` rather than a mutation and a hope.

## Registered

### Transactional: they cannot commit

Take `&self`, return the state a message would produce. The caller adopts it
only after the message authenticates, so the unsafe use is unavailable rather
than discouraged.

| function | returns |
|---|---|
| `tacenta-core/triple/src/lib.rs::State::receive` | `(State, Key)`, adopted by `commit` |
| `tacenta-core/triple/src/lib.rs::State::commit` | the adopting half |
| `tacenta-core/braid/src/lib.rs::Braid::receive` | `(u64, Option<Output>, Braid)`, adopted by `commit` |
| `tacenta-core/braid/src/lib.rs::Braid::step_receive` | the receive logic proper: `&self`, takes the current `State` by value and returns the next one; `receive` wraps it and hands back the candidate `Braid`. Registered separately because the gate matches verbs anywhere in a name. |
| `tacenta-core/braid/src/lib.rs::Braid::commit` | the adopting half |
| `tacenta-core/lifecycle/src/lifecycle.rs::PrekeyStore::signatures_verify` | a `bool`: whether every stored signature verifies under `identity_public` (session-persistence.md, Prekey store, Semantic rules). Registered here rather than among the decoders so the gate enforces the `&self` it is safe because of: the decoders heading promises no shape, so a change to `&mut self` would pass there unnoticed. Reached only through `from_bytes`, and only after the structural rules have passed, so the verification work is bounded by a store the decoder already accepted rather than by whatever an attacker wrote -- an ordering the tests pin, because it is an argument and not an accident. |
| `tacenta-core/lifecycle/src/lifecycle.rs::receive_attempt` | takes the current Triple state by shared reference and returns a candidate state and key; it cannot commit either. |
| `tacenta-core/lifecycle/src/lifecycle.rs::receive_with_eviction` | clones the current Triple state, evicts only from that clone, and returns a candidate state and key. The caller commits the candidate only after AEAD authentication. |

### Orchestration, transactional by construction

| function | how |
|---|---|
| `tacenta-core/lifecycle/src/lifecycle.rs::Session::decrypt_ratchet` | takes `&self` candidates from `Triple::receive` and `Braid::receive`, verifies the tag, then assigns; it clones the whole ratchet itself only on the eviction-and-retry path for a full skipped-key store (CR-11). Private, and the function this registry exists for: it touches the most state on the receive path. |
| `tacenta-core/lifecycle/src/lifecycle.rs::Session::decrypt` | the public wrapper; does no state change of its own beyond clearing `pending_initial` after a successful decrypt |
| `tacenta-core/lifecycle/src/lifecycle.rs::establish_responder` | reads prekeys and, on the last-resort path, the replay record -- refusing a repeated fingerprint (`ReplayedLastResort`) or a full record (`LastResortRecordFull`) before decryption, and writing nothing on either refusal -- then authenticates, then deletes and records. The one consuming function here whose name does not start with a consuming verb. |
| `tacenta-core/lifecycle/src/lifecycle.rs::establish_initiator` | consumes a peer's published bundle, which an attacker supplies through the directory. Verifies both prekey signatures before deriving, and holds no local state that a failure could consume: a refusal leaves this party exactly as it was. Public in the leaf crate for the translation and its tests; `tacenta_core::sessions` does not re-export it, and offers initiator establishment only under an expectation (`src/sessions/identity.rs::establish_initiator`, below). |
| `tacenta-core/lifecycle/src/lifecycle.rs::establish_initiator_for` | the same, against a caller-known identity: refuses the bundle unless its identity key is the expected one (CR-27), then does everything `establish_initiator` does. `establish_initiator` delegates to it, and so does `src/sessions/identity.rs::establish_initiator`, with the bundle's own identity key as the expected one once its expectation has accepted that key. |
| `tacenta-core/lifecycle/src/lifecycle.rs::receive_shortfall` | computes how much room a candidate receive needs from counters and store lengths; it receives no mutable state and returns only a number. |
| `tacenta-core/src/sessions/identity.rs::establish_initiator` | initiator establishment under an expectation, outside the translated surface. Consumes a peer's published bundle and the party's own records. It refuses a malformed expectation, then a bundle failing the presence or canonical-key checks, then a bundle identity key the expectation refuses (the identity-key rule first), all before anything is drawn or derived, then calls the leaf's `establish_initiator_for` unchanged. Holds no state a failure could consume: the records are borrowed shared, and a refusal leaves this party exactly as it was. |
| `tacenta-core/src/sessions/identity.rs::establish_responder_unattributed` | calls the leaf's `establish_responder` unchanged, and wraps the first plaintext it returns as `Unattributed`, whose `attribute` releases it beside a lookup of the session's peer key in the records it is given (a nudge: given no records it releases the value as unattributed, and the unwrapped `establish_responder` is still exported). Whatever the leaf commits, it commits; this adds no state change of its own. |

### Orchestration, pure: they consume bundle material but hold no state

These verify or derive from attacker-supplied bundle material and return a
value; there is no session state for a failure to advance, so the transaction
is trivial. Registered because they consume unauthenticated input, which is
what the boundary is about, even though there is nothing for them to corrupt.

| function | how |
|---|---|
| `tacenta-core/lifecycle/src/lib.rs::verify_bundle` | requires the bundle's identity key to be an identity key, then verifies both prekey signatures under it; returns `Result`, mutates nothing. |
| `tacenta-core/lifecycle/src/lib.rs::verify_under_identity` | verifies a caller-supplied signature under a published identity key; a key that is not an identity key verifies nothing; pure. |
| `tacenta-core/lifecycle/src/lib.rs::initiator_shared_secret` | verifies the bundle, then folds the Diffie-Hellman and encapsulated secrets into `SK`; returns the key, holds no state. Named to the gate explicitly because it carries no consuming verb. |
| `tacenta-core/lifecycle/src/lib.rs::responder_shared_secret` | the responder's side of the same derivation, over keys that arrive in an unauthenticated initial message, after requiring the initiator's identity to be an identity key; pure. Named explicitly for the same reason. |

### Orchestration, persisted-state decoders

Restore state a storage layer wrote. Their threat model is corruption and
version skew rather than a hostile peer, but they take untrusted bytes and are
on the path from bytes to a key, so they are registered. Each is length-checked
throughout and commits nothing but the value it returns; the two top-level ones
(`PrekeyStore::from_bytes`, `Session::import`) additionally re-encode and
compare, refusing a non-canonical spelling (CR-18).

| function | how |
|---|---|
| `tacenta-core/lifecycle/src/lifecycle.rs::PrekeyStore::from_bytes` | decodes a persisted prekey store; v3 re-encode-and-compare backstop. |
| `tacenta-core/lifecycle/src/lifecycle.rs::PendingInitial::from_bytes` | private sub-decoder for the pending-initial field of a `Session`; reached only through `Session::import`. |
| `tacenta-core/lifecycle/src/lifecycle.rs::Session::import` | decodes a persisted session; re-encodes and compares before returning. |
| `tacenta-core/lifecycle/src/lifecycle.rs::Session::import_unchecked` | the nested decode `import` wraps; private, and only `import` calls it, so the canonicality check is never bypassed. |
| `tacenta-core/ratchet/src/lib.rs::State::from_bytes` | decodes the classical ratchet state; length- and bound-checked. |
| `tacenta-core/spqr/src/lib.rs::State::from_bytes` | decodes the sparse post-quantum ratchet state. |
| `tacenta-core/triple/src/lib.rs::State::from_bytes` | decodes the composite of both ratchets. |
| `tacenta-core/braid/src/lib.rs::Braid::from_bytes` | decodes the agreement state, tag and all. |
| `tacenta-core/braid/src/lib.rs::Auth::from_bytes` | private sub-decoder for the fixed-width authenticator; reached only through `Braid::from_bytes`. |
| `tacenta-core/src/sessions/retire.rs::Layout::read` | private; locates the two one-time lists in a prekey store's encoding for `retire_one_time_prekeys`, outside the translated surface. Its only input is what `PrekeyStore::to_bytes` returned a line earlier, never bytes from a peer or a storage layer. Reads only the current version, bounds-checked throughout (`None` on anything else, and a test runs it over every truncation), and returns byte ranges, not keys. Nothing it locates is adopted until `PrekeyStore::from_bytes`, above, has accepted the rewritten store in full. |

### Mutating, and safe only because of a caller

Take `&mut` and will advance live state if called on it. Correct today because
**every caller clones first**, which is a property of the callers and not of
these functions. A new caller reaching past the composition layer would commit
state before the authenticator verifies, with no signature change to warn
anyone.

| function | who guarantees the transaction |
|---|---|
| `tacenta-core/ratchet/src/lib.rs::receive` | `triple::receive` clones `State` first; `decrypt_ratchet` clones its own |
| `tacenta-core/spqr/src/lib.rs::State::receive` | `triple::receive` clones the whole composite first |

**Neither is defended by its own type.** Making them `&self`-and-commit would
close that at the cost of a second candidate allocation per message on a path
that already clones once. Not judged worth it; if a third caller appears, it
should be.

## The send direction

`Triple::send` runs both ratchets against a copy of the composite and assigns
on success, so a post-quantum failure cannot consume a classical message key
for a message never sent.

It keeps `&mut self` rather than becoming a candidate and a `commit`, because
there is no authenticator to wait for: a caller has nothing to decide between
deriving and committing, so the ceremony would buy nothing.

The test that covers it asserts that the message numbers are consecutive
across a failure.

`tacenta-spqr::State::send` can still advance an agreement output before
returning an error. Through `Triple::send` that is covered, because the whole
composite is the copy. A direct caller is not, which is the same shape as the
two mutating receive paths above and is watched the same way.

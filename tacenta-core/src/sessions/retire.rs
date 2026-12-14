//! Retiring one-time prekeys the store has not used.
//!
//! A one-time prekey is deleted when an initial message naming it
//! authenticates (`tacenta-spec/protocol/key-deletion.md`, Establishing a
//! session). A party that hands its one-time prekeys to a directory in
//! batches also needs to delete ones no message has named: keys an earlier
//! batch offered, which the party keeps for a while so that a first message
//! made from one of them, still in flight, opens, and then lets go.
//! [`retire_one_time_prekeys`] is that deletion (key-deletion.md, Prekeys at
//! rest).
//!
//! **Outside the translated surface.** `PrekeyStore` lives in the
//! `tacenta-lifecycle` leaf, which is translated, and its fields are private
//! to it. Its public calls delete a one-time prekey only when a handshake
//! consumes it. Rather than add a call to the translated crate, this module
//! works on the store's specified encoding
//! (`tacenta-spec/protocol/session-persistence.md`, Prekey store): it encodes
//! the store with `PrekeyStore::to_bytes`, removes the retired entries from
//! the two one-time lists, keeps every other byte, and adopts the result only
//! if `PrekeyStore::from_bytes` accepts it in full. That reader checks the
//! layout, canonical form (it re-encodes and compares), `invariant` (unique
//! identifiers, each below `next_id`) and every stored signature, so the
//! store this returns satisfies everything a restored store must. The
//! deletion is tested here, not proved.

use super::{PrekeyStore, PrekeyStoreDecodeError};
use core::ops::Range;
use zeroize::Zeroizing;

/// The only encoding version this module reads: the one
/// `PrekeyStore::to_bytes` writes (session-persistence.md, "Five versions are
/// read; one is written"). A writer that changes it makes
/// [`retire_one_time_prekeys`] return [`RetireError::UnsupportedEncoding`],
/// and every test below fails, rather than misread the bytes.
const STORE_VERSION: u8 = 0x05;

/// version, identity_public, signed_prekey_secret, signed_prekey_id,
/// signed_prekey_sig: where `one_time_count` starts.
const ONE_TIME_COUNT_AT: usize = 1 + 32 + 32 + 4 + 64;

/// `one_time = id(4) || secret(32)`.
const ONE_TIME_ENTRY: usize = 4 + 32;

/// A stored signature.
const SIG: usize = 64;

/// How many one-time prekeys of each kind [`retire_one_time_prekeys`]
/// deleted.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Retired {
    /// One-time curve prekeys deleted.
    pub curve: usize,
    /// One-time KEM prekeys deleted.
    pub kem: usize,
}

/// Why [`retire_one_time_prekeys`] deleted nothing. The store is unchanged
/// in every case.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum RetireError {
    /// The store encoded to a version or layout this module does not read.
    /// Only a change to `PrekeyStore::to_bytes` that this module was not
    /// updated for produces it.
    UnsupportedEncoding,
    /// The store's own reader refused the store with the entries removed.
    /// Not produced by a correct removal; it is the check that stops an
    /// incorrect one from replacing the store.
    Refused(PrekeyStoreDecodeError),
    /// The reader accepted the result, but it does not hold the keys it
    /// should: the counts or `next_id` differ from what the removal implies.
    Inconsistent,
}

impl core::fmt::Display for RetireError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RetireError::UnsupportedEncoding => {
                f.write_str("prekey store encoding not one this version reads")
            }
            RetireError::Refused(e) => {
                write!(f, "prekey store with keys retired was refused: {e:?}")
            }
            RetireError::Inconsistent => {
                f.write_str("prekey store with keys retired does not hold the expected keys")
            }
        }
    }
}

impl std::error::Error for RetireError {}

/// Delete one-time prekeys this store has not used: of each kind separately,
/// every one whose identifier is below `below` except the newest `keep` of
/// them, newest meaning highest identifier. One-time prekeys at or above
/// `below` are untouched. Returns how many of each kind were deleted.
///
/// A store issues identifiers in increasing order (`create_prekeys`, then
/// `replenish` continuing from `next_id`), so a caller that records `next_id`
/// when it hands a batch out can pass that record as `below` later to name
/// "every key from that batch or earlier".
///
/// The bound is one number for both kinds, and a batch issues its curve
/// identifiers before its KEM ones. A bound taken from `next_id` after a
/// batch covers the whole batch of both kinds; a bound taken anywhere else
/// can split a batch, retiring curve keys of it and no KEM keys.
///
/// What else holds afterwards, and what the store's reader checks:
///
/// - **Nothing else changes.** The signed prekey, the last-resort KEM key,
///   the keys a rotation retired, the last-resort replay record and its
///   legacy markers, and `next_id` are as they were. A deleted identifier is
///   never issued again, since `next_id` does not move back.
/// - **The surviving one-time prekeys keep their relative order** in each
///   list. That order decides what `publish` and `publish_one_time_batch`
///   name (session-persistence.md, "The one-time lists' order is
///   meaningful").
/// - **An initial message naming a deleted key is refused** by
///   `establish_responder` as `UnknownPrekeyId`, before any decapsulation,
///   like any identifier the store does not hold.
/// - **Checked before it is adopted.** The result is decoded with
///   `PrekeyStore::from_bytes`, which checks layout, canonical form,
///   `invariant` and every signature, and then compared with what the
///   removal implies (counts and `next_id`). If either check fails, the
///   store is left unchanged and an error is returned.
///
/// The deleted secrets are wiped: the encodings this handles are
/// [`Zeroizing`], and the store being replaced erases itself when dropped.
///
/// Costs an encode and a full decode of the store, including a signature
/// verification per stored prekey (see `PrekeyStore::from_bytes`). When
/// nothing qualifies for deletion it returns early, after the encode only.
pub fn retire_one_time_prekeys(
    store: &mut PrekeyStore,
    below: u32,
    keep: usize,
) -> Result<Retired, RetireError> {
    let bytes = store.to_bytes();
    let layout = Layout::read(&bytes).ok_or(RetireError::UnsupportedEncoding)?;
    let drop_curve = oldest_past(layout.curve.iter().map(|(id, _)| *id), below, keep);
    let drop_kem = oldest_past(layout.kem.iter().map(|(id, _)| *id), below, keep);
    if drop_curve.is_empty() && drop_kem.is_empty() {
        return Ok(Retired::default());
    }
    let smaller = without(&bytes, &layout, &drop_curve, &drop_kem);
    let retired = Retired {
        curve: drop_curve.len(),
        kem: drop_kem.len(),
    };
    adopt(store, &smaller, retired)
}

/// Decode `smaller` and replace `store` with it, if the reader accepts it and
/// it holds exactly `retired` fewer one-time prekeys of each kind under the
/// same `next_id`. Separate from the removal so the tests can hand it a
/// wrong removal and see it refused.
fn adopt(
    store: &mut PrekeyStore,
    smaller: &[u8],
    retired: Retired,
) -> Result<Retired, RetireError> {
    let replacement = PrekeyStore::from_bytes(smaller).map_err(RetireError::Refused)?;
    let (curve, kem) = store.one_time_remaining();
    let expected = (
        curve.checked_sub(retired.curve),
        kem.checked_sub(retired.kem),
    );
    let (curve_left, kem_left) = replacement.one_time_remaining();
    if (Some(curve_left), Some(kem_left)) != expected || replacement.next_id() != store.next_id() {
        return Err(RetireError::Inconsistent);
    }
    *store = replacement;
    Ok(retired)
}

/// Of `ids`, those below `below` past the newest `keep` of them, sorted.
fn oldest_past(ids: impl Iterator<Item = u32>, below: u32, keep: usize) -> Vec<u32> {
    let mut eligible: Vec<u32> = ids.filter(|id| *id < below).collect();
    eligible.sort_unstable();
    let excess = eligible.len().saturating_sub(keep);
    eligible.truncate(excess);
    eligible
}

/// Where the two one-time lists sit in an encoded store.
struct Layout {
    /// The `one_time_count` field.
    curve_count: Range<usize>,
    /// Each one-time curve entry: its identifier and its byte range.
    curve: Vec<(u32, Range<usize>)>,
    /// The `kem_one_time_count` field.
    kem_count: Range<usize>,
    /// Each one-time KEM entry: its identifier and its byte range.
    kem: Vec<(u32, Range<usize>)>,
}

impl Layout {
    /// Locate the one-time lists in `bytes`, or `None` if they are not the
    /// version this reads or do not parse. Bounds-checked throughout; it
    /// reads only as far as the end of `kem_one_time`.
    fn read(bytes: &[u8]) -> Option<Layout> {
        if *bytes.first()? != STORE_VERSION {
            return None;
        }
        let curve_count = ONE_TIME_COUNT_AT..ONE_TIME_COUNT_AT + 4;
        let n = u32_at(bytes, curve_count.start)? as usize;
        let mut at = curve_count.end;
        let mut curve = Vec::with_capacity(n.min(bytes.len() / ONE_TIME_ENTRY));
        for _ in 0..n {
            let end = at.checked_add(ONE_TIME_ENTRY)?;
            bytes.get(at..end)?;
            curve.push((u32_at(bytes, at)?, at..end));
            at = end;
        }
        // The last-resort KEM key: len(4) || kem_pair || kem_id(4) || kem_sig(64).
        let pair_len = u32_at(bytes, at)? as usize;
        let kem_count_at = at
            .checked_add(4)?
            .checked_add(pair_len)?
            .checked_add(4 + SIG)?;
        let kem_count = kem_count_at..kem_count_at.checked_add(4)?;
        let n = u32_at(bytes, kem_count.start)? as usize;
        let mut at = kem_count.end;
        let mut kem = Vec::with_capacity(n.min(bytes.len() / (4 + 4 + SIG)));
        for _ in 0..n {
            // id(4) || len(4) || kem_pair || sig(64).
            let id = u32_at(bytes, at)?;
            let pair_len = u32_at(bytes, at.checked_add(4)?)? as usize;
            let end = at.checked_add(8)?.checked_add(pair_len)?.checked_add(SIG)?;
            bytes.get(at..end)?;
            kem.push((id, at..end));
            at = end;
        }
        Some(Layout {
            curve_count,
            curve,
            kem_count,
            kem,
        })
    }
}

fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    let field = bytes.get(at..at.checked_add(4)?)?;
    Some(u32::from_be_bytes([field[0], field[1], field[2], field[3]]))
}

/// `bytes` with the entries `drop_curve` and `drop_kem` name removed from
/// their lists and both counts rewritten; every other byte copied in order.
/// Both drop lists are sorted (`oldest_past`).
fn without(
    bytes: &[u8],
    layout: &Layout,
    drop_curve: &[u32],
    drop_kem: &[u32],
) -> Zeroizing<Vec<u8>> {
    // Sized before the first write, so the buffer holding secrets never
    // reallocates and leaves an unwiped copy behind.
    let mut out = Zeroizing::new(Vec::with_capacity(bytes.len()));
    let mut copied = 0;
    for (count, entries, doomed) in [
        (&layout.curve_count, &layout.curve, drop_curve),
        (&layout.kem_count, &layout.kem, drop_kem),
    ] {
        out.extend_from_slice(&bytes[copied..count.start]);
        let kept: Vec<&Range<usize>> = entries
            .iter()
            .filter(|(id, _)| doomed.binary_search(id).is_err())
            .map(|(_, range)| range)
            .collect();
        out.extend_from_slice(&(kept.len() as u32).to_be_bytes());
        for range in kept {
            out.extend_from_slice(&bytes[range.clone()]);
        }
        copied = entries.last().map_or(count.end, |(_, range)| range.end);
    }
    out.extend_from_slice(&bytes[copied..]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sessions::{
        Expectation, Identity, LifecycleError, establish_initiator, establish_responder,
    };
    use rand::SeedableRng;
    use rand::rngs::StdRng;

    fn rng() -> StdRng {
        StdRng::seed_from_u64(0x0161)
    }

    /// Curve and KEM one-time identifiers, in store order.
    fn ids(store: &PrekeyStore) -> (Vec<u32>, Vec<u32>) {
        let bytes = store.to_bytes();
        let layout = Layout::read(&bytes).expect("current encoding");
        (
            layout.curve.iter().map(|(id, _)| *id).collect(),
            layout.kem.iter().map(|(id, _)| *id).collect(),
        )
    }

    /// Everything outside the two one-time lists, which retirement must not
    /// touch.
    fn outside_lists(store: &PrekeyStore) -> Vec<u8> {
        let bytes = store.to_bytes();
        let layout = Layout::read(&bytes).expect("current encoding");
        let curve_end = layout
            .curve
            .last()
            .map_or(layout.curve_count.end, |(_, r)| r.end);
        let kem_end = layout
            .kem
            .last()
            .map_or(layout.kem_count.end, |(_, r)| r.end);
        let mut out = bytes[..layout.curve_count.start].to_vec();
        out.extend_from_slice(&bytes[curve_end..layout.kem_count.start]);
        out.extend_from_slice(&bytes[kem_end..]);
        out
    }

    /// A store with three batches of `n` one-time prekeys of each kind and
    /// every optional field present: a rotated signed prekey and KEM key,
    /// and a last-resort replay entry. Returns the store and the `next_id`
    /// after each of the first two batches.
    fn three_batches(identity: &Identity, n: usize, r: &mut StdRng) -> (PrekeyStore, u32, u32) {
        let mut store = identity.create_prekeys(n, r);
        let first = store.next_id();
        store.rotate_signed_prekey(identity, r);
        store.rotate_kem(identity, r);
        store.replenish(identity, n, r);
        let second = store.next_id();
        store.replenish(identity, n, r);
        // A last-resort handshake, so the replay record is non-empty.
        let alice = Identity::generate(r);
        let mut session = establish_initiator(
            &alice,
            &store.publish_multi_use(),
            &Expectation::first_contact(&[]),
            r,
        )
        .expect("initiator");
        let initial = session.encrypt(b"last resort", r).expect("encrypt");
        establish_responder(identity, &mut store, &initial, r).expect("responder");
        (store, first, second)
    }

    #[test]
    fn retires_the_oldest_below_the_bound_and_keeps_the_newest() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let (mut store, _, second) = three_batches(&bob, 4, r);
        let (curve_before, kem_before) = ids(&store);
        let next_id = store.next_id();
        let outside = outside_lists(&store);

        let retired = retire_one_time_prekeys(&mut store, second, 3).expect("retire");
        assert_eq!(retired, Retired { curve: 5, kem: 5 });

        // Of the eight below `second` in each list, the newest three stay;
        // the four at or above it are untouched; order is kept.
        for (before, after) in [(&curve_before, ids(&store).0), (&kem_before, ids(&store).1)] {
            let mut old: Vec<u32> = before.iter().copied().filter(|id| *id < second).collect();
            old.sort_unstable();
            let kept_old = &old[old.len() - 3..];
            let expected: Vec<u32> = before
                .iter()
                .copied()
                .filter(|id| *id >= second || kept_old.contains(id))
                .collect();
            assert_eq!(after, expected);
        }
        assert_eq!(store.next_id(), next_id);
        assert_eq!(outside_lists(&store), outside, "nothing else changes");
        assert!(store.invariant());
        let reread = PrekeyStore::from_bytes(&store.to_bytes()).expect("restores");
        assert_eq!(reread.to_bytes(), store.to_bytes());
    }

    #[test]
    fn nothing_qualifying_changes_nothing() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let (mut store, first, _) = three_batches(&bob, 4, r);
        let before = store.to_bytes();
        // Below the first id issued: nothing is eligible.
        assert_eq!(
            retire_one_time_prekeys(&mut store, 1, 0),
            Ok(Retired::default())
        );
        // Fewer eligible than `keep`.
        assert_eq!(
            retire_one_time_prekeys(&mut store, first, 100),
            Ok(Retired::default())
        );
        assert_eq!(store.to_bytes(), before);
    }

    #[test]
    fn keep_zero_retires_everything_below_and_empty_lists_still_encode() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let mut store = bob.create_prekeys(5, r);
        let retired = retire_one_time_prekeys(&mut store, u32::MAX, 0).expect("retire");
        assert_eq!(retired, Retired { curve: 5, kem: 5 });
        assert_eq!(store.one_time_remaining(), (0, 0));
        assert!(store.publish_one_time_batch().is_empty());
        assert_eq!(store.publish().one_time_prekey_id, 0);
        // Replenishment continues the sequence: a retired id is not reissued.
        let next = store.next_id();
        store.replenish(&bob, 2, r);
        let (curve, kem) = ids(&store);
        assert!(curve.iter().chain(&kem).all(|id| *id >= next));
    }

    #[test]
    fn a_retired_key_is_refused_and_a_kept_one_still_opens() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let mut store = bob.create_prekeys(4, r);
        let old_batch = store.publish_one_time_batch();
        let below = store.next_id();
        store.replenish(&bob, 4, r);

        retire_one_time_prekeys(&mut store, below, 1).expect("retire");
        // The batch is newest first, so its first bundle names the newest
        // old pair, which is kept, and its last the oldest, which is not.
        let kept = &old_batch[0];
        let retired = &old_batch[old_batch.len() - 1];

        let alice = Identity::generate(r);
        let mut to_retired =
            establish_initiator(&alice, retired, &Expectation::first_contact(&[]), r)
                .expect("initiator");
        let initial = to_retired.encrypt(b"too late", r).expect("encrypt");
        let before = store.to_bytes();
        assert!(matches!(
            establish_responder(&bob, &mut store, &initial, r),
            Err(LifecycleError::UnknownPrekeyId)
        ));
        assert_eq!(store.to_bytes(), before, "a refusal leaves the store");

        let carol = Identity::generate(r);
        let mut to_kept = establish_initiator(&carol, kept, &Expectation::first_contact(&[]), r)
            .expect("initiator");
        let initial = to_kept.encrypt(b"in time", r).expect("encrypt");
        let (_, plaintext) = establish_responder(&bob, &mut store, &initial, r).expect("opens");
        assert_eq!(plaintext, b"in time");
    }

    #[test]
    fn after_consumption_the_order_is_not_identifier_order_and_still_works() {
        // A consumption moves the last entry into the consumed slot, so the
        // lists are no longer ascending; "newest" is by identifier, not
        // position.
        let r = &mut rng();
        let bob = Identity::generate(r);
        let mut store = bob.create_prekeys(6, r);
        let batch = store.publish_one_time_batch();
        let oldest = &batch[batch.len() - 1];
        let alice = Identity::generate(r);
        let mut session = establish_initiator(&alice, oldest, &Expectation::first_contact(&[]), r)
            .expect("initiator");
        let initial = session.encrypt(b"hi", r).expect("encrypt");
        establish_responder(&bob, &mut store, &initial, r).expect("responder");
        let (curve, _) = ids(&store);
        assert!(curve.windows(2).any(|w| w[0] > w[1]), "not ascending");

        {
            let below = store.next_id();
            retire_one_time_prekeys(&mut store, below, 2)
        }
        .expect("retire");
        let (curve_after, kem_after) = ids(&store);
        let mut newest: Vec<u32> = curve.clone();
        newest.sort_unstable();
        let newest = &newest[newest.len() - 2..];
        assert_eq!(
            curve_after,
            curve
                .iter()
                .copied()
                .filter(|id| newest.contains(id))
                .collect::<Vec<_>>()
        );
        assert_eq!(kem_after.len(), 2);
    }

    #[test]
    fn unequal_pools_are_retired_per_kind() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let mut store = bob.create_prekeys(4, r);
        // Consume one KEM one-time prekey with a bundle naming no curve one.
        let mut bundle = store.publish();
        bundle.bundle.one_time_prekey = None;
        bundle.one_time_prekey_id = 0;
        let alice = Identity::generate(r);
        let mut session = establish_initiator(&alice, &bundle, &Expectation::first_contact(&[]), r)
            .expect("initiator");
        let initial = session.encrypt(b"kem only", r).expect("encrypt");
        establish_responder(&bob, &mut store, &initial, r).expect("responder");
        assert_eq!(store.one_time_remaining(), (4, 3));

        let retired = {
            let below = store.next_id();
            retire_one_time_prekeys(&mut store, below, 2)
        }
        .expect("retire");
        assert_eq!(retired, Retired { curve: 2, kem: 1 });
        assert_eq!(store.one_time_remaining(), (2, 2));
    }

    #[test]
    fn a_bound_that_reaches_one_kind_only_still_retires_it() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let mut store = bob.create_prekeys(4, r);
        let (curve, kem) = ids(&store);
        // A batch issues its curve identifiers first, so a bound just past
        // the last curve one reaches every curve key and no KEM key.
        let below = curve.iter().max().expect("curve keys") + 1;
        assert!(kem.iter().all(|id| *id >= below), "{curve:?} {kem:?}");
        let outside = outside_lists(&store);

        let retired = retire_one_time_prekeys(&mut store, below, 1).expect("retire");
        assert_eq!(retired, Retired { curve: 3, kem: 0 });
        assert_eq!(store.one_time_remaining(), (1, 4));
        assert_eq!(ids(&store).1, kem);
        assert_eq!(outside_lists(&store), outside);
    }

    // ---------------------------------------------------- negative controls
    //
    // The removal is only safe because `adopt` refuses a result the reader
    // or the counts reject. These hand it wrong removals, each breaking one
    // thing the reader checks, and require the refusal and an unchanged
    // store. Removing the check in `adopt` (adopting without `from_bytes`,
    // or without the count comparison) fails them.

    fn removal(store: &PrekeyStore, keep: usize) -> (Zeroizing<Vec<u8>>, Layout, Retired) {
        let bytes = store.to_bytes();
        let layout = Layout::read(&bytes).expect("current encoding");
        let drop_curve = oldest_past(layout.curve.iter().map(|(id, _)| *id), u32::MAX, keep);
        let drop_kem = oldest_past(layout.kem.iter().map(|(id, _)| *id), u32::MAX, keep);
        let retired = Retired {
            curve: drop_curve.len(),
            kem: drop_kem.len(),
        };
        let out = without(&bytes, &layout, &drop_curve, &drop_kem);
        let layout = Layout::read(&out).expect("removal parses");
        (out, layout, retired)
    }

    #[test]
    fn control_a_duplicated_identifier_is_refused() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let mut store = bob.create_prekeys(4, r);
        let before = store.to_bytes();
        let (mut out, layout, retired) = removal(&store, 2);
        // Give the second surviving curve entry the first one's identifier.
        let first = layout.curve[0].1.start;
        let second = layout.curve[1].1.start;
        let id: [u8; 4] = out[first..first + 4].try_into().unwrap();
        out[second..second + 4].copy_from_slice(&id);
        assert_eq!(
            adopt(&mut store, &out, retired),
            Err(RetireError::Refused(PrekeyStoreDecodeError::Malformed))
        );
        assert_eq!(store.to_bytes(), before);
    }

    #[test]
    fn control_a_stale_count_is_refused() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let mut store = bob.create_prekeys(4, r);
        let before = store.to_bytes();
        let (mut out, layout, retired) = removal(&store, 2);
        // Leave the KEM count at the pre-removal value.
        out[layout.kem_count.clone()].copy_from_slice(&4u32.to_be_bytes());
        assert!(matches!(
            adopt(&mut store, &out, retired),
            Err(RetireError::Refused(_))
        ));
        assert_eq!(store.to_bytes(), before);
    }

    #[test]
    fn control_a_bad_signature_is_refused() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let mut store = bob.create_prekeys(4, r);
        let before = store.to_bytes();
        let (mut out, layout, retired) = removal(&store, 2);
        // Flip a byte of the first surviving KEM entry's signature.
        let end = layout.kem[0].1.end;
        out[end - 1] ^= 0x01;
        assert_eq!(
            adopt(&mut store, &out, retired),
            Err(RetireError::Refused(PrekeyStoreDecodeError::Incoherent))
        );
        assert_eq!(store.to_bytes(), before);
    }

    #[test]
    fn control_a_miscounted_removal_is_inconsistent() {
        // A removal the reader accepts but that is not the one reported:
        // claim one more curve key retired than was.
        let r = &mut rng();
        let bob = Identity::generate(r);
        let mut store = bob.create_prekeys(4, r);
        let before = store.to_bytes();
        let (out, _, retired) = removal(&store, 2);
        let wrong = Retired {
            curve: retired.curve + 1,
            ..retired
        };
        assert_eq!(
            adopt(&mut store, &out, wrong),
            Err(RetireError::Inconsistent)
        );
        assert_eq!(store.to_bytes(), before);
    }

    #[test]
    fn an_unknown_version_is_not_read() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let store = bob.create_prekeys(2, r);
        let mut bytes = store.to_bytes();
        assert!(Layout::read(&bytes).is_some());
        bytes[0] = STORE_VERSION + 1;
        assert!(Layout::read(&bytes).is_none());
    }

    #[test]
    fn truncated_encodings_do_not_panic() {
        let r = &mut rng();
        let bob = Identity::generate(r);
        let store = bob.create_prekeys(2, r);
        let bytes = store.to_bytes();
        for len in 0..bytes.len() {
            let _ = Layout::read(&bytes[..len]);
        }
    }
}

//! What each Braid state sends when the encoder it sends from has no codeword
//! left (mlkem-braid.md, Sending and Encoder lifetime).
//!
//! The states come from two Braids run against each other with real keys. Each
//! is stored, its encoder is marked as having issued its last index, and it is
//! read back, so what is tested is the send from such a stored state.

use rand::SeedableRng;
use tacenta_braid::{Braid, MsgType};

/// Stored Braid tags (session-persistence.md, Braid) of the six states that
/// send from an encoder they hold, and the type each sends with no codeword.
const SENDING_STATES: [(u8, MsgType); 6] = [
    (1, MsgType::None),     // KeysSampled
    (2, MsgType::None),     // HeaderSent
    (3, MsgType::EkCt1Ack), // Ct1Received
    (7, MsgType::None),     // Ct1Sampled
    (8, MsgType::None),     // EkReceivedCt1Sampled
    (10, MsgType::None),    // Ct2Sampled
];

fn tag(b: &Braid) -> u8 {
    b.to_bytes()[1]
}

struct NoDraw;
impl rand::RngCore for NoDraw {
    fn next_u32(&mut self) -> u32 {
        panic!("a send from a held encoder drew randomness")
    }
    fn next_u64(&mut self) -> u64 {
        panic!("a send from a held encoder drew randomness")
    }
    fn fill_bytes(&mut self, _: &mut [u8]) {
        panic!("a send from a held encoder drew randomness")
    }
    fn try_fill_bytes(&mut self, _: &mut [u8]) -> Result<(), rand::Error> {
        panic!("a send from a held encoder drew randomness")
    }
}
impl rand::CryptoRng for NoDraw {}

/// The same stored state with its sending encoder at its last index and
/// exhausted: `next(2) || exhausted(1)` (session-persistence.md, Erasure coder
/// sub-formats). A send moves `next` and nothing else, so the one byte that a
/// send changes in the stored state is the low byte of `next`.
fn with_no_codeword_left(b: &Braid) -> Braid {
    let mut bytes = b.to_bytes().to_vec();
    let sent = b.send(&mut NoDraw).3.to_bytes();
    let moved: Vec<usize> = (0..bytes.len()).filter(|&i| bytes[i] != sent[i]).collect();
    assert_eq!(moved.len(), 1, "a send moves the low byte of `next` alone");
    let low = moved[0];
    assert_eq!((bytes[low - 1], bytes[low + 1]), (0, 0));
    bytes[low - 1] = 0xff;
    bytes[low] = 0xff;
    bytes[low + 1] = 1;
    Braid::from_bytes(&bytes).expect("a stored encoder may have issued its last index")
}

/// Every state both sides pass through. The responder's `ct1` is delivered one
/// time in three, so that it holds all of `ek_vector` first and passes through
/// `EkReceivedCt1Sampled`.
fn states_of_a_run(r: &mut rand::rngs::StdRng) -> Vec<Braid> {
    let mut alice = Braid::initiator(&[7u8; 32]);
    let mut bob = Braid::responder(&[7u8; 32]);
    let mut seen = Vec::new();
    for i in 0..400 {
        let (m, _, _, a) = alice.send(r);
        alice = a;
        bob = bob.receive(&m).2;
        seen.push(Braid::from_bytes(&bob.to_bytes()).unwrap());
        let (m, _, _, b) = bob.send(r);
        bob = b;
        if m.ty != MsgType::Ct1 || i % 3 == 0 {
            alice = alice.receive(&m).2;
        }
        seen.push(Braid::from_bytes(&alice.to_bytes()).unwrap());
    }
    seen
}

#[test]
fn each_state_sends_its_type_with_no_codeword_and_does_not_change() {
    let mut r = rand::rngs::StdRng::seed_from_u64(23);
    let seen = states_of_a_run(&mut r);
    for (t, expected) in SENDING_STATES {
        let state = seen
            .iter()
            .find(|b| tag(b) == t)
            .unwrap_or_else(|| panic!("the run passes through tag {t}"));
        let state = with_no_codeword_left(state);
        let before = state.to_bytes();
        let epoch = state.epoch();
        let (m, _, out, after) = state.send(&mut NoDraw);
        assert_eq!(m.ty, expected, "the type tag {t} sends");
        assert!(m.data.is_none(), "tag {t} sends no codeword");
        assert_eq!(m.epoch, epoch);
        assert!(out.is_none());
        assert_eq!(*after.to_bytes(), *before, "tag {t} does not change");
    }
}

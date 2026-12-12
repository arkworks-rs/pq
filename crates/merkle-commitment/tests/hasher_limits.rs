//! A tree built through the generic constructors refuses positions its
//! hashers cannot encode, as the presets do.
#![cfg(all(feature = "blake3", target_pointer_width = "64"))]
#![allow(clippy::unwrap_used)]

use ark_mc::hashers::blake3_byte_layout::{
    collection28, Blake3Leaf, Blake3Node, Digest28, Rows, MAX_MESSAGE_LEN, SEPARATOR_LEN,
};
use ark_mc::{Floorplan, MinHashes, Opening, Separator, Tree};

type Leaf = Blake3Leaf<32, 8, 28, 64>;

fn collection() -> collection28::Collection {
    collection28::Collection::new(
        Blake3Node { serial: true },
        Blake3Node { serial: true },
        Blake3Node { serial: true },
    )
}

fn floorplan(depth: usize) -> Floorplan<collection28::AdapterKey, collection28::HasherKey> {
    Floorplan::new(vec![
        (
            collection28::AdapterKey::Identity,
            collection28::HasherKey::octal
        );
        depth
    ])
}

#[test]
fn generic_based_blake3_tree_rejects_unencodable_positions() {
    let (collection, floorplan, leaf, adapter) = (
        collection(),
        floorplan(20),
        Leaf { serial: true },
        Rows::<32>,
    );
    let tree = Tree::based(
        &adapter,
        1,
        &collection,
        &floorplan,
        &leaf,
        MinHashes,
        Separator::prefix(&[1; 32], &[2; 32]).unwrap(),
    )
    .unwrap();
    let limit = MAX_MESSAGE_LEN as usize;
    assert_eq!(tree.max_message_len(), limit);
    assert!(tree.is_valid_placement(limit));
    assert!(!tree.is_valid_placement(limit + 1));

    let opening = Opening::<Vec<[u8; 32]>, [u8; 8], collection28::Layer> {
        values: vec![[0; 32]],
        salts: vec![[0; 8]],
        coset: vec![collection28::Layer::Digests(Vec::new()); 20],
    };
    let cap: Vec<Digest28> = vec![[0; 28]];
    // The queried index needs 57 bits; the encoder writes 56.
    assert!(!tree.verify_based(&cap, limit + 1, &[limit], &opening));
}

#[test]
fn generic_direct_blake3_tree_rejects_unencodable_positions() {
    let (collection, floorplan) = (collection(), floorplan(20));
    let tree = Tree::<SEPARATOR_LEN, _, ark_mc::DirectLeafLayer<Vec<Digest28>>, _>::direct(
        1,
        &collection,
        &floorplan,
        MinHashes,
        Separator::prefix(&[1; 32], &[2; 32]).unwrap(),
    )
    .unwrap();
    let limit = MAX_MESSAGE_LEN as usize;
    assert_eq!(tree.max_message_len(), limit);
    let n = limit + 9;
    let opening = Opening::<Vec<Digest28>, (), collection28::Layer> {
        values: vec![[0; 28]],
        salts: vec![()],
        coset: vec![collection28::Layer::Digests(vec![[0; 28]; 7]); 20],
    };
    let cap: Vec<Digest28> = vec![[0; 28]];
    assert!(!tree.verify_direct(&cap, n, &[n - 1], &opening));
}

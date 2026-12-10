//! The separator's field widths are enforced when a placement is validated:
//! the layer field is 16 bits and the child-count field 8 bits.
use crate::tree::valid_placement;
use alloc::vec;

#[test]
fn depth_65535_is_rejected_and_65534_is_not() {
    let d = u16::MAX as usize;
    assert!(!valid_placement(1, &vec![2; d], &vec![false; d], 1));
    assert!(valid_placement(1, &vec![2; d - 1], &vec![false; d - 1], 1));
}

#[test]
fn arity_256_is_rejected_and_255_is_not() {
    assert!(!valid_placement(1, &[256], &[false], 256));
    assert!(valid_placement(1, &[255], &[false], 255));
    assert!(!valid_placement(1, &[0], &[false], 1));
}

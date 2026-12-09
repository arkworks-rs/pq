use alloc::vec::Vec;

pub struct Trapdoor<Salt, Layer> {
    pub salts: Vec<Salt>,
    /// Retained layers; generated collections represent each as an enum of owned vectors.
    pub layers: Vec<Layer>,
}

pub struct CommitOutput<Commitment, Salt, Layer> {
    pub commitment: Commitment,
    pub trapdoor: Trapdoor<Salt, Layer>,
}

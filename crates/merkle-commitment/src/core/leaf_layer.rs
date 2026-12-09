#[derive(Clone, Copy, Debug, Default)]
pub struct DirectLeafLayer<MessageLayer>(pub(crate) core::marker::PhantomData<MessageLayer>);

/// Adapts and hashes a fixed input type, with salts, before the internal tree.
pub struct BasedLeafLayer<'a, Adapter, Hasher> {
    pub(crate) adapter: &'a Adapter,
    pub(crate) hasher: &'a Hasher,
}

impl<T> DirectLeafLayer<T> {
    pub const fn new() -> Self {
        Self(core::marker::PhantomData)
    }
}

impl<'a, Adapter, Hasher> BasedLeafLayer<'a, Adapter, Hasher> {
    pub const fn new(adapter: &'a Adapter, hasher: &'a Hasher) -> Self {
        Self { adapter, hasher }
    }
    pub const fn adapter(&self) -> &'a Adapter {
        self.adapter
    }
    pub const fn hasher(&self) -> &'a Hasher {
        self.hasher
    }
}
